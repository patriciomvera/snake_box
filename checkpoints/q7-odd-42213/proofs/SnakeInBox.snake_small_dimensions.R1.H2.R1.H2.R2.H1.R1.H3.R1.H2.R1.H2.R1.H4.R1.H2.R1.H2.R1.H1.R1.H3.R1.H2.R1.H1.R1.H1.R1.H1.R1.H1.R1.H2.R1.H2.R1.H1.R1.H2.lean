import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683720) (lf 57349) (lf 57349)) (lf 132503030800529) (lf 14967070879) (lf 3326271)) (node (lf 7674638256168252833928) (lf 33539064504349) (lf 136905372803241) (lf 3244397)) (node (lf 35736342732825) (lf 12953575613) (lf 1126035161941164210) (lf 13087473688)) (node (lf 11879653541) (lf 6376005711) (lf 3482023) (lf 100066832859176))) (node (node (node (lf 4630683653) (lf 16913399920) (lf 4630683653) (lf 4630683653)) (lf 33538661720085) (lf 1876069) (lf 3457353)) (node (lf 99516071190661) (lf 139101174472861) (lf 139104396091621) (lf 3506547)) (node (lf 12953329817) (lf 97926681079912863791333380) (lf 8255135803) (lf 10469531676)) (node (lf 1417261) (lf 62127843385361) (lf 3408153) (lf 12080185396))) (node (node (lf 22541666164741) (lf 12282405017) (lf 7047012391) (lf 3424597)) (node (lf 17044376608787) (lf 34638576148511) (lf 132507191861423) (lf 3359103)) (node (lf 55528894341157) (lf 12101532530700077023240) (lf 70927023726687) (lf 125354929586206)) (node (lf 3288719399) (lf 186923151294484) (lf 3326245) (lf 136351656640566))) (node (node (lf 918828891648401540) (lf 16711688345) (lf 8121032777) (lf 3211615)) (node (lf 1302559) (lf 140200551866527) (lf 132507057856721) (lf 125353990062096)) (node (lf 30239321546759) (lf 5436448837) (lf 70927023808625) (lf 1335363)) (node (lf 62125695672361) (lf 1567303803656044572) (lf 3391797) (lf 15302418532)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354743648356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691421747) (lf 14967087321) (lf 3440961)) (node (lf 1677893651) (lf 33538661785629) (lf 893035) (lf 3244399)) (node (lf 10625612834976808796184) (lf 811075) (lf 2039929) (lf 15771828248)) (node (lf 876589) (lf 5302181903) (lf 3178761) (lf 11274879016))) (node (node (node (lf 11074117765) (lf 17047715966) (lf 11074117765) (lf 11074117765)) (lf 1387141674136010772) (lf 59930162274341) (lf 3244363)) (node (lf 100615985488019) (lf 139100905906333) (lf 139104127590573) (lf 3408249)) (node (lf 417827) (lf 598087) (lf 16980598971) (lf 15771861020)) (node (lf 7315365933) (lf 16174948559) (lf 3522841) (lf 131953475846196))) (node (node (lf 40134926016521) (lf 16711688375) (lf 1612349146718289990) (lf 3359063)) (node (lf 120407194837147) (lf 69823216672799) (lf 1974385) (lf 3506559)) (node (lf 99517413531813) (lf 745549) (lf 69826438225983) (lf 136350046027806)) (node (lf 7449468967) (lf 2801734) (lf 3457321) (lf 13087801408))) (node (node (lf 87420906365063) (lf 1116998272919339160) (lf 62129454227529) (lf 3342687)) (node (lf 10551960982613844549646) (lf 140200551768223) (lf 1085498367919390896) (lf 136349106503696)) (node (lf 3691307015) (lf 7315497029) (lf 1729453183866896448) (lf 15302156388)) (node (lf 62126769446953) (lf 16980353229) (lf 3359031) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 16108052592) (lf 1597575) (lf 1597575)) (lf 3691405331) (lf 122060556402896) (lf 3547567)) (node (lf 1946361877) (lf 139101174472891) (lf 1941739) (lf 3375473)) (node (lf 10805829785) (lf 1859779) (lf 25233924200) (lf 139648178307096)) (node (lf 876603) (lf 16040730831) (lf 3244303) (lf 131952670539816))) (node (node (lf 2617319431) (lf 1396149973036711974) (lf 13134568226422339960868) (lf 3359055)) (node (lf 18143619751945) (lf 35738356244511) (lf 7584210991) (lf 3506553)) (node (lf 1466531) (lf 44535120453701) (lf 139104127525053) (lf 139648446742556)) (node (lf 11879686285) (lf 16174948497) (lf 3522847) (lf 105565330604086))) (node (node (lf 79791760605864921497911300) (lf 12953493673) (lf 1908841) (lf 3490135)) (node (lf 51131384569883) (lf 140200686117051) (lf 111225898279995991999184976) (lf 9663963152)) (node (lf 125905424130181) (lf 745539) (lf 14093889002892771967038) (lf 11275624488)) (node (lf 16040452239) (lf 1794139) (lf 3244331) (lf 15772155968))) (node (node (lf 96217938911367) (lf 4228341811) (lf 57731139051561) (lf 3457381)) (node (lf 8191210140627843104910) (lf 70922862583869) (lf 1007667) (lf 86871619387416)) (node (lf 22542605918217) (lf 15906513101) (lf 3227907) (lf 16107462768)) (node (lf 97318524493969) (lf 1826911) (lf 3506487) (lf 17046683715)))) (node (node (node (node (lf 1409359877) (lf 2064619) (lf 1409359877) (lf 1409359877)) (lf 6863008549520194945170) (lf 122060287901856) (lf 3342661)) (node (lf 3557007381) (lf 106115557138605) (lf 1941613) (lf 3482023)) (node (lf 10805813401) (lf 4899512325) (lf 136905708339416) (lf 92369446043676)) (node (lf 1532079) (lf 8781650092566125265038) (lf 3490067) (lf 100067638165556))) (node (node (lf 1122313) (lf 1396149973036711974) (lf 1044961022799544484) (lf 3293521)) (node (lf 153933775577096) (lf 69823350956087) (lf 8523735087) (lf 3277179)) (node (lf 55528357437477) (lf 57729259970569) (lf 1139548160517701820) (lf 100066161770526)) (node (lf 15906218149) (lf 22817767492) (lf 3195173) (lf 125356540198966))) (node (node (lf 86321394720901) (lf 16711590057) (lf 7047258153) (lf 3277149)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 111225898279995991730552880) (lf 100065222246416)) (node (lf 8412490009117514285188) (lf 1925325) (lf 1148555360443547838) (lf 12215148598)) (node (lf 62125695688745) (lf 14967087323) (lf 3391789) (lf 139650862661696))) (node (node (lf 6493974569610265067656) (lf 12685107355) (lf 66527500509225) (lf 3408231)) (node (lf 35736342749213) (lf 11806492703664705601584) (lf 2023651) (lf 98966247473176)) (node (lf 10920940892388331929636) (lf 15906611405) (lf 3326211) (lf 2064547)) (node (lf 132503030833321) (lf 6375989279) (lf 3162431) (lf 1925192))))) (node (node (node (node (node (lf 155653) (lf 15301697636) (lf 155653) (lf 155653)) (lf 7084346957107568115856) (lf 17114587343) (lf 3350935)) (node (lf 3422724115) (lf 35738221977645) (lf 131957033566376) (lf 3260781)) (node (lf 35736342732817) (lf 869299194305052832) (lf 17114800375) (lf 10201137176)) (node (lf 11342749833) (lf 7449747535) (lf 3514795) (lf 105564391079976))) (node (node (node (lf 4630814725) (lf 139654083887216) (lf 4630814725) (lf 4630814725)) (lf 1387141674136125476) (lf 57731139264549) (lf 3490121)) (node (lf 87421443301523) (lf 103915996946589) (lf 139104396091597) (lf 3539315)) (node (lf 1335331) (lf 112163408068740) (lf 13946306040904549089338) (lf 10469572636)) (node (lf 3288703013) (lf 12396716465226540220488) (lf 3424537) (lf 125356405981236))) (node (node (lf 40134925950981) (lf 16711606453) (lf 7449894983) (lf 3473749)) (node (lf 10404369013426501156891) (lf 69823216705591) (lf 140203773255855) (lf 3383707)) (node (lf 55528894275589) (lf 12101532530700077006856) (lf 70927023595583) (lf 10604077086)) (node (lf 4228259887) (lf 22952001606) (lf 3375401) (lf 16912924726))) (node (node (lf 1171471) (lf 16711491737) (lf 8121032745) (lf 3277151)) (node (lf 52231030448159) (lf 105015642808479) (lf 132506789224625) (lf 9664552976)) (node (lf 3691323431) (lf 6241787981) (lf 70927023808577) (lf 589859)) (node (lf 35737416605713) (lf 16980353243) (lf 3473717) (lf 1925187)))) (node (node (node (node (lf 1106053) (lf 16913301604) (lf 1106053) (lf 1106053)) (lf 3959857203) (lf 14967054545) (lf 3473729)) (node (lf 1946329107) (lf 11658630518499585720348) (lf 909419) (lf 3260783)) (node (lf 88521357631641) (lf 1614019) (lf 206716776947816) (lf 131951596797976)) (node (lf 483375) (lf 7449862223) (lf 3211529) (lf 125355600674856))) (node (node (lf 13221601413) (lf 12685058213) (lf 13134568226422340206660) (lf 3260747)) (node (lf 100615985488007) (lf 7084401006900703232156) (lf 8855504637150434525356) (lf 3424633)) (node (lf 811043) (lf 4899528711) (lf 17114816699) (lf 131951865233436)) (node (lf 7315234829) (lf 14027448465) (lf 3326235) (lf 136351522422836))) (node (node (lf 40134926082057) (lf 12282306713) (lf 1612349146718289958) (lf 3408215)) (node (lf 981886983952621714) (lf 96111964126363120197550110) (lf 62129856946257) (lf 3211649)) (node (lf 125905692598437) (lf 876621) (lf 14093889002893577404510) (lf 16912728094)) (node (lf 7449600047) (lf 22952001606) (lf 3506473) (lf 12885491776))) (node (node (lf 96216999387271) (lf 4228358203) (lf 62129454227497) (lf 3514795)) (node (lf 87421577519247) (lf 7084410014100092207262) (lf 1085498367650955440) (lf 16912613392)) (node (lf 783718705347707014) (lf 5167947789) (lf 3162371) (lf 1925155)) (node (lf 62125695639569) (lf 14832738461) (lf 3408183) (lf 16644595832)))) (node (node (node (node (lf 1335443) (lf 16643981419) (lf 1335443) (lf 1335443)) (lf 92484965266054652776169490) (lf 999920078052524192) (lf 3178821)) (node (lf 1677893637) (lf 103916399665309) (lf 1958123) (lf 3408241)) (node (lf 10805829777) (lf 1613893) (lf 206716776947816) (lf 86871887822876)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 3326223) (lf 136350717116456))) (node (node (lf 4764803079) (lf 170428463505458) (lf 130307766132963) (lf 3178833)) (node (lf 1261025489527668744) (lf 69823350956091) (lf 69826572574799) (lf 3539321)) (node (lf 1859747) (lf 40136939708425) (lf 139105000063196) (lf 10940039198)) (node (lf 15906250925) (lf 1080978823360118928) (lf 3293473) (lf 12214362166))) (node (node (lf 84122371432583) (lf 12953493657) (lf 7584161893) (lf 3539287)) (node (lf 33537319477269) (lf 106115691372703) (lf 111225898279995991999184944) (lf 10939924496)) (node (lf 125906229502117) (lf 876635) (lf 14093884496544365527102) (lf 12080021539)) (node (lf 1450033) (lf 6376104027) (lf 3260715) (lf 131954281152576))) (node (node (lf 113810124955783) (lf 4228341787) (lf 66528037642313) (lf 3506533)) (node (lf 8191210140627843072142) (lf 35738356162593) (lf 811059) (lf 10200834072)) (node (lf 57727112241189) (lf 14027432077) (lf 3252619) (lf 16643981347)) (node (lf 132503030849705) (lf 8523604059) (lf 3522871) (lf 17047249022)))) (node (node (node (node (lf 2483101701) (lf 17046683755) (lf 2483101701) (lf 2483101701)) (lf 1482805) (lf 120960776274080) (lf 3375433)) (node (lf 3556941829) (lf 106115557138589) (lf 62129722662957) (lf 3539313)) (node (lf 10805813393) (lf 6778626117) (lf 2056315) (lf 98966515908636)) (node (lf 1925295) (lf 1712209) (lf 3178773) (lf 105565196386356))) (node (node (lf 22541666164743) (lf 9076653868811560468630) (lf 1062975421309026468) (lf 3342673)) (node (lf 1261025489527668744) (lf 35738356146207) (lf 110621361578709332567638062) (lf 3309947)) (node (lf 29139809902597) (lf 12101532530700077023300) (lf 139104060407996) (lf 105563719991326)) (node (lf 12684992653) (lf 186923151294484) (lf 3227941) (lf 12214689846))) (node (node (lf 112710479126669) (lf 16711590041) (lf 8121098345) (lf 3293533)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 111225898279994892218925104) (lf 105562780467216)) (node (lf 1368103) (lf 1794255) (lf 1148555359906676926) (lf 12885426211)) (node (lf 35737416622097) (lf 1810525) (lf 3277107) (lf 589891))) (node (node (lf 7674566190327676371080) (lf 9224227824150620029082) (lf 136905372803301) (lf 3457383)) (node (lf 18144022437905) (lf 11806492703664705601568) (lf 2023603) (lf 100065759117336)) (node (lf 10920940888539839889416) (lf 14832738445) (lf 3350935) (lf 17046683683)) (node (lf 106114751766673) (lf 8523603999) (lf 3211583) (lf 16107044936))))) (node (node (node (node (node (lf 286725) (lf 15772450916) (lf 286725) (lf 286725)) (lf 8855301943827497320616) (lf 14966972575) (lf 3375425)) (node (lf 1234013787435204627) (lf 35738221977629) (lf 136355549880488) (lf 3309933)) (node (lf 35736342700049) (lf 565315) (lf 16712130743) (lf 125354526933016)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 3547567) (lf 11274838056))) (node (node (node (lf 9463472261) (lf 16913465464) (lf 9463472261) (lf 9463472261)) (lf 1387141674136125460) (lf 55531981545509) (lf 3162443)) (node (lf 87421443301511) (lf 139100905971885) (lf 139104396091565) (lf 3252619)) (node (lf 303139) (lf 1630279) (lf 17114833147) (lf 125354795368476)) (node (lf 7315267629) (lf 12396576851988690042896) (lf 3473689) (lf 12080472116))) (node (node (lf 22541666230281) (lf 12953510057) (lf 6644359207) (lf 3490133)) (node (lf 87421711769747) (lf 34638307647519) (lf 1080995317913600174) (lf 3408255)) (node (lf 88255274378863047984037892) (lf 647245) (lf 69827243663455) (lf 15771877406)) (node (lf 7449485359) (lf 22952001606) (lf 3408169) (lf 139650191573046))) (node (node (lf 9961593105863934074886) (lf 864791196094234776) (lf 7047028777) (lf 3293535)) (node (lf 10551816850933027127310) (lf 140200551833775) (lf 1085498367919587536) (lf 15771762704)) (node (lf 2751782919) (lf 7315529805) (lf 70927023743041) (lf 1335368)) (node (lf 62126769446957) (lf 14832853149) (lf 3506485) (lf 16107044931)))) (node (node (node (node (lf 1204357) (lf 139653278580836) (lf 1204357) (lf 1204357)) (lf 3557187603) (lf 14832836817) (lf 3506497)) (node (lf 3556941843) (lf 11658630518499585654812) (lf 876643) (lf 3285391)) (node (lf 88521357631633) (lf 1630403) (lf 206716776947816) (lf 136349643374616)) (node (lf 876591) (lf 100949364644900102929432590) (lf 3227913) (lf 11275165736))) (node (node (lf 13221798021) (lf 846776247694688404) (lf 13134568226422340206628) (lf 3293515)) (node (lf 819738705199775878) (lf 1564735) (lf 1957999) (lf 3449251)) (node (lf 1351843) (lf 647239) (lf 16846119099) (lf 136349911810076)) (node (lf 90673421238059478307602444) (lf 16174948557) (lf 3440925) (lf 16912908340))) (node (node (lf 79790579942186610048679940) (lf 16711606441) (lf 1612345847780524070) (lf 3424599)) (node (lf 1286173) (lf 96114251527134608856825886) (lf 62129856946225) (lf 83572547584016)) (node (lf 99517145063557) (lf 647235) (lf 14093889002893577404478) (lf 139648580960286)) (node (lf 12819226767) (lf 16711884953) (lf 3522857) (lf 125357211287616))) (node (node (lf 96217938927759) (lf 4094124083) (lf 66527500738633) (lf 3375461)) (node (lf 8191075032088930599054) (lf 1581121) (lf 1085497268139327664) (lf 139647641436176)) (node (lf 1384489) (lf 7315628109) (lf 3187075) (lf 1335403)) (node (lf 62126769446929) (lf 16980353181) (lf 3424567) (lf 2064451)))) (node (node (node (node (lf 1597587) (lf 16644923512) (lf 1597587) (lf 1597587)) (lf 12282405043) (lf 122060556402848) (lf 3227973)) (node (lf 3556974613) (lf 139100906021045) (lf 1925347) (lf 3441009)) (node (lf 12953329823) (lf 5167980613) (lf 16712130793) (lf 10469269532)) (node (lf 1433773) (lf 14966972559) (lf 3522833) (lf 16912810024))) (node (node (lf 4765048839) (lf 170427993702438) (lf 1062977070778040516) (lf 3211601)) (node (lf 153933775577108) (lf 35738356211759) (lf 69826572574767) (lf 3187075)) (node (lf 1351717) (lf 57729259986953) (lf 139105000063164) (lf 92369580261406)) (node (lf 12684992677) (lf 119860928987282) (lf 3326241) (lf 13087719478))) (node (node (lf 92919001325701) (lf 16711688373) (lf 8121032805) (lf 3178845)) (node (lf 51131384602653) (lf 140200686117047) (lf 111225344864161882050265136) (lf 92368640737296)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 1148555360443678942) (lf 12080930868)) (node (lf 35737416622121) (lf 8255152219) (lf 3309867) (lf 136352327729216))) (node (node (lf 113811198828687) (lf 8254906427) (lf 66528037642281) (lf 3539301)) (node (lf 1318945) (lf 70922862567473) (lf 203417839222834) (lf 10939990040)) (node (lf 26940786663433) (lf 14832738501) (lf 3260675) (lf 16644333688)) (node (lf 106114751783057) (lf 6376087583) (lf 3178813) (lf 15301640264)))) (node (node (node (node (lf 4630585349) (lf 17047576702) (lf 4630585349) (lf 4630585349)) (lf 33538661834773) (lf 1859683) (lf 3408201)) (node (lf 83417800140907063963435012) (lf 139101174472885) (lf 13429734148749316948012) (lf 3359091)) (node (lf 12953329821) (lf 5167947781) (lf 8523833435) (lf 100066027552796)) (node (lf 1925307) (lf 62127843434569) (lf 3195157) (lf 12080144436))) (node (node (lf 40133852209159) (lf 12953510069) (lf 1062977070777794724) (lf 3375445)) (node (lf 119307280507017) (lf 69823350956079) (lf 140203907735759) (lf 3342715)) (node (lf 55528894308389) (lf 12101424440460528091144) (lf 2089087) (lf 10603749406)) (node (lf 15906349229) (lf 22817767444) (lf 3260709) (lf 15772074038))) (node (node (lf 95118293049477) (lf 12953395353) (lf 7584161865) (lf 3342685)) (node (lf 8117414155484147122316) (lf 105015911309471) (lf 132507192107241) (lf 13087408144)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 1148553160883421374) (lf 12886237248)) (node (lf 35737416605737) (lf 6241869853) (lf 3309875) (lf 1597512))) (node (node (lf 7674638256168252850316) (lf 1548349) (lf 132506789388457) (lf 3506535)) (node (lf 35736342749209) (lf 11806492703664705503264) (lf 2056419) (lf 105563317338136)) (node (lf 10920940892388331929608) (lf 8707854109071898083468) (lf 3416479) (lf 17046986878)) (node (lf 106114751733905) (lf 12913288357382577569822) (lf 3244351) (lf 16643981384))))) (node (node (node (node (node (lf 155655) (lf 131956697071716) (lf 155655) (lf 155655)) (lf 1466419) (lf 17114587295) (lf 3408193)) (node (lf 1220629) (lf 35738221912093) (lf 1925227) (lf 3342701)) (node (lf 10625473221738958618640) (lf 581699) (lf 17114783927) (lf 10201423896)) (node (lf 483373) (lf 7449731143) (lf 3383707) (lf 13087604776))) (node (node (node (lf 13221568645) (lf 139654620758136) (lf 13221568645) (lf 13221568645)) (lf 1387137825643986964) (lf 57731139018789) (lf 3195211)) (node (lf 100615985504407) (lf 139100905971869) (lf 139104127590605) (lf 3375481)) (node (lf 319523) (lf 5302198343) (lf 16980599003) (lf 10469859356)) (node (lf 4094009381) (lf 12396716465226540220432) (lf 3490073) (lf 15772057652))) (node (node (lf 40133852274697) (lf 12953510041) (lf 7449665575) (lf 3539285)) (node (lf 102815008792731) (lf 69823216672815) (lf 1144045712696787118) (lf 3441023)) (node (lf 88255274414894044026257412) (lf 630851) (lf 69827243532351) (lf 131951999451166)) (node (lf 4228243495) (lf 2801758) (lf 3424553) (lf 12885450816))) (node (node (lf 9961593105864873598982) (lf 1116992775226982552) (lf 66528037642341) (lf 3318163)) (node (lf 10551960982613844549658) (lf 140200551833759) (lf 1085498367919587504) (lf 131951059927056)) (node (lf 3691372583) (lf 6241755205) (lf 70926621089857) (lf 15301640227)) (node (lf 35737416572945) (lf 139103053766813) (lf 3522869) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 16107044971) (lf 1597573) (lf 1597573)) (lf 3959873587) (lf 14832836769) (lf 3522881)) (node (lf 29139004497941) (lf 106115557187765) (lf 1007723) (lf 3342703)) (node (lf 10805829789) (lf 1728707) (lf 25233981561) (lf 16912678936)) (node (lf 483363) (lf 14966989007) (lf 3326217) (lf 15771959336))) (node (node (lf 1105927) (lf 1499191) (lf 13134550210374361710628) (lf 3342667)) (node (lf 1253401) (lf 35738356244535) (lf 8523751535) (lf 3473785)) (node (lf 1368227) (lf 581639) (lf 139105067049149) (lf 16912711708)) (node (lf 12685025453) (lf 14027432081) (lf 3440927) (lf 139650057355316))) (node (node (lf 79791760533807327459983364) (lf 16711606425) (lf 1612349146718060582) (lf 3473751)) (node (lf 51129237069845) (lf 106115691405471) (lf 70926084202545) (lf 86871082516496)) (node (lf 125906229469349) (lf 745551) (lf 14093889002893577273406) (lf 11274616867)) (node (lf 16040583343) (lf 16644776088) (lf 3162411) (lf 12885778496))) (node (node (lf 113810124972175) (lf 4094124059) (lf 66527500738601) (lf 3391845)) (node (lf 8191210140627843104918) (lf 35738356260897) (lf 1007715) (lf 85772107743256)) (node (lf 26940786663461) (lf 14027432133) (lf 3195139) (lf 16107044899)) (node (lf 106114751783081) (lf 139103053652125) (lf 3473719) (lf 2064579)))) (node (node (node (node (lf 873787397950718084) (lf 2064491) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550856883) (lf 122060556337312) (lf 3260741)) (node (lf 1946329093) (lf 139100906021021) (lf 2056427) (lf 3457393)) (node (lf 106113677893785) (lf 6778593349) (lf 16712016089) (lf 10940022812)) (node (lf 1925293) (lf 16040714383) (lf 3391763) (lf 139649252048936))) (node (node (lf 11208351879) (lf 170428463505446) (lf 1062977070778040484) (lf 3260753)) (node (lf 153933305774088) (lf 35738356211743) (lf 8523735119) (lf 3219847)) (node (lf 29140078370853) (lf 44535120437257) (lf 139104999932092) (lf 98966650126366)) (node (lf 11611185293) (lf 6241689621) (lf 3178789) (lf 12214403126))) (node (node (lf 42333143965709) (lf 12148088985) (lf 7047258185) (lf 3244381)) (node (lf 85837127663781805736230924) (lf 106115691307167) (lf 111225898279995991998988336) (lf 98965710602256)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1148555360443678910) (lf 12214255651)) (node (lf 26941189333009) (lf 8255168603) (lf 3326251) (lf 16913006656))) (node (node (lf 82209907429036952849072140) (lf 12819341499) (lf 62129453998121) (lf 3359079)) (node (lf 18144022470681) (lf 11806208975238779502624) (lf 2056439) (lf 92369177608216)) (node (lf 26940786647049) (lf 15906480325) (lf 3293443) (lf 2064419)) (node (lf 106114751766697) (lf 8523604047) (lf 3277117) (lf 876616)))) (node (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 29140480991253) (lf 827491) (lf 3424585)) (node (lf 86321931657349) (lf 139101174472877) (lf 13429720636300764741676) (lf 3391859)) (node (lf 10805780625) (lf 6778560517) (lf 8523833403) (lf 105563585773596)) (node (lf 1053944579064430754) (lf 62127843418185) (lf 3375385) (lf 13087703092))) (node (node (lf 40134925950983) (lf 12282405033) (lf 7047241767) (lf 3391829)) (node (lf 14563877015) (lf 69823350956063) (lf 140203907735727) (lf 3416479)) (node (lf 55528088969221) (lf 12101532526851584983048) (lf 70927023824991) (lf 10603790366)) (node (lf 1433647) (lf 22817570836) (lf 3309861) (lf 131953610063926))) (node (node (lf 112710479093893) (lf 16711688361) (lf 7584161833) (lf 3162463)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 132507192107217) (lf 9664266256)) (node (lf 3154452519) (lf 1679437) (lf 9408965512754617893054) (lf 1597475)) (node (lf 26941055115281) (lf 6241755165) (lf 3375413) (lf 15301640259))) (node (node (lf 7674638256168252850312) (lf 35738222026805) (lf 136904835899561) (lf 3178861)) (node (lf 18143888220177) (lf 11806492703664571285536) (lf 2056371) (lf 10201096216)) (node (lf 10920940892388331913224) (lf 5436465223) (lf 3449251) (lf 98967321215016)) (node (lf 132504104607913) (lf 17114587355) (lf 3277119) (lf 2064456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea291c48f0a45 0x1efa415c0f9056e 0xb640cf482d88b6 0x1afc33742d185a2) (w 0xf12337c69305b3 0x167c417c5870c92 0x25411248318172 0x192241ac2091067)) (q (w 0x20e630d88378d86 0x17c422684f30469 0x19442c085830cf6 0x11940b183c50c9e) (w 0x1b0c2f443c58652 0x2d4119859f0b03 0x8c241dc0950412 0x5140c982c702ba))) (q (q (w 0x15b42b985b70ba2 0x576004856b0ae2 0x20f62b284af0a99 0x36406f82790195) (w 0x20fe41b859e84f3 0x11c05c8841878e 0x153c27882329087 0x15fc2c186c70be2)) (q (w 0x8ca2bfc64d0ca2 0x149429945838412 0x211e36186c0908b 0xf1a0c1c1830459) (w 0x21261fd857f8afe 0x212e3ea82630f05 0x21363d688450f5d 0x1ea43d684a10f45)))) (q (q (q (w 0x95c1298782909f 0xb3c16b819e90a3 0x214e20f8448859f 0x1c0c42ac3cd0ff9) (w 0x2166292853690af 0x216e32486c30c79 0x21763a481150fa9 0x212a42fc6bf0c0d)) (q (w 0x9743c9486184c2 0x1a0a425c84b10c2 0xa7442c46838d1a 0x161c34e84f490c3) (w 0x95c12d87928d3b 0x21962b1854e90c7 0x219e29282a50a6d 0x193a434c45b09b1))) (q (q (w 0x21b633d886b8d32 0x18fa437c5810bbd 0x11fc3e648718d7e 0x1ec2439c7830faa) (w 0x1e0243ac7830496 0x21d643a824704ba 0x1bec37b82450df9 0x217c2f0487790ea)) (q (w 0x1bf412f870c90bf 0x1902425c84b0dee 0x35c1e085ad0d5a 0x1bdc12886fc81af) (w 0x98c3d543c190a2 0x14d22d6c8630efe 0x20140cf46418a4a 0x21e60968149029e))))) (q (q (q (q (w 0x67a43dc5810c09 0x42c07641f783ee 0x42e2f4823081db 0x1a4243ec209044d) (w 0x220633b887f8d86 0x1dfa441c4a10a75 0x2146428879b04ba 0xd542ea86670c59)) (q (w 0xe241e148858326 0x221e14e85368713 0xf6c444c27d0a6d 0x64c2bd85d69117) (w 0x178435f86a88baf 0x10ba446c87d0a1e 0xa9c29b488f89e6 0x224e294819e9123))) (q (q (w 0x22563bf824b0f31 0x225412b82410f01 0x225e35f85e0912b 0x1fae3ba87eb002d) (w 0x226612582630f81 0x226e1f784a30a75 0x2276322866b0bc9 0x22861df889f844e)) (q (w 0x228e33886990c85 0x67a452c42f077e 0x19ac32242df85be 0x229e24c853a8c8b) (w 0x22a630486ad0d55 0x21c435448ab8a1a 0x143c457c3bf115b 0x22ce36186769163)))) (q (q (q (w 0x64a45ac565103d 0x101c20c45d58baa 0x21fc36048b78222 0x21fe1f688908d83) (w 0x129445cc1f909d9 0x161c32483c69177 0x8cc2be85ea917b 0x22fe43e82090bc2)) (q (w 0x230637c82430df5 0x2304127825b0f31 0x230e15c82309183 0x23162f086bf0b89) (w 0x171e2e386ad0c11 0x231e36386ad0c99 0x14942aa48c98786 0x1b1c35685ec9197))) (q (q (w 0x1b1e02486cc8bdb 0x242e886a50ae1 0xa54152819e919b 0x233e3528628852b) (w 0x234631f86bf0c39 0x67a469c2090461 0x10ba46ac2970552 0x15ec2bc48d7827a)) (q (w 0x15f431f83b88af3 0xee418984348af7 0x236e335865091b3 0x4f40bc48dd8be2) (w 0x1f2a470c46b11bf 0xc0a471c7cd062e 0x14ac0cf48e584fa 0x239e46e82348a57)))))) (q (q (q (q (q (w 0x16a2311c66b0c45 0xc5c1dc45a98b0a 0x23ae048871a91d3 0x15c62b985710011) (w 0xef2085c5870215 0xe6c27245738c7e 0x1e8418b87a28b0f 0x1ee418b87b691db)) (q (w 0x17362c285cc91df 0x21f22f9c5850be5 0x16142f348f1812a 0x233646681928bcf) (w 0x64a479c0910175 0x18a41aa45d18ba2 0xa3e147819e8c53 0xa4e1518293033d))) (q (q (w 0xcea151c6990d2d 0x168234bc31708d2 0x18722f0c5e10d7e 0x7a447048f585b2) (w 0x23de048872291c3 0x1a6a47cc2d90b89 0x161630784db0b0a 0x188247dc095044d)) (q (w 0x25447548fd8d32 0x234646883be91d7 0xeea47fc2070459 0xbf2480c57d0c7e) (w 0xc4c1df49038c12 0x21c42d049058872 0x22484c3bf120f 0x15ca2b5c56d0ad6)))) (q (q (q (w 0x15ce2d0856d8afa 0x16942bec6990b91 0x20fe41f83c88b93 0x239c1e4490b816a) (w 0x14aa487c209121b 0x241c05a452b892e 0x4a447d4911877a 0x1ab42d148fb824a)) (q (w 0x2d4489c6090b47 0x245e15b8236922b 0x8da48cc5250aad 0x11c40bd491b855a) (w 0x186c34b491d827a 0x248636185c2923f 0xb2442445e98bd2 0x249646e83c89247))) (q (q (w 0xa6414742398472 0xa664378224851f 0x249e04881011215 0x19b248ac91505fd) (w 0xafc2a749298d86 0x13cc216492b87f6 0xb2411c492d844e 0x11dc025817c925f)) (q (w 0x112427785529263 0x24ce048871c8aa7 0x136249ac4af0a95 0xc5c1df46c18d82) (w 0xf1c42d83bc926f 0x12c02286de9273 0xa7440c828e9277 0x24f62038558851f))))) (q (q (q (q (w 0xf2249fc8e3077d 0x250e227894190da 0x1886310886b0791 0xcfa435c6bf0cf1) (w 0x20e419f49458c42 0x1a563568694928f 0xf224a4c69109b1 0x252e19483bd10b6)) (q (w 0x134a1e5c64f0795 0x19f4226466f8cde 0x8e432884f30cd6 0x10aa328c3c90473) (w 0x1a6433d494d9146 0x18fe435863e8cf7 0x1062435c8ed077d 0x248433b494f8752))) (q (q (w 0x19c634c86708cef 0x1a9a30fc6950c3d 0x31c13d4699906e 0x254646383c69243) (w 0x22b628588ad0779 0x14d24a9c677089d 0x14d440c49558942 0x10bc494864892af)) (q (w 0x107c19483170792 0x25661b8841a9253 0xd0a2bcc5790011 0xca4328495b8092) (w 0xb7e17282de92bb 0xefc1dc80cf01cd 0x1b0c356863d0b5e 0xc5c1e386490c9a)))) (q (q (q (w 0x136430f8340819f 0x112a073c3a1095e 0x1a5435545af883e 0x1936468833e8c93) (w 0x1132307c6110c1d 0x1aae1948695883e 0x1ab61fd89511255 0x234625783291285)) (q (w 0x67a495c3f10829 0xd024a1c29f0522 0xca41e148399072 0x16c630885b092a3) (w 0x257e28788a905f9 0x15742ac84bf0a55 0xd54467861492c3 0x159c41148cf8642))) (q (q (w 0x159c41049638ac6 0x14cc27e843a92cb 0x67c170855892cf 0x13dc2ae452b8a56) (w 0xc5c405455b8ab6 0x6dc0ac455d8ffe 0x8624b4c12d0052 0x124c26342198262)) (q (w 0x131624984c4898f 0xc8a187c30f0769 0x4bc0b543238616 0xed624884aa82d7) (w 0x55a0acc12d02b1 0x122424f4157825a 0x1276244849c893f 0xc82109c1290425))))))) (q (q (q (q (q (q (w 0x122c25d4321860a 0x51609281448957 0x1aaa0a3c125028d 0xfdc1c444bb88ae) (w 0x1aae22e88d08713 0x572073c45d01cd 0x15dc004415d824a 0x15be2b780088aef)) (q (w 0x212004c5750011 0x166404245758b2e 0x165e2e78192810b 0x6b20c9c5d30325) (w 0x176c10941ad8bb2 0x84e2ee82128b33 0xd522e7c62506a9 0x18ac1aa45d38c4e))) (q (q (w 0x176e31683548bb3 0xe321aac62f06a9 0x1a7c27a438d8c62 0x189635184f48bbb) (w 0x148a27ac6a109e9 0x1af429146278d72 0x148e35d85228c57 0x15d21c6c6c30719)) (q (w 0x1afc0d645758d7e 0x177635f85dc835b 0x2122d3c66b0b4d 0x18442ca40858cd6) (w 0x17e635a85f88b2b 0x165a308c6b50cbd 0x1ad42e745978d6a 0x167635b859c8b9f)))) (q (q (q (w 0x15ba2dcc6b70b71 0x1adc2e9456f8d6e 0x1636352858c8ba7 0x18522ddc6a50b75) (w 0x1a342de46158d4a 0x18b6346868a8b7b 0x18da30bc68d0c2d 0x1a34004462f8d1a)) (q (w 0x64e34681928013 0x16ca2ecc68d0bb1 0x199c31c45b38cce 0x18de333865a8c63) (w 0x15da31cc6670cc9 0x199c2ed45778cce 0x180630186008bb7 0x17022c9c6030b25))) (q (q (w 0x180c2d545c18c06 0x163e301858e8b57 0x5a2dac6030b69 0x1d7c00b430b8616) (w 0xc3618680168c07 0x5a188c311002d 0x1f8400b465b8f0e 0x19963ee80168cbf)) (q (w 0x5a333c7c9002d 0x1fcc00b466b8fde 0x1a363f380168d17 0x5a34fc7b5002d) (w 0x1e7c00b46a18e02 0x5e36e80168d47 0xd7200ac01506b9 0x441ae400f801e))))) (q (q (q (q (w 0x48e09186028023 0x196a188c1330621 0x1da432f435d8ea2 0x196e3b286648c07) (w 0x19aa32fc75d0ccd 0x1df434546658ef2 0x19ae3b8868c8ccf 0x1a82345c7590d3d)) (q (w 0x1d54351468d8dea 0x5e36980168d3f 0x24b2350c4571251 0x22ac17f46a3827a) (w 0x160c43d82f68d4b 0x4f421846b5856e 0x4f444782228d6f 0x83410588cc8d73))) (q (q (w 0x1aee11482250276 0x1ae644b82d90d71 0x3c00880150fd5 0xadc11946bd902a) (w 0x1b0e2f982328d7f 0x13b429481f90555 0x11f4250853b0a66 0xed40de85368da7)) (q (w 0x1b7645482fa876b 0x1442380c2850d49 0x1e1e04c875f915e 0x2212286c6dd0a19) (w 0x10bc24481a506d2 0xca43d046dd885a 0x15640e782ea8f3f 0x176a3dac5251196)))) (q (q (q (w 0x1ea23e4c3f907ea 0xc5c40047dd895e 0x22ac41547e1901a 0x1fbe2b188288fcf) (w 0x1ad21dac3b50a65 0xa642c146b5850a 0x136a14cc2b70412 0x11cc1d0850b0c92)) (q (w 0x19264b480de8743 0x2ec3f9c9070775 0x21ee43883be9057 0x14ec29b81b31125) (w 0x57c0b288cc8367 0x224e2928558911f 0x7d60fd81f5033d 0x12bc0fdc1630895))) (q (q (w 0x58c2d748a9883e 0x22be10788cc9157 0x2336244848b09a5 0x2346093812502f1) (w 0x24a62ed8685093d 0xefa496c2110465 0x11ac404496b810e 0xf6c453496d88ea)) (q (w 0x1f1416d8738914f 0xb4c16a874c92df 0x22405a42d392de 0x25c609a822c92df) (w 0x14da4b9c1630899 0x5432f497586f2 0x136a4bbc00f0022 0x58411a44298852)))))) (q (q (q (q (q (w 0x3c008866692f3 0xf6c1de4667903a 0x25f616d830292f7 0x25fe20f84af0891) (w 0x13424c0c03b0171 0x64c2ff4983895e 0x15322ffc26b059a 0xee20e1c1c3038a)) (q (w 0x8541344985860a 0x19fc24e4987845a 0x6944c4c4890b9e 0x26362e786329317) (w 0x12724c7c2c30461 0x83c4c74991834a 0x264e1738892931f 0x10b24cac13511fd))) (q (q (w 0x13cc2264997891a 0x49c092817a9333 0x7140e085ae9337 0x10404980ba838b) (w 0x10b433886ae933b 0x11224cfc41f0a22 0x1cba4d0c3850716 0x1aca4d1c29d0536)) (q (w 0xab411849a58b52 0x26a6025817a934f 0x10c61b3836d0861 0x14da165c2cb0a99) (w 0x21924d5c22d09fe 0x206a432c2b30a3e 0x26b640b87cf10c2 0x10aa4d7c4f30855)))) (q (q (q (w 0x126429949b186da 0x26d602583409367 0xc2a4cbc489132d 0x12c05d430b805a) (w 0x26e600f817a936f 0x3c00a80110c05 0x26ee0b882348c07 0x172605d85c902fd)) (q (w 0xa3e14e8779051d 0xc2a324c649130d 0x1f444bb430b825a 0x25de1b0857a8ef3) (w 0x26f6244848d0855 0x232a4dfc51f0a99 0x19ec35749c1897a 0x19024e2c5111387))) (q (q (w 0x8ea152c2a5094a 0x7742ea49c782b6 0xa9c4c349c983aa 0xbf42e3817c9397) (w 0xa9416f8558939b 0x244c05d49cf8a4a 0x274616889609227 0xd0a4e9c67702f9)) (q (w 0x5ea4eac5a511fa 0x107c0b1842f11f2 0x275e29386bc91f3 0x116445583870899) (w 0x1af24ecc163083e 0x244c17e49db9136 0x25bc4ce857093bb 0x4418549819302))))) (q (q (q (q (w 0x2676008868a8617 0x26aa085c10b0b85 0x5433349df854e 0xa9c44d4667903a) (w 0x58c4e9844c93c3 0x20724e9c459083e 0x124c4f1c4970aaa 0x279e15282d093cb)) (q (w 0x204400a80110cd5 0x240e2d189028cd7 0x13124e6c1631399 0x25d432049e9839e) (w 0x12fc174855692eb 0x27b6281851893d7 0x3a22f4c5e902f5 0x59c11840e9856e))) (q (q (w 0xdfc22449ef856a 0x16432f437f8706 0xe0e03f808100d2 0x9603f802500f9) (w 0x1fa03ec5dd0d89 0x141c48c406380c6 0x27ce250853293e3 0x14021d0c1ed0741)) (q (w 0xa8c26849f5861e 0x39e19480e693ef 0x27e61948317067d 0x15b24fdc00f06b9) (w 0x444fd456d810e 0x11843c449fb802a 0x15ac309832093fb 0x2806254853893ff)))) (q (q (q (w 0x1e42501c3f10ab1 0xc5c2bd4a058942 0x2a4055835c8af7 0x12641cd84e8940f) (w 0x2ce02380b29413 0x12cc19383890719 0x21b42244389906e 0x21b6436844c871b)) (q (w 0x2292505c5031125 0x21843ca4a0d862e 0x39e02380e6941f 0xefa508c8370791) (w 0x114c2164a13929a 0x59c4574a15883e 0x59e11b8233125a 0x8c2457c3d30779))) (q (q (w 0x143a50bc1270252 0x28661e486998d32 0x2544584a1b860e 0x16043534a1d860a) (w 0x2d250fc2330a1e 0x23c05a47f38fe6 0x2e402587849443 0xe6c20b4a2384b2)) (q (w 0x289e04a83be944b 0x242a514c0f50829 0x44420a4a2b8122 0x28be18383c8945b) (w 0x892518c0910169 0x12fc2ad4a33913a 0x156c0e880f2946b 0x28e650886a6946f)))))))) (q (q (q (q (q (q (q (w 0x144251dc3071421 0x18f251ec8370d4e 0xc1404a83bf1476 0x28fe22a842a9477) (w 0x3a520c3b1082d 0x2641124a438752 0x291e150853a948b 0x25ce184830712e5)) (q (w 0x1442524ca3d0791 0xa7c29a4a4b8d52 0x21fa526c4a90a4a 0x1b0c3294a4f8a4a) (w 0xadc07e883a94a3 0x295625e800e94a7 0x235a52bc9270e41 0x24f252cc309060a))) (q (q (w 0x296e281852505d2 0x297634e85df0449 0x28b252fc46512e5 0xf6c2094a6187b6) (w 0x46420a4a638736 0x11dc025894494cb 0x96412d87850dfe 0x1052533c305060e)) (q (w 0xe9c19e4a69821e 0x299c3e380b1020a 0x196431782551446 0xefc1dc809107c2) (w 0xd341838a3b0f3a 0x16a41a88347060a 0x23f432588710ca6 0xf3437f8a2f0c9e)))) (q (q (q (w 0xc14513433d8fb6 0xd3653387e4868f 0x13e429a822b086d 0x11ec250851909ee) (w 0x295c3e34351869a 0x96c12a887f0dfe 0x18be183851909ee 0xf6c1cd83f10821)) (q (w 0x236c1dc833b0786 0x19e433e88710c46 0x18bc240878512e6 0x115c1828307069a) (w 0xcf619e83510fbe 0x1e121a6c51b0bb9 0xd1c52f86ff04c6 0x192c32788710cf6))) (q (q (w 0x1fb419e879d145e 0x15544f48558867b 0x17cc46143518a06 0x1ecc19e87da8823) (w 0x18be2788a1e867b 0x14ea33ec3db10b1 0x8242ee47b392b2 0x27a6104822492e7)) (q (w 0x287e15b80fd05f5 0x1184511c3071491 0x242405a4a278fb6 0x28ee29289f29213) (w 0x292a52bc46f0a21 0x28cc1df4a4b90e2 0x297e15c82f89467 0x299e1c783910ab5))))) (q (q (q (q (w 0x29ae10482b90465 0x8d2536c1630469 0x9f441a4a6f8be6 0x29ce0b1823694e3) (w 0xcf43f44a758be6 0x7a426c433d944e 0x241e48380b6944f 0x255253bc2a71105)) (q (w 0x28fa53cc525054e 0x288a184c309060a 0x1fa4125878508c6 0x28e42854a3f849e) (w 0x29f615682f894f7 0x26ca53fc3f11449 0x17724d9c42b07b6 0xf6c29c4a81843e))) (q (q (w 0x270620189c09507 0x1bfa51fca3f0679 0x8ea50eca3f143a 0x2d2542c50705ce) (w 0x7bc0fb4a87812a 0xca40b8833e83ef 0xf4c1aa4a898976 0xb1c4424a8b86da)) (q (w 0x22443cd4a8d8586 0x2a3e04880950e3e 0x6d4548c02d02ad 0x13f4549c437086a) (w 0x2a5625088830a66 0x25f254bc2a70e3d 0x26c2bc497d822a 0x543464a99811a)))) (q (q (q (w 0x1a36384800f0022 0xb7414a8a01033d 0xb7c4f84a0185c6 0x2a6e13b819e93e3) (w 0x2a7629b8533037a 0x19ae408800f0cd5 0xf1a510c0f71441 0x25e40a246998d32)) (q (w 0x17542e885770b76 0x7441cb84c48b77 0x8d401a83c883a3 0x1acc35385f3106e) (w 0x170c2c0823492f3 0x24961948924953f 0x2a862f888db078d 0x176c2914aa38b06))) (q (q (w 0x1a661fd8698954b 0x269605a89a50a21 0x277602281e713b9 0x4ac09383290899) (w 0x49409389a8954f 0x15f435785109353 0x1a662b186989553 0x2a9a236c46d0ec5)) (q (w 0x11e44d485c31166 0x1bcc11f874f0ec6 0x2aae12187730482 0x1fa541ca830771) (w 0xef2556c3b1023e 0x7a44684aaf9496 0x27145534ab188ea 0x144453786b2938b)))))) (q (q (q (q (q (w 0x2aac3ab8129024e 0x2ace2308762954f 0x3c00880150245 0x106c1ca837b07b2) (w 0xec455680810832 0x74c0f386d1023e 0x266c468876f0072 0x118c3b58aa91562)) (q (w 0x94c3b9874f0eb6 0x2712040c25b04ae 0x1d8c1e6877308c2 0x2acc55340818102) (w 0x48c12a87728247 0x1d3c232876286f7 0xe56091877304b2 0x21fc38a810111e5))) (q (q (w 0x169c461877b0a4a 0x5ec2e185cb0b02 0xe540928129024e 0x20437982590e9e) (w 0x2aac3ab837b0eb6 0x1d8a1bdc1230ee6 0x9643a7837b0096 0x48c3b980810de6)) (q (w 0x48e19489408103 0x239c1e3437b8976 0x172e1568a16872b 0x189a040c0810eed) (w 0x11cc2b083210c2e 0x1d9c29984a10ede 0x146c3bb818f000a 0x1aa422a8510800b)))) (q (q (q (w 0x2043a988fb112e 0x1aa42878511000a 0xf6c1b383d5112e 0x2541de83bf11f6) (w 0x1d4c09581290d3a 0x172c3ab40058102 0x1c5408b82470606 0x9f417a80990eb6)) (q (w 0x2344111822703a6 0x144435985cd0bce 0x4a42c0812508c6 0x1437980810ea6) (w 0x1d5c17888d2822f 0x49c12e824b0eb6 0x88c0c7c0810ea6 0x4a428886b30bce))) (q (q (w 0x2acc0408753024a 0x1bcc2c081170e9e 0x26438a4005800a 0x1d4c1ed83ed077a) (w 0x222411141178102 0x4a428786b30bce 0x45c0408753024a 0x4a434e851b0eee)) (q (w 0x163b980050256 0x1d3a08bc4790ec5 0x1d9a08bc11704ba 0x1dbc292895508da) (w 0xbc62b185670ef6 0x9f417881170eb5 0x23ec11185110de6 0x142ef86a70a1e))))) (q (q (q (q (w 0x1d4c3bb81250252 0x1d9a002c7730102 0x11d4237876f12aa 0x45c0c7874e822f) (w 0x88c28886f304fa 0x1d4c092812911f6 0x1aa428d850f0102 0x21c42f985e70d3a)) (q (w 0x1dcc00286470c7a 0x163bb812b0252 0x243a08bc8a311d1 0x2043a981270652) (w 0xfb429b41258ec6 0x1d9c250876e824f 0x1d8c4d4831708ee 0xef41df83db0a66))) (q (q (w 0x1a742be86450a36 0x23ec2ef85e30bca 0x4a412786f3012a 0x1d5c126874f0256) (w 0x1d4c0028777024a 0xe3c20d40058102 0x49617180f28103 0x85c490406b80d6)) (q (w 0x4ae44e83bc8253 0xc8a0c7c27d114d 0x129429d402d805a 0x128c1d684ec842f) (w 0xbd61f487b285e3 0xd1c1c7ca3f0dfd 0x11b622a8694868f 0x22a2237c4891515)))) (q (q (q (w 0x114c4bf447388be 0x11e607c86b488eb 0x3a22e5c455133d 0x14944ba40e981fa) (w 0x1ad624489288d2b 0x2772368c507139d 0x116447c46f3820a 0x43608683828dff)) (q (w 0x22aa1c1c3f70711 0xd8c4bb438988b2 0x1d3e23d8a948e2b 0x235a1c1c39d0705) (w 0xfb453b4753883e 0xc2e00a830a8eaf 0x1c0a3adc46313f9 0xefa363c93b0d8e))) (q (q (w 0x280c1e347639502 0x58c1048a6e8ecf 0x72c08581788ed7 0xe240b18459038a) (w 0x58c1048a9e8217 0xda426689908edf 0x1dac33a842f085a 0x165c33f876f02f2)) (q (w 0x42c20f816308b2 0xe24245813d0412 0x1484312410b800a 0x14841b489888a43) (w 0x10b426681a50216 0xcf43b58675085e 0x5e41c489d9045e 0x133620f816308b2))))))) (q (q (q (q (q (q (w 0x122c2e8849b0955 0x89a290c0050d12 0x144ff41438286 0x1a2644e82288cff) (w 0x14d41ed827d077a 0x43c065476f8a66 0x56406e80df001a 0xfb438f40cb92d2)) (q (w 0x149c1f3889081bb 0x1914043893e82b3 0x10ac09a86731356 0x14ec24c841f0dfe) (w 0x12c3e6847111c6 0x9643c188830f96 0x90c3d8825b0dfa 0x12ea1f3c3ed054e))) (q (q (w 0x2a2421746ff8c7e 0x190c45988fd0ce2 0x1dce20f88e90c7a 0x2da1bbc3770a75) (w 0x12c3bbc329107e 0x2443d9c7cb0ef7 0x9643c183e70e3e 0xf221f3c25b0dfa)) (q (w 0x74c504483f8652 0x19c40bf8341085a 0x1052444c57d11fa 0x141c4c9489d879e) (w 0x210642080b49147 0x107c224c3290891 0x180e40286029153 0x2582455c3e307d2)))) (q (q (q (w 0x232c25f81bd153a 0x14cc251860307fe 0x20144e088ab10b2 0xf220dec5250ed2) (w 0xd542bc86038656 0x22ae00288370706 0x1eb438782410f85 0x174c33083fc9187)) (q (w 0x235e3f8881b11a3 0x238e257856109a5 0x272473c2110469 0x166e002856b0b36) (w 0xf1a479c1a3028d 0x5400b48f9947a 0x5e3728011001e 0x14e2040c0810829))) (q (q (w 0xfac20b48fb87da 0xb6c49e4921875a 0x179c16c86a285b7 0x25428886b30d52) (w 0x13640d286b49253 0x6ec54d41a589a2 0x3b406c80db039a 0x1b042a840ed81de)) (q (w 0xda424d888481df 0x6ee002842f085a 0x73628e83f30a95 0x15322a5c3f5078d) (w 0xfdc442462f8c5e 0x20ca360c00507e6 0xeac00748338416 0x12a4299493b875e))))) (q (q (q (q (w 0x3f405c4941876a 0x1aee00286ba92c3 0x1b72447c005111d 0x142b546dd800a) (w 0x2600280088ad7 0x15e22b7c0050add 0x142b84579800a 0x15de00285768ae3)) (q (w 0x175a2eac0050ba9 0x142e845d7800a 0x165e00285968ba3 0x22120c9c0050325) (w 0x144e44885800a 0x25d6002898092d3 0x59a2ffc0050bfd 0x145464167800a))) (q (q (w 0x25fe0028a9892ef 0x1f0a002c0050b75 0x17522ddc70f0496 0xca423a49818aee) (w 0x10b41b4849c9327 0x266e09e841f0ea6 0x16fa2c4c56b0b11 0x232a4cfc1450aee)) (q (w 0x1f143e189a98a06 0x15461fb8550938b 0x17741de83d51549 0x107c50649c990e2) (w 0x27760488840939f 0xf024fec57906a9 0xe4c34649ff85da 0x274448c8a0387b2)))) (q (q (q (w 0xa74320886106f2 0xa9438486f513ce 0x1aa42b6822c93a3 0x1c342e58511026a) (w 0x11644e884fb0a06 0x126443083db13fe 0x15b6382829d0c82 0xde448c8a031125)) (q (w 0x274614e864110c2 0xa7429289550ad9 0x279e279844a8adb 0x1a9c2f988b3046a) (w 0xf0428881630d66 0x12b4385845b05da 0x1c342b685070df6 0x1a324e8c9d10a06))) (q (q (w 0x156c1ec84038806 0x1904430837913a2 0x21c55749d1853a 0x232a4ffc4fb045a) (w 0xf6c4ff83e30806 0x19040dc886106f2 0x15b43858467053a 0x27441688a4d0e0a)) (q (w 0x1c321bcc7090dea 0xe221bcc37904aa 0x1c341e085111386 0x1c2c176845304aa) (w 0xb4452687050ada 0xde425687090dea 0xde64e882d50df6 0xab416a85830df5)))))) (q (q (q (q (q (w 0xdd61ba83768807 0x1bec104813d044d 0x1c3437e82491096 0x89400f899e86ef) (w 0x3f4420401f8446 0x6540cc82aa88a7 0x119e1428a448333 0x255a2b6c31513f9)) (q (w 0x14d24abc491092e 0x10da4cfc491092e 0x12441ac8435005a 0x12c3fc4359892a) (w 0x27461ed894a9387 0x2aba469c16311a5 0x86428049ff812a 0xd944c683a48433))) (q (q (w 0xf1c26c81cd07ee 0x1f8c24384af11c6 0x26362d480b68a03 0x1122501c3f1078d) (w 0x140c2ab4a0989e6 0x6a40854a0d903a 0x82446982230586 0x170c4598581112e)) (q (w 0x4f42e282d9085a 0x1dca085c459083e 0xa3c4cf4a17862e 0x5e2147c19b1032) (w 0x246440c4a3f8216 0x2644a587f8948b 0x125c248853307b6 0xa84394828f0f4e)))) (q (q (q (w 0x5fa537c819133e 0x125c29948c5918a 0x2a4421a4a778922 0x12440cb8a81886e) (w 0x2a2e4028a89892a 0x8b2522c4931489 0xec42724a8d84fa 0x80c10284910926)) (q (w 0x255a54ac19b032e 0x158c52f4a9984fa 0x201443c843694bf 0x1254248819d0336) (w 0x206447d872890f3 0x9f454dc28511f7 0x221254fc49705f2 0xd940d4837f13de))) (q (q (w 0x26fc27884ef0a3a 0x12bc41e88e309b2 0x74c3f1848708b6 0xae442388b30b02) (w 0x23ea1bfca6f0fa2 0x204410086e50206 0x297c17e827d06fe 0x74c24884970572)) (q (w 0x1acc3078a6f0fa2 0x14021bfc6af0546 0x12bc41e84ef0892 0x1b94100881108b6) (w 0x20dc53787d103a6 0x1402471c8471166 0x20dc0e98a110652 0x804408845b108e))))) (q (q (q (q (w 0x1c24280c1050dca 0xbfc53787d10496 0x2a9653787d103a6 0x9f424884971535) (w 0x2a6c11f87a69537 0xa8c1bf87bd154a 0x1f4435986af0c1e 0x604116437f94de)) (q (w 0x95c38480b5010e 0x29bc3e8827d05de 0x124c203855a954b 0x1ef415682b70e8a) (w 0x1a9c1bf881d0a0e 0x2a9e53787d10a1e 0x95c384810111f5 0x2a9c17e82f904fa))) (q (q (w 0x183c0e98491092e 0x29bc3e8850f0d66 0x17741eb862691f7 0x121c0c9841f078e) (w 0xbe411182af0282 0x1f4410489ef03a6 0x2342b84aa794de 0x25e445683b90042)) (q (w 0x174440c853907b6 0x2a9c13e828304fe 0x1244243849708aa 0x21c42f3860f0fc6) (w 0x27bc35388370d52 0x17cc53787d10412 0x2a0c40c44878d66 0x4d4189822304fa)))) (q (q (q (w 0x121c4028437086a 0x1ef447d87a70412 0x179c438881d0a0e 0x1acc35486a706fe) (w 0x125424884970a1e 0x2a6c28082fe86ff 0xae43de824b0e12 0x1a9c359860f03a6)) (q (w 0x1f4428786af0546 0x155c40e448794de 0x124c24b82ad090e 0x183c0e98491153e) (w 0x29bc3e8850f0d66 0xdfc522448786fe 0x29bc3e881d314fa 0x115428586b30c1e))) (q (q (w 0x297c11f87bc892b 0x1acc3078495103a 0x1f440e984550a16 0x125624387a714de) (w 0x4141f888e313c5 0x2a94384895f117a 0x1a9c0e9849304ae 0x1abc15186b30b52)) (q (w 0x1f4443c84550a16 0x101c2af450194de 0x125c15682b9103a 0x1b0c359455f8926) (w 0x8fc3de8501040e 0x21e424a84550a16 0x157c1bf84870f4e 0x140410386bf0e8a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4424a823f0f7a 0x1acc2f9837f14de 0x1e9c43c84550a16 0xd64402437f890e) (w 0x1ac4311833b062e 0x118419485110ff2 0x204427287f90736 0x1244249837f0ace)) (q (w 0x14621acca6f0fa2 0x232c1bfc5330812 0x140c2488493092e 0xd6440a8819090f) (w 0x140643d8678892b 0xd661ac824d1029 0xc5c40885870675 0x13c443c883d08ae))) (q (q (w 0x1b242c182330f4e 0x193c46d85f311fa 0x1ef415c83c90ca6 0x124c3fc832906b2) (w 0x207453787d10922 0x217c17c4359892a 0x157e1f682aa892b 0x11640b1813d147d)) (q (w 0x29bc1ac8a948d87 0x1f8e18b875286b3 0xf222c4c589009d 0x404394485f865e) (w 0x2664118487987da 0x1aca471c5f31166 0x20fc3fc48fb94ea 0x14444ccc6a7106e)))) (q (q (q (w 0x28fe1ac845113c7 0x132e34b84cb1151 0xb6447e867b0856 0xc5c1e1864b0c9e) (w 0x1fe4408841f0652 0x114423f8481100a 0x12c07e8830948b 0x1fe4194824f0e12)) (q (w 0x1d141758a450f1e 0x155c2aa83f1080e 0x125c51f88150a06 0x1f440ce819b0926) (w 0xf2a418c35914de 0x1e9c025813d1112 0x124c12782430e12 0x201420f878f08a2))) (q (q (w 0x8143fc832908f6 0xd640cd8a6f032e 0x12c12d87088797 0x74c36189d30f4e) (w 0x106408987448d87 0x1ef41e583f107f6 0x20c440e85170d86 0x201427182030f1e)) (q (w 0x8143fc832908f6 0xd640cd8a6f032e 0x138e2f982368797 0x206453b83db11d1) (w 0x1144224867910e2 0x11fc402841f0ff2 0xf2c2408811095e 0xf2e418881d06b2))))) (q (q (q (q (w 0x144a28bc9c302fd 0x158c1ac84511332 0x29bc3e883cb102a 0x5e21acc831103a) (w 0x138c35943cb911e 0x1dca271c1630572 0x19dc2d7451388ca 0xcc43fc467791be)) (q (w 0x1a6c3a9847509b2 0x170c2e682d91166 0x159422f81e90b8a 0xd642738811095e) (w 0x7a428b84910926 0xd64273881108be 0xcc609e84910926 0xcc44f2837f1031))) (q (q (w 0x9243e88491092e 0x93c38482430f4e 0x2a2c282824d0f1e 0x11ca198c243049a) (w 0x4f411485df1166 0x1c243948805011e 0xa843d38a890f1e 0x2044147825f04c2)) (q (w 0x1244249835909ce 0x267c13e83310f7a 0x23e40c8487103a 0x6740cb825b0abd) (w 0xfb45188728851f 0x18242d1828f0e12 0x14cc4cf827d05f6 0x1f4415c84970922)))) (q (q (q (w 0x207419887bd011e 0x1c22198c819090e 0x1594198828f10f2 0x121c40e808f0fa2) (w 0x125c40c899f0a66 0x124c1ac84e71022 0xae4506408f8922 0xa3e2498497055a)) (q (w 0x125c28184070aa9 0xca449343318926 0x11ce41b883e86ff 0x1aaa243c1350451) (w 0x2204224451782c6 0x157e48982fe8aab 0x124424b83ed0a65 0x170e46489348b47))) (q (q (w 0x17a2304c61f1369 0x234c09e804b02c6 0x9243d387090f7a 0xab4228825504c2) (w 0x2014240878f0ff2 0x187e047881108f6 0x255a361c86f0445 0x145440e85570602)) (q (w 0x1d162498497011e 0x168c17582430555 0x65c32082eb8662 0x155c248819d0336) (w 0x125c0478515103a 0xcc640c87450926 0xbe4302858111a5 0x58c085891c8e8b)))))) (q (q (q (q (q (w 0x95412487a70f7a 0x20c615c89cc8ea7 0x4f417f85c702fd 0x1ef412187a71532) (w 0x1b940f381051062 0x12c3a987d10762 0x11ec274878f100a 0x124c40887f90902)) (q (w 0x23c22883590922 0x1e3a1acc7090662 0x9243de825f0a2e 0xd642e3c3310ff2) (w 0x9642d182aa8dcb 0x267c372819d032e 0x90c41887bc90df 0x168c39482ab0202))) (q (q (w 0x1e3c0f487f90096 0x6740cb899f10de 0x1c24198808f08a2 0x206437287d106b2) (w 0x1b0e09e86c286b3 0x1e3c23d880511a6 0x2a6419882b904c6 0x82413087d1011e)) (q (w 0x93c3de825b0f4e 0x7a43a246e586b2 0xae454c86e51022 0x1f443de878f0f4e) (w 0x984127826304b6 0x2832198c33106b2 0x124c24b861f0ea6 0x2014240878f0ff2)))) (q (q (q (w 0xd66047881108f6 0x40404883171055 0x168c299872907b6 0x12c1ac87d11032) (w 0x1e3c3fc8491092e 0x204423d88050902 0x8243614359811e 0x1e9c14788d31532)) (q (w 0x93c12d87d10f7a 0x20141ac870904c2 0x2044240847b0f1e 0xd662e3828f811e) (w 0x207432082eb1231 0x65c3e885651032 0x12440ce819b0926 0xa3c198808f0a2a))) (q (q (w 0x223c226408f86b2 0x66e04480b6832f 0x4fe09f831f085d 0x6760b2832f08d9) (w 0x156a147c04b0685 0xcc1e442eb855a 0xd6601a85788663 0x136a061c2730185)) (q (w 0xacc2ea427386c6 0x5fc09b8491857a 0x124e0f3804905f2 0x205224bc3ed148d) (w 0x1fe228ac08f13c6 0x1454047881508c2 0x14560248340811f 0x271a2d1c2af0ba1))))) (q (q (q (q (w 0x17341118179040e 0x19541f045c78bce 0x22bc1fb861f8b9e 0x1b9601d80b68d87) (w 0x1362384c03502f9 0x1242394c38b0702 0x1b02143c6a5050e 0x136426987150936)) (q (w 0x233415982bd0a92 0x14b416e827a8e8b 0xa4c0cf8015018a 0x1a4036806f06ba) (w 0x1a60478751042a 0x269213dc4071145 0x34c17c429381fa 0xf82296c95f01a7))) (q (q (w 0x69c3524753869e 0x5f40bc80b1028e 0x11bc33f83b88f1f 0x111c43484d306ca) (w 0x15dc2bc85bf0f1e 0xf1c1e48729065e 0x1aa443886b30b9a 0x22404986a7106e)) (q (w 0x1abc151856703d2 0x217c2bc47a78a22 0xc841e983b88f7b 0x28623e8c61906aa) (w 0x12442a847f9865e 0x9c413682f88aa3 0x11bc21548058426 0xf5c314831b0772)))) (q (q (q (w 0x21c41e383c9070a 0x1a9c41b86a905b2 0x201434e848f0a22 0x183c3de85770ae2) (w 0x144435388370d66 0x107c3fc80890126 0x26c41dc47f99446 0x2a1438948118636)) (q (w 0x1a7240ac71d0e62 0x166624781910b32 0x1cac4b18a4f12c9 0x203428381bc9033) (w 0x12aa40ec7b91016 0x5bc2d7846d070e 0x1a1c34789910b96 0xa9c29d41c5838a))) (q (q (w 0x1c843f683db0932 0x2192184c9850612 0x12dc2ea835507e6 0x172c0b785af0916) (w 0x15dc34381c51322 0x6740ea81dd0f7a 0x22cc41b830902df 0x24c04886a7108e)) (q (w 0xb6420f88110112 0x71628886a910e2 0x112a1c3c3ed13bd 0x184432a446d8956) (w 0x22bc1c283e107fa 0x20dc2b183c70792 0xef41b382930d4e 0x14443548871077e))))))) (q (q (q (q (q (q (w 0xf841ea869c8c23 0x1ef42bb865d100a 0x5c42d743d5906e 0x19542e7848b132e) (w 0xf24457838507c2 0x18441ea819b078e 0xb6435985a90c1e 0xd9c182821b106e)) (q (w 0x21c41df831f077a 0x22cc0ce841f0d52 0xf1a1eac5110d4e 0x4044d246119342) (w 0x27ea1eac3d50e43 0x56444e889b080a 0x20ae047810f054e 0x1e52418c10500a1))) (q (q (w 0xef41ed85091056 0x1cd428886a910e2 0x262c2e548658526 0xf240bb88af070a) (w 0x16a40b7819b078e 0x211c45988370d66 0xef41b383050d4e 0x1aa443883bf063e)) (q (w 0x184431441778a22 0x20dc00485710b32 0x7a40bb46119166 0x19741f0417787aa) (w 0x21a62b3881887ab 0x25943df827b0e8d 0x142437c56712c6 0x219243cc3550b1e)))) (q (q (q (w 0x5dc3908719015e 0xcb40e6861e90cb 0x211c4598475095e 0x228c3ca48898d4e) (w 0x2224464c797080e 0x1c84432879110de 0x1e341de8367060a 0x21c41df82930e6a)) (q (w 0x5dc3c085110d52 0x20541c3855c82ef 0x5dc04880870842 0x2954332455d8ac6) (w 0x2a405582e70ab6 0x24841c387c30fde 0x228c3984721811e 0x158c390871d0e5e))) (q (q (w 0x1c4c1c3874a8e43 0x4d40ad855d0e42 0xbdc2e585af01ea 0x62c136849d0956) (w 0x81c1098271030e 0xf4c1eb83b90d3a 0x1acc30788bd07e2 0x15dc2b184c9010e)) (q (w 0xd3c3de868f0d0e 0xc24308854b07a2 0x67404480910ff2 0x20440bb80931166) (w 0x107c354887105b2 0x144435388370436 0x61e02589f882b7 0x5dc26481c502b5))))) (q (q (q (q (w 0x7a43f2816e82b7 0x20440ad88690ff2 0xb64438821b083e 0x211c45988370d52) (w 0x24c04885110d4e 0x1c220adc1770112 0x5be2bc83c90076 0xff20c5c48d0b31)) (q (w 0xfb432441c58cc6 0x1a6439a4213854e 0x84c42c810f0f2e 0x2bc28482a707da) (w 0x21c210879505da 0x5dc138c0910e32 0xc6c1dc415b82b6 0x239c24589fc82ef))) (q (q (w 0xcc4184c1630712 0x2dc4578367063e 0x16a42f983bd077e 0x22cc35488710d66) (w 0xf1c1e48385145e 0x157628886a7106e 0x14842e881390b95 0xabc15a82b90916)) (q (w 0x67447d83890ae2 0x24c04486a71166 0xf241c28a2f0aba 0x14443538837078e) (w 0x41419888788a43 0x22bc1b38317063e 0xef41df80b5016e 0xf1c1e48385145e)))) (q (q (q (w 0x1a9c41b878d04e2 0x1acc2d486a910e2 0x56e0ad85210a22 0x1f62138c29d152d) (w 0x16663d8873b04f6 0x1eda324c87f0e39 0x108449f8709847a 0x1ac4311818702b6)) (q (w 0x61e28886a910e2 0x8f438e8a4f0f89 0x8f43e147218b32 0x152c1f987210fae) (w 0x61c04880890c22 0x107c0ce813f1022 0xb64438815b0436 0x1a9c45988370d52))) (q (q (w 0x173a0c3c8f90a22 0xf8451c8655070a 0xef41df8367115e 0x5ea308c6a910e2) (w 0xec1e48721806a 0x1fe613889868fdf 0x205619e823d0f8d 0x83c2fd854b0599)) (q (w 0x15bc0e5854906aa 0xe243de8811046a 0x107c0b1819d11f6 0xb6443886b30be6) (w 0xf241c288b30d52 0x14443538837078e 0x17ee2ae80890126 0x1a7409a829b11fd)))))) (q (q (q (q (q (w 0x12344cb87cf0e4e 0x21c04885fb091e 0xb6440a81870aba 0x56c28886a90d4e) (w 0x1e0c11e8780830f 0x21214dc15b030e 0x3fc07d80c38186 0x15e4028892d0422)) (q (w 0xcc41aa85ab0b1e 0x22bc1b38317063e 0xef41df80b5016e 0x3ee1e383c9070a) (w 0x157608e83ed1139 0x24438c879507e2 0x20dc14d83c701f6 0x1ac42f985a910e2))) (q (q (w 0x144435986a90d4e 0x61c3c2878d0f06 0x56e057850902b6 0x61e40687571045) (w 0x12c02087f7119d 0xd9c1e480b7070a 0xef41df88af060a 0x21c435985a902b6)) (q (w 0x144435388370d52 0x1ac030429b91f2 0x314063865f033e 0x1fe406d8029036e) (w 0x1f5c08782a701be 0x1d743d8873b0e3e 0xfb43eb406b811e 0x1ae38f806b036f)))) (q (q (q (w 0x5bc2bc88f30fdd 0x55432f416f8b82 0x1f5c05480ab0ff2 0x1cec1aa835f00d6) (w 0x1ae3e687cf0f62 0x16f400481470fdd 0x62641b81890316 0x5ec28f84470a99)) (q (w 0x16fc479896905e6 0x69c2a382f88317 0x201422281470d3a 0x16fc0c5817d02fe) (w 0x2e419788470aee 0x51e0c488370792 0xbec221826d0d39 0x25a4248851f137e))) (q (q (w 0x1a720c5c84703ba 0x20140eec547088a 0x16fc0c5895f0f1e 0x51c01d80b10aee) (w 0xff403581478ac6 0x16a430780af0a12 0x19a4048808707e2 0x224511816f0312)) (q (w 0x56c35985cd0126 0x20dc1e483850436 0xa6c47c83d30d4e 0x138c3e5406b8a22) (w 0x1ac43118363051e 0xf4c1fe806b076e 0x19a447c83c9070a 0x24c0448a2302de))))) (q (q (q (q (w 0x173435388370536 0x86c0ad85110d66 0x5bc32e809107c2 0xa6c04980891446) (w 0x1acc2e686a7106e 0xf4c10d815b0a22 0xa9c42c406b91f2 0x1c7c3eb87d90317)) (q (w 0xa9c292873084db 0x2272221c88313e6 0x110c39786eb0236 0x110e2848819103a) (w 0xac417d826f01c9 0x1960ea896900ca 0x9ac22285230d39 0x1a944af878f100a))) (q (q (w 0x16fc3d3844300ca 0xec02285910aee 0x9b407e896112ea 0x6241aa8363051e) (w 0x16c42d4860f015e 0xf2404886b10c46 0x24c0448a2302de 0x1acc2e686a7106e)) (q (w 0xedc1ed821b0a22 0x7561ed826c81cb 0x754137c2b714e5 0xf4c03583fb01ca) (w 0xe1404883f10be6 0x20dc14d88f90792 0x56c28886b30d4e 0xd2419487d080d7)))) (q (q (q (w 0x1f2a0eac3fd01cb 0xfcc1aa82b1862a 0xe143e781d50f9e 0x5bc33488f90792) (w 0xa6c04980891446 0x1acc2e686a7106e 0x1ac1dc821b02b6 0x110e28886a910e2)) (q (w 0xf242d4860f028d 0x2245118189106e 0x1a9c35985cd0126 0x21c40c481d50a22) (w 0x19a41e483850d52 0x24c0448a2302de 0x1acc2e686a7106e 0x138c28841478a22))) (q (q (w 0xff41a980e483ab 0xe14221814703aa 0x5bc33488f90792 0xa6c04980891446) (w 0x1acc2e686a7106e 0x1aa4438821b02b6 0xcbc2b540e58a22 0x6dc13644438bea)) (q (w 0x61c39841b78e3e 0x29e438b41879052 0x1edc3ff808f0da2 0x61e40c881d030e) (w 0x16f6222862b0d39 0x257c3c7880504d6 0x183c0c380650d4a 0x1142a580910b62)))))))) (q (q (q (q (q (q (q (w 0xd2c07e89750b22 0x1aa443883b90642 0x16fc2e6816f0c32 0xf2401d87a70aee) (w 0x22404986a7106e 0x2584025821b1446 0x9bc28886b30b52 0x1ac07283fb036e)) (q (w 0xfc435985f302b6 0xf241c2829b0122 0x23e428886a7106e 0x25e44ca87ee808b) (w 0x1a9c41b86b30b9a 0x8d42a489e680cb 0x1ae3848163046e 0xf4c1fe88b30be6))) (q (q (w 0x5bc33483c9070a 0x173435388371446 0x39610d85110d66 0x394147836307a9) (w 0x1ac431183b707a6 0x224511816f0122 0x173435388370126 0x39610d85110d66)) (q (w 0xc841a4806b07f9 0xf241c288b30be6 0x288c0b786690c32 0x1acc2e686a7106e) (w 0x1aa443883b90436 0xf2407283290a22 0x1a9c41b80930112 0x7ec0c4406b8a22)))) (q (q (q (w 0x173410d848b091a 0x39635388b30d66 0x61e3e188610f89 0x4d425581e102f1) (w 0x13cc2ea822d0896 0x8d416282c1040e 0x1942bb816314e6 0x3944d1823d030e)) (q (w 0x5bc34788b30be6 0x86c35985cd1446 0xf6c28886a7106e 0x2240498091010e) (w 0x1c741f687c280cb 0x5f20c4c23d030e 0x6b20dbc17b11e6 0x7844d1828b12e2))) (q (q (w 0x13cc2ea844b0956 0x8d416282c1040e 0xcbc0b18a730aee 0x3941b4836b0312) (w 0x22cc2f983210886 0x5bc34786190792 0x173435388371446 0xee4176821b0d66)) (q (w 0x39628886a910e2 0x1c9c20a83ed102d 0xf3c05c835501ea 0xee4072804b062a) (w 0x1ac1fd854b00ca 0x21c42d480af0a12 0x24404383f10d52 0x288c0b783c9070a))))) (q (q (q (q (w 0x1a9c41b80930112 0x86c28886b30b9a 0x1ae0e582cc80cb 0x23e414d80650089) (w 0x1a4092404582b6 0x54c063805b033e 0x16e11680db01be 0x19600e83330cfd)) (q (w 0x23c10a875100b5 0x7419988ce80b7 0x1a61e480b7070a 0x56c47c80e5915e) (w 0x1acc2d4878d0f0a 0xefc1b386a7106e 0x14443548871077a 0x3941e34125808a))) (q (q (w 0x3961de83bf06ce 0x5540a9805b00c1 0xfb4153822d01be 0x43c10a835f0f2a) (w 0x19fa02dc3f10e6a 0x5be1948785065e 0x281c0aa89cb0f29 0x2bc39a850900b6)) (q (w 0x18bc223823680b7 0xff42b182b90313 0x6b61c2856f0cc2 0xd2402d8781065e) (w 0x211c3c5878502de 0x1e0c41b83c9078e 0x2584199878880b7 0x16a42f9815b00b6)))) (q (q (q (w 0x22404980870d66 0xf2409280910e32 0x1e0c28886a7106e 0x1e1430f405b808a) (w 0x20dc1e483850f1a 0xeac1cc41cb87a6 0x67c25680710022 0x31c03084d106ba)) (q (w 0x37c3c880c9018a 0x1cd4087882b01b6 0x54c3cb86990ac6 0xa9c4c3885902aa) (w 0xd7c1b1836d0f2a 0x16c1dc83db0396 0x1e2c3a880af0a12 0xa8c354887102b6))) (q (q (w 0x24438c80870d5e 0xc941e383f1024a 0x144435388370792 0x16e04780450f06) (w 0x5ba038ca670765 0x20dc1e480890126 0x4940ad85110d4e 0x1ef41aa415b808a)) (q (w 0x56c1dc83d302df 0x1aa4438878d0f0a 0xf241c280890126 0x14443538837078e) (w 0x260a0adc045024a 0xfb441587910ac2 0x15bc33083fd0f2a 0x1cd41c287850a12)))))) (q (q (q (q (q (w 0x1e5c52787948397 0xda419781cb07f6 0x1abc15180af06c2 0xf1c1e480890126) (w 0x1c6428886a7106e 0xd2402281250122 0xf6c44e415b82b6 0x142408e815b0772)) (q (w 0xfc43548871015e 0x14443538837078e 0x494048871900b6 0x223c4704045808a) (w 0x496143895e80b7 0x1cdc3d6827b0f5d 0x64c2fb415b8f32 0x5434f4193851a))) (q (q (w 0x20dc3d280688397 0x83434e4069860a 0x394032848f091a 0x20dc03483c9016e) (w 0xd9c18288af0dca 0x21aa034c3bd077e 0x1aa443880690842 0x144435386b30b52)) (q (w 0x184406a89a483c3 0x24a409e84890452 0xefc18285e703c2 0x1aa44388069077a) (w 0x144435386b30b52 0x2042034c8f9008a 0xfcc0ad41e1883e 0x1e740b741fb8a96)))) (q (q (q (w 0xe140f081fb0f4a 0x1aa416c88710792 0x22428886a7106e 0x1eb20fdc521012a) (w 0x7ec3cd82158aba 0x23ac1f880af0a12 0x29043d441fb812a 0x2540fd8146850f)) (q (w 0x14cc3d3884e828f 0x25843d7804b0a4a 0x1e742d4814707f6 0x23ac1f685110d66) (w 0x51e04a81fb0f5a 0x1cdc145c10f1139 0x159c50f428d87e2 0x14cc13e828d109e))) (q (q (w 0x7543d7852510b2 0x14243d683ed028e 0x7ec475860f015e 0x1e6c28886b3012a) (w 0x1a4022809511f2 0x3c00881ca828f 0x23ac10a81468397 0x2bc0228069012a)) (q (w 0x1a647c83f10a12 0x1a40498041016d 0x10628886b30b52 0x1a614181410451) (w 0x2dc4d280331061 0x23220a3c58f0792 0x1e040a3835507ee 0x1ac418f80fb062e))))) (q (q (q (q (w 0x20dc35985a90be6 0xd9c3c687850d4e 0x23e445783bd077e 0x1cd428886a910e2) (w 0x1dfc04a87830526 0x16a40728041008a 0x1e1435388370d66 0x1043bf80950f1a)) (q (w 0x11428886a910e2 0x14407f8610828f 0xf2405b89a50066 0x16a41fb83550b1e) (w 0xd9c35388370d66 0xc5c18f88af077a 0x1aa44388095077e 0x224c3ca40518a22))) (q (q (w 0x1443cb850705aa 0x17cc35880fb0f02 0x1a9c41b86b30b52 0x1dfc04a878d0f0a) (w 0x11428886a910e2 0x51c47c83f10082 0x20dc35985a901ca 0x2543c687850d4e)) (q (w 0x1aa443880410efe 0x1c3a022c0450a22 0x1be438886ef149e 0x15e41968354828f) (w 0x1cfc13d880083f7 0xffc34642158f6e 0x1e8c51d87a8851b 0x5ea14dc7ad0f5e)))) (q (q (q (w 0xca40b1867f0046 0xc9c4fe406580ca 0x91c3cc43258632 0x159c0f488cc8667) (w 0xdae12087b08697 0xece196815f1109 0x1efa1eac2410f89 0x224439244438482)) (q (w 0x1c42255c5251476 0xde637c870f06f2 0xde21b5c36b0df9 0xf7c4fe452184a6) (w 0x26e22a5c09707ba 0x1494324458f8032 0x13e03b804e8b23 0x1de247848d0d39))) (q (q (w 0x47e088811f0d9d 0xd521eac3d50e21 0x94c37d45bf862a 0x75c2e845f5847a) (w 0x17de19487fe83af 0x8a22fdc83712a1 0x127230cc1370506 0x4f435182290352)) (q (w 0x18be12387b88353 0x220c324c2470f7d 0x63c35c468f8c5e 0x1c720c7c3b90d6e) (w 0x1a3e34782a1048e 0x4f4104813702b9 0xdae1b5879a82bb 0x1f144778a3b0f7d))))))) (q (q (q (q (q (w 0x5f40e484d48d33 0x9ec3a041c983b2 0x203a0ecc7b9101a 0xc9c19044d59476) (w 0x195432c85cf0c2e 0x200230bc36707c2 0xf2a367c7f51476 0x8ea1e5c28304fe)) (q (w 0xa843d8423b8a0e 0xb543ae46e58e3a 0x23c283891913e2 0xb543ae82de8e13) (w 0xdb424f478f811e 0x75e0ef81d6893f 0x1c1c3dd82470f9d 0x1e761f6872483bf))) (q (q (w 0x5ea3d3c3ed0e45 0x17440eb81c10b12 0x1d4a0e0c38f0ae2 0x7040bc45d1868a) (w 0x19fa0e0c38f111e 0x1d4e1de83bf06ce 0x1fbe3a583ed0e25 0x1a722dfc5bf0771)) (q (w 0x1e92118c23104ea 0x28ec3e94275935a 0x1c123fcc7d70f9a 0x1f62317c7cd0c5e) (w 0x1fe614d88870ff2 0x201638882470f89 0x12a428382df1125 0x27cc29987710f7e)))) (q (q (q (w 0x145240ac08f0a4a 0x105c37587ff0736 0x82c4b445159482 0x119c07c82f71033) (w 0x224c1f082ad050a 0x176c2ec85070cb2 0x205440181d90f72 0xf241c285f707b6)) (q (w 0x179c30783f1071e 0x22bc35388370d66 0x21c41df83bd06ce 0x1d0240ec5110d52) (w 0x20ae40a87b91146 0x12fc11d803702d5 0x141c2ac855b09fe 0x9f42438966806f))) (q (q (w 0x208c0b5c4a11106 0xc4c40e8829101a 0x179c1de83bf07b6 0x144435488710d66) (w 0x137c46a853a8477 0x4644658417097e 0x201c392879d0a0e 0x23c38287690f72)) (q (w 0x137e1f68726890f 0xc9618a832b0649 0x2341fa84ff8792 0x20dc41f87a6903b) (w 0xfc424388150132 0x228c3db48318132 0xdc07948658e7e 0x256a01bc0a705ce))))) (q (q (q (q (w 0x290420b86eb0736 0x1d2c40e83b907b6 0xfc408c87ff006e 0xde04c872f102e) (w 0x21e638787c31042 0x1aa4438838f1062 0x1ac431186a7106e 0x11447c823b0a22)) (q (w 0x199e29386669063 0x248420b85330752 0x1cc425083ed0232 0x1c44414880d1046) (w 0x11411d80991062 0x174211dc8f907e2 0x262414286850c6e 0x18641148431093a))) (q (q (w 0x4f41de86a3115e 0x1a160888712893b 0x1c861e480330e41 0xfe41fa835512fe) (w 0xe3c18b831b10ca 0x63a418c13d07e2 0x20c40c7c2d910e2 0x1aa416c813d132e)) (q (w 0x1a9c41b86b30b9a 0x20dc418c8790a22 0x127435886230d4e 0x179c354887105b2) (w 0xe3c47c85110d66 0x1f840c74879808a 0x8ec43c88290842 0xbe20c7c5110d52)))) (q (q (q (w 0xf8414284671032 0x176c2ec84910cb2 0x203c0b588168477 0xc4c1b3823b1006) (w 0xef41df861907b6 0x88424983a69033 0xc9401f87210682 0x174c467897f0c6a)) (q (w 0x23404d83550bb6 0xbec0f381068927 0x4dc110849105f2 0xea4007815685f7) (w 0x27cc20b82a90a4e 0x1c8c250888312ce 0x18d604787f50f4e 0x18d4342c1190d09))) (q (q (w 0xd7c18a86358e06 0x79c2e348798626 0x27cc15686e309ee 0x87405381111482) (w 0x1d0c26f854d043e 0x1c1c03b88030f76 0x876423848f0916 0x86c1c788790925)) (w 0x149c00b454d8132 0x105c37083a913e6 0xbc11f1482 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(4,1805979735667294212),(7,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,5132046383926308645373950686380048),(15,51177306242105847302383458256748167174),(18,7674638256168252850309),(22,13691822245),(27,2096708348073189775155214669999330416960419131698832547861),(32,756671264831381529),(34,92367097757721),(39,3033260698473373668458812721434415871169708036),(40,21103948867122305460950014477883211801),(45,3300664114626700120080608254662740416550551556),(49,7674638256168252801039),(50,402911604426765493359100950997161499312134),(52,11363649248705133256724),(53,96114251738804341434695710),(56,9408920456415097110672),(59,27716837426),(62,210564664803378),(64,120960776265888),(66,1932071729677631507),(71,235),(89,10330505461644010881041),(97,8701851945351879022627333664309267),(101,37887460549781589250162963966414004372),(103,30528845261952103863279645),(105,792320313167227023218662678549),(107,27807802878564067291856908),(110,1139532214645030940),(114,846853755896521469328711950356),(115,38690312209609749105418257),(116,86441664383096057816621070),(118,318541185977412686956187226029941211709588),(119,2596462900193605457090606491222064),(125,4783975407861244568791948342761576232388861972),(133,10957937992465178337321),(134,4219216619733235869011128433573952),(139,196269604307017),(143,88520953937936),(145,2941001),(146,67128610250040862891164607874255290397),(147,139104999669917),(148,75564874335441879613825181),(149,20737392660),(159,13134550210374361489413),(161,11363649242107861958661),(162,10773348923201055662084),(163,684616416082755608),(171,810742502202318980),(172,139102919237789),(173,810717205783543838),(174,3456788386828252150479121295447848218536230916),(179,767554863326405029256667119620),(181,762647537650246963435265237012),(183,846783026726185151528656060420),(187,186923755470925),(193,6936791021115222950025),(195,8117436687227991081014),(196,945879886487989170331510620215),(197,1148557007965823133),(199,3407756810877519129477555268526121),(201,32038895677780574146494492),(203,487301963811341286000979146616945768546308),(204,864795044384989340),(205,153933305765896),(206,1612355193830449159),(210,500916914047738640329096488782097111679042),(212,60487095108637490171915278097915912212),(214,34896808371493531416476747373600770535860763410436),(217,76473192157747075364536482),(219,6004316231099598000573751083728900),(221,3969686470582679748221268326546125840978395172),(222,9408979023553701380196),(224,3300654586387531125165508297120554193680121860),(225,14093889002893576904751),(226,14757962764753532731422),(228,7464659628803211030386869069488136),(229,8634058124478226268212),(230,1720445434923434075),(232,16108085391),(234,4686017987456105111593),(235,14610298719827592028177),(236,9335079391288017469470),(238,124826276776086186005774375),(239,58828167495704),(240,1603468391300767821),(250,8633945523490613641361),(251,8633945523490613698722),(253,262470491963666838497532100612),(265,42041865968838363126800992145794859156),(266,1139479979789565982),(267,1139543211641372845),(268,619044376919470616649068347538),(270,1459377024411403197666056809937506555535080200797145087906162950733845),(280,124833028297921364977139750),(284,12654934847413067112486),(285,239480563594234327762180292819049812516804749953433641),(310,8117432183074916401180),(311,1396151622304079903),(312,1139514621720789020),(313,911162558709718157058307104816),(314,990861194435231796),(316,544759509646406076895413289100),(317,140204712583327),(323,67103500366740254987518004),(325,9150584980634164502680),(326,9408843893572164059160),(327,99135754491495030840434713),(329,4464580475935166504980),(330,9335106447525834768546),(332,2398346975800010727444),(333,8117378109641878962228),(337,3481969),(338,1148557009375109293),(344,105558284214336),(357,520004296064489325491672697546132056031262),(359,8633945526239057166495),(360,9408893426020367302818),(361,869299739899117598),(364,3416421),(365,1148555360443310239),(367,9408893424920318804130),(373,140203706269759),(376,1139543212446818480),(378,1139529466739392672),(381,302337923922850779146877656300540161192421364473200661),(388,487335859064366767922375226486319650750468),(389,8634058124478226407589),(390,896305396087570564),(391,14631461010),(392,124804368744580),(400,11953940561512800755716),(401,13691822212),(402,32039854962522750940889106),(408,22951305223),(409,869293694397104180),(414,1491011),(419,22817562677),(421,111225640025577310529265705),(422,229265019519026),(424,9408965514404019552462),(426,15053020595190753755202),(428,15089756444154457636868),(430,756685010740740136),(437,864726316451528728),(442,139101979844796),(443,762617007808613081687085219860),(444,869278299422359576),(445,6778593318),(447,40136536727577),(449,1860056472676327497),(451,1139510222534189204),(452,1612349146516611113),(454,1544795152307732550),(455,548888),(458,51680737902630),(464,38690090848700107722334225),(473,2150158270166358740993775751208999),(474,9335178533160573698252),(480,99510097608728),(482,51681945903145),(485,3300654586387409448044185314602606844367224836),(490,1144013819610578968),(499,9335174030108285902912),(513,93701159728911094554992664),(520,15975452360722967052326),(532,7464243680949863555151115881676837),(536,13134550210374026240036),(545,1080963426639806518),(548,1612349146718289993),(553,423374101181308948),(563,1387144422915194909),(566,7424248318089935564403094237593638),(567,15053034108739421585474),(569,3383369),(570,1612358493171130438),(572,2398324456702026702877),(579,5172640915508016937386375504953368),(584,14905541226988472623148),(585,9442694491878073984780966237154278874504251773076876372121368400104857621),(586,11400664334043095466032),(587,139104060186781),(590,3969995480535013120620595189364583349354831892),(591,1639370194458222636),(597,77078356138422375543504924),(605,196819359965222),(610,131957436039342),(611,139654017433774),(613,886464204214995786619224137798),(614,886454532365473789395949920292),(618,9408979014206442307691),(623,139103052849180),(625,1697926882869567529),(634,235303676428338),(639,103367068692158524131131410),(640,24092639252),(646,38690090808144070837764128),(649,454914144798801961),(650,6653254344623519707743268329013289),(651,572019279982420009),(656,869294242340962328),(657,1819523526945357882),(661,631423777607526361175199858847),(662,792320315233275877970602598421),(677,262471398731795987425350795270),(678,42526115394995532517058220011190719015819660461841948070276541676163576416174010206978069),(680,8195039304755601077921806696325164),(681,945894393560854487196217425982),(682,1661888742619365449),(685,140203706269886),(686,9335169516063364980888),(687,316932297315451567319388684296),(693,1751936540138848260),(694,2150158270770895451292580360273924),(695,1769950938648330244),(696,1787965337157812228),(697,18858344468),(698,1878028534149185555),(699,1823994134176776196),(700,1842008532686258180),(701,229254953140297),(702,3481897),(703,576530577600528439),(704,3383607),(705,170428463505461),(706,97021019899522999416127536),(707,1085498367919587409),(708,178283313818643190094904737796),(710,3252489),(711,10920940888539839766533),(712,9408978988365301334044),(713,3350799),(714,3547409),(715,1751958533056086060),(716,9334917261699016212510),(717,163423802254450952530827460612),(718,3219733),(721,119687567144360528807575596),(723,3514649),(724,3547417),(725,3350811),(726,84120693014568),(727,1612349146718314534),(728,3547423),(729,3318049),(730,3350817),(732,3219749),(733,138549806940184),(734,1022661787532309668820322500647),(735,1010261834662661672072936759362),(736,3350821),(737,4722938507100114632774),(740,257506036793989633953746812936),(741,66527702065188),(742,3547433),(743,14352044320389790793794),(744,191321265004572),(745,14499618272979467206722),(746,1819512527466643500),(747,1842030525603495980),(748,14794766178158820032578),(749,14942340130748496445506),(750,229256362475570),(752,2531609),(755,3547445),(756,11474343210751126437896),(758,3137847),(761,3547447),(762,106115019227160),(763,2064455),(764,3187007),(765,27716730953),(767,311992928795602618697247981598),(768,3350847),(769,22951829511),(772,111527244142544980015390745),(775,3547457),(776,13909322465368734924820),(778,3252549),(779,2150183034105780180760295616249860),(780,11363487112520941248532),(783,32039965719552235623956508),(784,2695238),(785,3514697),(786,237502699683890),(787,1801509128435875898),(788,14610298737421724516418),(789,1837537925454839866),(790,3285359),(791,1026875694917271576),(792,3318097),(794,2821372336706050592000510728766847504001237016),(795,3318109),(796,3318111),(799,2941269),(800,140204713017532),(802,3514709),(804,1080970023709573174),(806,3837251568591855321096),(808,468412848314703910),(813,80273342496840),(815,864771401797632064),(818,138548264091780),(819,9372085538152712339582),(821,1080983771162443888),(823,107901352276055761768742960),(824,3481957),(827,33249297417062336535273510),(829,3481959),(830,140204712624221),(831,247610980104290664207699984388),(833,3285357),(834,88520953937948),(836,1535760461839237140),(837,819735405523927094),(838,981897982155882520),(839,626464157919613548477802790940),(842,140204712763580),(843,12101573074642065236038),(844,76472675477742136433614902),(846,227057339220018),(847,810728206269186100),(848,6778593316),(849,881506399244266231986032812052),(850,38690090808144070703448096),(853,69826572263462),(854,576530579479601183),(858,32946918338680239438708780),(859,107598382910851808959569961),(860,126034354072493372836585513),(861,51177427936563469212387987541813526534),(862,1117012568181407864),(863,1396151622304153631),(864,314468810017930061361778638892),(865,6896333734051585950770118976045076),(867,83572547723273),(871,9335137989761964998728),(872,631425893486019173392735183010),(873,5132046386041928847735396098187420),(878,484579372508127609298420768501293839138852),(882,9334903781686459678748),(889,38688024583643434395533329),(895,187473511129126),(896,316949223900316223354356105245),(900,9408979019151762096192),(906,27985059917),(912,12618906069084391374855),(916,111225898279992692591681584),(930,4650206290807966624812617752350180830123384880),(935,76473745654667421699965096),(937,841829452516177347846678298628),(939,1139543212245295261),(941,11275280489),(943,66527433359380),(945,126043061030288249131016229),(947,1540371277072482494),(949,238047958835241),(951,9335178530949804883988),(953,3837377681476385538089),(955,40133852299272),(956,981897982156210240),(957,40134926082068),(963,544992734080311325),(967,1148522920622260288),(974,1139536064882180124),(975,12080177204),(979,139103052562460),(985,864726315578892308),(986,631425893670432554441829171358),(990,1842160268512215044),(996,14942340133497141215263),(1000,67797524066769466065261982709740748804),(1006,1080962875139153972),(1008,139653278580805),(1009,13134550210372683866153),(1011,316949223900316227203116556317),(1013,1116972980930379896),(1015,121506638315548),(1017,414368551261118484),(1020,626473225859263240986989953076),(1026,1144020416680345624),(1032,13135613061535890161741),(1034,77078356084380282144030774),(1036,254447438493799204308607324242058770951102715109122068),(1038,6936846556451881536875104777265173),(1045,631425892784979787718278430750),(1046,1080963974248079414),(1047,27716730950),(1048,17176234787415569701276872904029626814529848596777144334614549),(1049,1387141674538803225),(1050,1387141674270367769),(1051,3383639),(1052,12654934852911363571720),(1053,279253417023766553),(1054,14093884496544566616126),(1055,2801737),(1056,51679194193940),(1057,423378499294928913),(1058,140204713017564),(1059,3383679),(1060,576530575452987423),(1061,65974992961560),(1062,1062970470419120180),(1063,1067452075250319412),(1064,84116934918184),(1065,1612349146718314566),(1066,119307280253000),(1067,119305065267224),(1068,140204712886460),(1069,2810197),(1070,1116981226327506974),(1071,2801671),(1072,1148557007965921461),(1073,99516070953000),(1074,9408979010348219023390),(1075,1148557007965823149),(1076,8855252377839759532060),(1077,1531349229711556628),(1078,1544791853369966630),(1079,8855018186257331568670),(1080,3416405),(1081,8597047495454515265576),(1082,84116934934568),(1083,35187996295192),(1084,344405802820503386818994020368167565754392),(1085,27984953364),(1086,1387138925356941332),(1087,139104999612573),(1088,3023207),(1089,1139543212245614780),(1090,262470492037476332793191841836),(1093,139104998891581),(1094,4722911448664683872276),(1095,262463237744544753136515039236),(1096,1139548159443640477),(1097,1148557009710989502),(1098,84116263829544),(1099,3416373),(1100,92919001186358),(1101,1139543210634739869),(1102,1117014768143827096),(1103,1535756613347213332),(1104,306273915075067924),(1105,1148557008100057247),(1106,3837377684774584614932),(1107,139100838273117),(1108,1612349146718314569),(1109,68623971428222434434274857564221095940),(1110,576527279736979476),(1111,186923352809492),(1112,70376864907284),(1113,3383655),(1114,9150665995397530320961),(1115,1148536666195222681),(1116,8892393620597372199081),(1117,9335137996364538290345),(1118,3383390),(1119,279253417023799316),(1120,136892821962776),(1121,138542089404440),(1122,11400556238304780255240),(1123,3137879),(1125,1148557009711120606),(1126,13577380161132121882672),(1127,2150183033198643116711202311913476),(1128,311992929939422357805041467422),(1129,1396149973036736553),(1130,9335106447525364908189),(1131,76771438552926975259410462),(1132,12544848947193273139292),(1133,3514711),(1134,2810167),(1136,89464680070542517336350758),(1137,130881457452301340566282278),(1138,869299193499615293),(1139,170427993604115),(1140,186923755470921),(1141,98966515687445),(1142,125356405727284),(1143,125356539945014),(1144,1387138925356941337),(1146,2924873),(1147,85766739009557),(1148,8121024606),(1150,3481929),(1152,229254348963860),(1153,10367646665915360477216),(1154,12544830931145294381076),(1155,187468410421256),(1156,37385543032852),(1157,38485054660628),(1158,38486598369318),(1159,38486598393894),(1160,50579682566164),(1162,38688024574640083901292564),(1163,1396151622304055327),(1164,1148557009711120574),(1165,170437120548902),(1167,15200626079025269907526),(1168,1085489569745600669),(1169,70377267453983),(1170,2547785),(1173,120960775880799),(1174,170428463505427),(1175,4685788276936067563551),(1176,89464679944432381115809817),(1177,819740897712480277),(1178,14093889002893577429086),(1179,186923755315220),(1180,6308986900),(1181,1053962173599064197),(1182,1148555360443285663),(1183,1531349230516961300),(1184,9335178533160036696237),(1185,9335106449725394895010),(1186,468414498119122952),(1187,12654934849062871531528),(1188,124524082295756912652320816),(1189,6174613524),(1190,12581165904211053658180),(1191,1085489570484183200),(1192,22952001609),(1193,1337629569448460326),(1194,1139548160853319868),(1196,1067474072463057056),(1197,99135754491495030840434705),(1198,468414497582145574),(1199,4722911454162846089248),(1200,1261043631872221192),(1202,1135039056150732865),(1203,9335115476717939490980),(1205,22818234436),(1206,1117018059497611305),(1207,153933775577107),(1209,1878068121399910453),(1211,2576128490155799620174094440783916),(1212,207261633232903),(1213,22818824212),(1214,1148524020469465247),(1215,1842008535035191302),(1216,262463237744553761983627837444),(1222,238045945298952),(1223,1396185707433091110),(1225,1612358493171130441),(1227,1603340298196131876),(1229,901327947130241644524191711273),(1230,579421832443704358700487573558),(1232,1612345847780728911),(1234,544992731664162836),(1235,1396220891536703526),(1236,1148557009912447198),(1237,9335043396581295685780),(1239,13134568226422339960883),(1241,881489781753121847771413585988),(1243,10330505466592283009044),(1245,11437229051169969840137),(1246,1603340298196131908),(1247,14093889002892771704891),(1248,1148557009711145167),(1250,9187550527476676411446),(1252,69288565126371709874699922422316285972),(1255,468429891482976276),(1256,14831656980),(1258,10367538587771379154952),(1259,9335183041156771053688),(1260,1612344197237891113),(1261,626472622171531067616874700920),(1262,51679194226713),(1264,1139543210634682525),(1268,1387141674270367764),(1269,9408965512754818834591),(1270,140204444549336),(1271,1396151622304153647),(1272,77078356124919273377595554),(1273,1139548160853319900),(1274,9224480046622554079378),(1275,128453091209504457738747984),(1278,262470492037476332790507159556),(1279,544992735690924057),(1280,42041906548524034904347471845721915551),(1281,2801887),(1282,9335119980314076512296),(1284,1612349146718085171),(1285,1148557009912316094),(1287,9408830375624912994344),(1288,3383366),(1289,3984965149814424109076),(1290,1603343596999450660),(1291,468429892758347817),(1293,8590925891),(1294,70376864899125),(1295,96718788228420168440864793),(1296,1261037034802487321),(1298,122060555944017),(1299,911162558709727164256689332265),(1300,122060556402721),(1301,38485054693401),(1302,999920078052122777),(1305,306277763567206420),(1306,1148550411030347951),(1307,77077212210581484134981782),(1309,1148557009375502556),(1310,23019331688),(1312,1085489570752233617),(1313,8892384605701603426437),(1316,8121024582),(1317,22885113960),(1318,1148557008569901229),(1320,188570405363762),(1321,292764215905869849),(1323,206716307021865),(1324,13134550210372281212969),(1325,1148557009911931039),(1326,4501446939737518915604),(1328,999917875203612765),(1329,999917875270230097),(1330,999920078052106393),(1332,999920078052122781),(1333,1396185707835744309),(1334,170427993702441),(1336,1387212592770359321),(1337,170428463505449),(1341,70376865202246),(1342,11806776465076047544368),(1343,120957017251921),(1344,71335183677961894102401192),(1347,153935184920601),(1350,815249400095998013),(1351,76473782453559625508921365),(1352,887308094182588581),(1353,71335183677961894706446504),(1358,76473782516625421978943650),(1360,2547806),(1361,51681207705653),(1367,66527433555988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d420b8a430645 0x27cc13e85270d4a 0x256c31a87f51106 0xfc4022801703ce) (w 0x1ac4311821b11f2 0x1aa443883b907b6 0x1bc200bc08f0a22 0xd8c00b86ef0516)) (q (w 0xee41ed861f06be 0xfc4284821d0a9a 0x188c35388370b9a 0x206404c83fb0d62) (w 0x23e41f983f70ac6 0x179c3548871031e 0xe3c28886b30c1e 0xc543fd4017808a))) (q (q (w 0x81210ec80f0926 0x1ec07981b105c6 0x1b9c1d5806f00fe 0x1fec1a1895b0072) (w 0x187c1af83630cd6 0x3b4064821d0772 0x1d1c05383ed0232 0x1c2c3b887bf0e56)) (q (w 0x17341f88017101e 0x1ac431186a7106e 0x26404383fb05da 0xfcc1fb85631032) (w 0x1aa4438818f11f2 0x1444359860f0bce 0x5e0478045071e 0x124c0d8c3150ffd)))) (q (q (q (w 0xca419d4205902e 0x187c1b187ff043b 0x5c40b82050772 0x1141c788190132) (w 0x1acc2f385cd0c1e 0x1a9c41b86a910e2 0xfcc28886b10c46 0x63c2b188f907ee)) (q (w 0xd542188176802f 0x26c046857902ef 0x4f424e89970e42 0x63c1f983f7002e) (w 0x173447c8045071e 0xb6443886b30bce 0x144435388370d52 0x63e0b5862e802f))) (q (q (w 0x1c3c09085f70a29 0x816189818f0fae 0x208440388151045 0xef41df83db040a) (w 0x141c372420587e2 0x201425088930c82 0x124e2cc81d905a6 0x124c40e87a70d9d)) (q (w 0x2640ef83f1071e 0x1c3c01b87c28927 0xe3c2498829006f 0x1c2c32487d28927) (w 0x121e40a8486893b 0xda28ac8050fb1 0x124c1dc83db090e 0x14541f8838f093a))))) (q (q (q (q (w 0xde41b82050132 0x1f0a0c7c18f0939 0x8163eb870f048e 0xefc1ed8313031e) (w 0xa84441418f877a 0x124e39d87410e26 0xea4293868f0ef1 0x18bc20b89f3075a)) (q (w 0x1574377449d8222 0x124c24e86fd0a9b 0x137c27f88ce8927 0x26c04c838f0926) (w 0xf6c1dc8879011a 0x124e04c821b0926 0x1f4c39583ed0d1d 0x81404c84930e16))) (q (q (w 0xfec1f983f7031e 0xde41b83f1006e 0x8340d485710d01 0xefc1138431063e) (w 0x14520c7c13d077a 0x4f4390818f1062 0x188c00b8037106e 0x23e435385cd0d62)) (q (w 0x1aa443882d90a12 0xe3c28886b30bce 0xfdc0bb4493808a 0x63c4bf849307e6) (w 0xdc09e89970e42 0x1141c78509002e 0x1acc2f385cd11f2 0x20dc35482d910e2)))) (q (q (q (w 0x144435886230d4e 0xff407182f8802f 0x187c11d82850e02 0x18641b385d30cc2) (w 0xd2c1de83bf115e 0xde2b381e90e52 0x5de1b0836909b5 0x26c394881d119e)) (q (w 0xdb4139418f87ea 0x63c1dc823b8c3e 0x63e04c872907ea 0x141c2ac827d14f9) (w 0x1d3439c852510b2 0x24ec02486ec84e7 0x6d40ab852502fe 0x259c29d8533026a))) (q (q (w 0xe6c10a84db0932 0x124e0478111082e 0x124c388827b0df5 0x1c72139c1e904e6) (w 0xfb43f7873104f6 0x86c1f883d104e6 0x9ce18981d90132 0xff433081770ba5)) (q (w 0x7a4394838f04e6 0x1ca41e9823a82ef 0x13240e8855a8477 0xb9c053811901e6) (w 0x1c3c3e1872f0e96 0x8ec1dc81771052 0x20dc1f8838f031e 0xbe20bbc09903d2)))))) (q (q (q (q (q (w 0x15241b486b50506 0x7a43948a2709b6 0x25fc17d872084e7 0xd841aa85db0b6a) (w 0x5dc1dc83f304e6 0xdc04c818f0476 0x7a42b3834b0e52 0x183c47c8045071e)) (q (w 0x21c435985e70b9a 0xa8c35388370d52 0xde00b85110d5e 0x5de28382d51125) (w 0x4ec0c7c83f119d 0x1452139c8370452 0x9cc13e820510b2 0xd9c1ed838f07f2))) (q (q (w 0x82c447844a84e7 0x4ec09b84f3041a 0x9f42568229044a 0xb4c40288590ab6) (w 0x8141f8838f0b32 0x22bc1ed88b304e6 0x9ce0ef83bd077e 0x1c74173c3ed10b1)) (q (w 0x224c28382fb8dca 0xb4e2cc82d3100a 0xb543c780dd1281 0xbec29285071126) (w 0x233c1af880105ab 0xb4c1fc83f5103a 0x26c04c83f1071e 0xd7c16a851485f7)))) (q (q (q (w 0xfe41fa83b90c3e 0x26410282d305f6 0xfc41c781df04e6 0x23e402284c9106e) (w 0x21c435985e70d4e 0xdc00b85110d52 0x122c2fc82ca83bf 0x19542478191031a)) (q (w 0x6920c6c3e10c3e 0x64620b839b095e 0xe3c37e873b0222 0xfdc1f983fb07e2) (w 0xfcc1f88190834b 0x22720c8c12107ee 0xe3c0c886f1022a 0x28920c8c3fb07e2))) (q (q (w 0x122c38384d10242 0x6440d242738912 0x4dc14482288323 0xf6c1b38190834b) (w 0x11428483bd077e 0x1abc15186a910e2 0x158447c80370a22 0x233a0c8c01703be)) (q (w 0x26c1fb83f31156 0x1f3c15882cb811a 0x94029830c8563 0xeac037810d0732) (w 0x1de426886db095a 0xdb41b181d303d6 0xee40c6823b06be 0x3b406480c50562))))) (q (q (q (q (w 0x1c7c06e8111014e 0x1bf43ae87cf0e76 0x211c1f8838f0f62 0x21c1fb83f307f6) (w 0x9ca012c08f0132 0x91c3db405389be 0x2672037c2cb062a 0xeac06480c500b2)) (q (w 0x1b6420b80db01be 0x91c39c86e50e3a 0x63411d835f03d6 0x48403783b907b6) (w 0x26401280530a9a 0xe3c2848191010e 0x1aa443883f1008a 0x1abc15186a7108e))) (q (q (w 0xfcc1fd80370a22 0x77c2b088f907ee 0xdc102808f002e 0x8342bc4025808a) (w 0x1a8c113831f08de 0xde09e83bd077e 0xdc029c3850791 0x82c0e04037871e)) (q (w 0x172c1eb869d0936 0xf241c28355083e 0x26c4cb83170636 0xb6401b897f011a) (w 0xe3c2f386a910e2 0x1a9c41b813d0e42 0x1be28886b30b9a 0x10c4086c3d307c1)))) (q (q (q (w 0x197403783b90243 0x1c8401b809912fe 0xe3c00b8025027a 0x179c2e688f9008a) (w 0x1aa416c88710d66 0x5e28886a7106e 0x1aca012c6170791 0x113a01bc5110ed6)) (q (w 0x1be0b188d30a92 0xd5200bc037002d 0xde1c7897f00a6 0x636195803f067d) (w 0xc820c8c163089d 0x30404241c1907e 0x79c08181248183 0x180c46741038ac6))) (q (q (w 0x14b2000c00100a6 0x217c2a54125855a 0x8ea0efc61f0116 0x27040e541e787be) (w 0xa6c3d483e307d2 0x27f20e5c08f0f5e 0x7ae1fa83f90002 0x19fa139c83f1001)) (q (w 0x5dc3cd429b907e 0x1b5a158c7af0f32 0x20fc3d042cb92b6 0x144435382d3906e) (w 0x841c7818e85ab 0xbee27e8434831f 0x20dc41f82410e05 0x1eda186c5110d4e))))))) (q (q (q (q (q (q (w 0x1a9c41b830d107e 0x22c2a5430d8a22 0xc3618682d48733 0xc32225c83f0ffd) (w 0x257a186c017008a 0x844060449381aa 0x17cc13740c183d6 0x1920f5c5110d66)) (q (w 0x430f80c10006 0xfe41e481eb04ea 0x20dc35985cd07f6 0xf6c45786b10d4e) (w 0x21c41de83bf06ce 0x642032c5110d52 0x1352060c3850716 0x235c46888030696))) (q (q (w 0x1a9c45984e30182 0x2342108c6af0546 0x12761c782750182 0x15e4011801d02f5) (w 0x137e0b184d591ce 0xe3c000851586aa 0x1f3a296c3f7106e 0x14b42e3c70704a6)) (q (w 0x17cc16a8211093a 0x1a9c45986b30b9a 0xefc1b383db115e 0x14443548871077a) (w 0x2342108c38f00ca 0x1a9c41b849d80a6 0xfdc28a452d902e 0x84440b80010a5a)))) (q (q (q (w 0xefc457836700ca 0x17342f9838f077a 0x20dc35488710d66 0xc92000c5110d4e) (w 0x19638d87a10116 0x8463d285370542 0x1e9410883ed00c9 0xf7c150871a80cb)) (q (w 0xee41ed81df0a6e 0x1ebc3cd852500ca 0x1f62032c38f0f4a 0x233a108c71104a6) (w 0xf241fa83f90652 0x1f2a28ac021106e 0xe3c28a83150a42 0x1a9c41b83c900ca))) (q (q (w 0x7ac28886a910e2 0x41fd83f907ea 0x21841ef826c8a2b 0x14541dc83db03be) (w 0x7ac03282110b8e 0x43548871071e 0xf241fa83f907f6 0x19628886a7106e)) (q (w 0x1c3c13782530fad 0x1acc2f980650f5a 0xcc0db40658a22 0xf220efc1610067) (w 0x16e42b781610066 0x17040ef84de8067 0x77e1a483530fa2 0x17342f9838f107e))))) (q (q (q (q (w 0x20dc35488710d66 0x7ae01085110d4e 0x12b427989a70ab5 0x9b60b18191089a) (w 0x23e402281eb0791 0x14443538837002e 0x9be0b188e683d7 0x7ac1fe86610066)) (q (w 0x5c47c8045071e 0x20dc35985cd0be6 0x30401085110d4e 0x428886a71166) (w 0x23e400b830d00ca 0x79c4684033808a 0xf4c1a581e90ace 0x13cc15a846c8183))) (q (q (w 0x3040b18235046e 0xe141fe86630c5a 0x1a9c45986b30be6 0xf4c28886af0546) (w 0x1aa443883b90792 0x1a9c41b838f00ca 0x5c18680330a22 0xc340ea804511f2)) (q (w 0x30610887ae8067 0x239c00481df0389 0xe3c0b1832f107e 0xfc41368021106e) (w 0x9b2004c0c11166 0xfc40608009070a 0x23c16840099166 0x67e047819e838b)))) (q (q (q (w 0x23520eac08f059d 0x23c16f41df811e 0x7ae047894283cf 0x14aa108c08f0529) (w 0x23c0074295811e 0x6ce04781b2801f 0x420fac08f03e9 0x23c00a4011811e)) (q (w 0xb3e04786d0802b 0x2a72168c08f1401 0x23c4f842df811e 0x7de04781f68697) (w 0xc2a076c08f01d9 0x724166408f811e 0x19a410780190c02 0x8d42cd836d06c6))) (q (q (w 0x152c46883fd046e 0x9b4473885f070a 0xf4c13a87f902c6 0x2429283b907b6) (w 0x17cc1f8838f0182 0x1aa443886b30b9a 0xa8c35388b3106e 0xcc03285110d5e)) (q (w 0x23e400b830d0002 0x75a004c16d0082 0x15c42c48175131e 0x81c5364065871e) (w 0x4d43e5829d045a 0xd5418a806502f2 0xfcc04380330b8e 0x6dc26a800907ee)))))) (q (q (q (q (q (w 0x20dc42f856b0b6e 0x17cc473838f0d4e 0x5c000802102c6 0x1acc2e6804111f2) (w 0x3060b6830d0a22 0x1e941aa83150f41 0x17341c784d50182 0xfdc1f98041002e)) (q (w 0x1acc2f988f90012 0x1a9c41b816310be 0x3060b6830d0a22 0x166c1cc85c70f49) (w 0x217c06083b90b1e 0x241fb816311ce 0x5c47c80010066 0x17342f98041071e))) (q (q (w 0x20dc35488710d66 0x5b418685110d4e 0x2610782308003 0x112a019ca410dad) (w 0x1444060c6a7106e 0x3c34f40018002 0x6de0f484da82eb 0x18a40e4c19d0ae1)) (q (w 0x221416088d083af 0x17d4158423192ee 0x5fa102c36b040a 0x1b740d583a3009e) (w 0x19c09c85cb0376 0x147c2d7815f0766 0x107c08485dd0a8a 0x16342c985b50c66)))) (q (q (q (w 0xfcc31483550b9e 0xf241c2820507f6 0x22cc1de808b0106 0x165443882d9106e) (w 0x1acc35486a70b9a 0xe3c00b80070a22 0x5b447c83f10082 0x418d8317063e)) (q (w 0x56c2fa8598800f 0xfd40eb404f9186 0x13e1c7804f07f2 0x13c1f983f703ad) (w 0x23e418f831b000e 0x5b4020838f002e 0x144435388b30002 0x144435488710772))) (q (q (w 0x240358236800f 0x22cc20f838902c6 0x295c35985f30d4e 0xfe41fa86288013) (w 0xc6c1c785fd0012 0xc7c13788b30392 0x1aa443883b9071e 0x295c35985f30d4e)) (q (w 0x10447c80070002 0xb1c360400982da 0x1c8410782370272 0x18a42b8897902c2) (w 0x9bc00483f307ee 0x20dc1dc831f0636 0x1a9c2f985cd10e2 0x1c52b86b30d52))))) (q (q (q (q (w 0x5b4020838f11f2 0xccc37c40078002 0x5c020836b0bea 0x4fc184400982da) (w 0x107c4ec819d1022 0x17cc0b68041071e 0x1aa416c88710d66 0x452b86a71166)) (q (w 0x1c1e98009009f 0x23a43ff400791f2 0x428886a910e2 0x3c00a868a8013) (w 0x7a42b3812480cf 0xb3c283870b1126 0x1bd40a387110df6 0x42604581c880d7))) (q (q (w 0xef435388b30b22 0xc6c1fc8629063e 0x144435488710772 0xe3c47c83f50002) (w 0xf54120816d0082 0x10400b821500d6 0x1acc30788f907e2 0x1aa443883bd11d2)) (q (w 0x40b680070a22 0x23a400b87a10012 0x5b428886a910e2 0x43c10940098002) (w 0x1ac08486ee80d7 0x108428486f90de2 0xc7c35388b305da 0xc6c1fb862907f6)))) (q (q (q (w 0x1ffc1c783f30772 0x23a41de80870012 0x1c28886a910e2 0x10447c80170002) (w 0x23a43db400982da 0x428886a910e2 0x23a43d080090482 0x1aa44388001002e)) (q (w 0x1562004c16d0a22 0x1494433850703ce 0x1be4388870f0df6 0x5c46141098dea) (w 0x10aa092c16d0082 0x14cc24c841f11de 0xf6c21087c50a4a 0x4fe1ef88d08273))) (q (q (w 0x409282410271 0x42428886a905b2 0x23e41f8800907b6 0x4260b68041002e) (w 0x4e616c887103c1 0x23b40c6839910d5 0xfe409c861f0f42 0xe3c00b810902b6)) (q (w 0x21c400084210082 0x144435886230d52 0x5b447c800907a6 0xc6c4b5806a8213) (w 0x10841c7861f0dde 0x1d1424982f880d7 0x2904385816183d2 0x176c08186cd0226)))))))) (q (q (q (q (q (q (q (w 0x1424378806b07be 0x41f88041071e 0x21c4359860f05da 0x144435782a30d52) (w 0xfec00483d307b6 0x158c0b688f907ee 0x1ae09280070212 0x21c12083870e39)) (q (w 0x10c418d8135077e 0x67616c88710c3e 0x1041c7816111f1 0x1acc30786a90002) (w 0x5b428886af0546 0x29043df41618ac6 0x47c0b082410db2 0x6741ef85db0206))) (q (q (w 0xfc4020838f00d6 0xf6c28886a90002 0xfdc1fd800907a6 0x1c084816d11f2) (w 0xb2c3d0406b824a 0xdb40db87a91482 0xf6c30f831b0e2a 0x1ea40818032823f)) (q (w 0x47c1ef81610bb6 0x1ac37c87370222 0x4241fd83f70ac6 0x5c00483db07a6) (w 0x23e41f88041071e 0x1ac431186a90002 0x1c28886af0546 0x54332400982da)))) (q (q (q (w 0x12b41758236802f 0x20041f8838902c6 0x22cc35985f311f2 0x447480090d4e) (w 0xce28886a910e2 0x23e401983d3009d 0x144400484e30012 0xc5c3fb4007800e)) (q (w 0x144435482d9137a 0x1bda000c001000e 0x1f5a003c001008a 0x2543d6400984a2) (w 0x1ebc4ff87108067 0x13e00087948083 0xcea035c20912f1 0x25fa081c3850702))) (q (q (w 0x216c41f410980d6 0x4961288006823f 0x5d2019c0330e1d 0xca0b0c0150022) (w 0x13a092caaf024a 0x160a027c12504ba 0xd241fe41258be6 0x13c3eb4175868a)) (q (w 0x6762ae88ea809f 0xfc4284837904a2 0x2642a641ab800e 0xfc428481ab012a) (w 0x134a0d5c04f155e 0x541ae41b78546 0xa8417341bb801e 0x94c3bf80990e32))))) (q (q (q (q (w 0x14443548871077a 0x6ac027825d0002 0x13c12e8796809f 0xa52027c0010356) (w 0xba451a41ab93d6 0x107c21641c98422 0x78623986a683af 0x13c3e582058a22)) (q (w 0x1e6404a86fa809f 0x1bc404a8736841f 0x9b629185dc8427 0x1a137c3310af1) (w 0x258213ac241047e 0xf22158c08904de 0xadc48b892d06b2 0x142a165c8d106aa))) (q (q (w 0x4400b40c18182 0xf3c20c4017801e 0x43c49080170752 0xb2c1e883f50e96) (w 0x2441e4872f070a 0x6c41f885090e1e 0xef41dc802104ae 0x1a9c2f98871106e)) (q (w 0x1f0c28886b30d52 0x406089650f2a 0xbe200bc33d009e 0x7e111801f0346) (w 0x5d441b80530595 0x30633482090d7e 0x17520d8c4450469 0xf22111c27f0506)))) (q (q (q (w 0xb361eb85dd0362 0x1eb408482090182 0x1acc2f9833d0f86 0xee401086a7106e) (w 0x14443548871077a 0xd5200bc04f002e 0x5a060c8d10562 0xac60008795047e)) (q (w 0x21c41de80950b75 0xac428887ad0d52 0x400b822f0f2a 0xac625f8210802f) (w 0x1aa443888e90e05 0x21fc39142cf8a22 0x23a400b852505d7 0x1aa443883bd0122))) (q (q (w 0x23a440082cf0a22 0xb3e28886a910e2 0xc2e23e84a10879 0xcbc22389170359) (w 0xb2c1b0836909a2 0x211c41b86b30be6 0x8435782a30d4e 0x1aa443883b9077a)) (q (w 0x6b602785670a22 0x6b41a4832f0535 0xef401086a7106e 0x144435488710772) (w 0x1a9c41b833d0792 0xc2c38581470116 0x1c140a783b90626 0x86c00b8007059e)))))) (q (q (q (q (q (w 0x14443548871077a 0x1a9c41b80530df6 0xc9417541ad8a22 0x144435488710772) (w 0x1f42175c0170a4a 0x21c41a483290f7a 0xcf41e482eb0792 0x24401086a7106e)) (q (w 0x21c41dc83bd0112 0x9ca175c5110d52 0xbaa186c6a7106e 0x1a9c41b830d00a6) (w 0x9d416781ad0a22 0x6c4157826c835b 0x274041892d0792 0xfe41fa82ca8107))) (q (q (w 0x6c652583b8813b 0xb842ad81d101e5 0xba451b41d1833e 0x744254853484db) (w 0x1494088826d0422 0x4102878883a3 0x6b60d68257040b 0xb2e38580950f51)) (q (w 0x23ac37780990df1 0xb861458212859f 0xbae3d180950e09 0x1be2145c3ed0515) (w 0xc3615b8a1f0b06 0xcce35384730f6d 0xb3446843458a22 0x1a9c41b86bf00a6)))) (q (q (q (w 0xcf4084866902ea 0x1afc3548871077a 0x1acc2f983450412 0xee4476804f0a22) (w 0x6b428886a910e2 0xb360d682d480a7 0x19a435f81750535 0x4240358209011a)) (q (w 0xd140298421059a 0x20dc35985f3067a 0xef41dc80210d4e 0x13c28886a910e2) (w 0xfb40ef853a8043 0x3f425289a5059e 0x56c37c87a903ce 0x14e172822f0eaa))) (q (q (w 0x1bd40f381df042d 0xb3c165809507da 0x14443548871077a 0x141c44982e500a6) (w 0x5d60ef885880a7 0x5d210bc3ed0eaa 0xb9410b80950dea 0x22b416783ed1126)) (q (w 0x14e28380530ace 0x1e841dc863f1151 0x141c0e5842111da 0x23a44154217895a) (w 0xda14dc7ef10ca 0x121c18d8853065e 0xa6c1fa881d0f4e 0x22cc1de83b90132))))) (q (q (q (q (w 0x1aa43538871106e 0x232c25682170a22 0xe3c283822f1146 0x6b40108053015e) (w 0x85e1f8804f002e 0x1e842108315031d 0x56c1fc83f511da 0x8402980af045e)) (q (w 0x22b41f88017035a 0x21c41dc86a7106e 0x85c2b3850b0d52 0x92c39a415b809e) (w 0x92c3c4418f84f6 0xee40ad818f103a 0x1aa43538871106e 0x85c2b3850b115a))) (q (q (w 0x402980af071e 0x6b400b804f07e2 0x92c02040178042 0x6b401080170f2e) (w 0x62c38f40178002 0x72442c402190c2 0x16a441b80c08083 0xa4c35986a70126)) (q (w 0xcf400b83d30a22 0x24c137404f87f2 0x14e05a80b912de 0x24c060c0fb01c9) (w 0x24b411b80350ae2 0x21c441b805301c6 0x1a9c35885f30b52 0x292428886b30d52)))) (q (q (q (w 0x1ef433440538002 0x2a3207dc3d307fa 0x78c40582f7029e 0x81c27981671022) (w 0x1bac19882b70d7e 0x47408d80b90fae 0x16a42f9860f01ea 0x1aa416c88710d66)) (q (w 0x227428886a7106e 0x21c049808901f6 0xd9c4388837077e 0x144430f86a90d4e) (w 0x1c3c3978a49070a 0xf6c1f885090f86 0x1c19e801707a6 0xe1407b88d081f7))) (q (q (w 0x1c3c0488a49134a 0x5c1e980fb07be 0x2243de40fb867a 0x21c441b83bf0126) (w 0x1aa435383670cd2 0xe14288861f07fa 0x5c1e981471492 0x59e4fb86ae82b7)) (q (w 0x23440c7c3851491 0xf4c0ad81ad87be 0x13a0adc33d002e 0x1bec2c887b107be) (w 0x5c1ed80fb10c2 0x21a440884aa809f 0x1afc13e850d09e6 0x2a3c29b80fd056e))))))) (q (q (q (q (q (q (w 0x17cc43882d9077e 0xd9c28886b30d52 0x14941e981470c3e 0xfe400b83db10c2) (w 0x1c1418f83be828f 0x1c2c04e8a3b012e 0x159c2f98871106e 0x143435986a90d4e)) (q (w 0xadc07c827d0a22 0xd5402986fd10b2 0x13c0a383df0c52 0x3ec430815b07f2) (w 0xcf400b83d307b6 0x2bc2c888c2809f 0x59c2854053809e 0x14cc43784430932))) (q (q (w 0x166402083810716 0x1f0c0c388d10a4a 0x1ce43ac805307be 0x5c1e983db07e2) (w 0x1e52029c04f067a 0x1c8a004c0210012 0x641a187ff0316 0x20dc31183bf0106)) (q (w 0x1a9c35885f310e2 0x2428886b30d52 0xd9c33086390b3a 0x446883fd06c6) (w 0xcf400b83d307b6 0x260278053015e 0x66008800f06b9 0x1e0a004c18f0011)))) (q (q (q (w 0x9b41084021941e 0xf4c0d6800880a7 0x2252004c33d002e 0x1e2a041c04f0002) (w 0x1e441df8a3b063e 0xd42b3809d0732 0x245c1e487e707be 0x21c441b827d0e32)) (q (w 0x1a9c42c88910be6 0x144429286b30d52 0xf6c00087950042 0x20c12b83f9002e) (w 0x9d419e804f0012 0x77c0f880788013 0x16406c80df01d6 0x2600482d48043))) (q (q (w 0xd62ac82e505bd 0x166283804f8a4a 0x1e60f981f9033d 0x8c2b880c31259) (w 0x8240848227077e 0x179c2f986b100d6 0x16ac35488710d66 0x89413f89c88107)) (q (w 0xc7c20f8571041a 0x221204ec871077e 0x143410581a30576 0x179c23382290d4a) (w 0xa1404c850b0d66 0x25fc1df40c381f2 0x23441fe83670cd2 0x20c32b40d987a6))))) (q (q (q (q (w 0xf4c06c85d10cba 0x20e354887100d6 0x3ae087811d0e75 0x1aa443883470c21) (w 0x3ee00480950a22 0x51e44982e502e9 0x1bbc37d85070e1e 0xf6c1f880fb0dea)) (q (w 0xd1c24e40fb802e 0x1aa43538871106e 0xf7c00483d30a22 0x1bf20adc01701f6) (w 0x59e37d870f02ee 0x214a0c3c0f71349 0x22cc382809d065e 0x1aa435388150bce))) (q (q (w 0x12b428885670d66 0x18a428388cb0186 0xe3c37d870f02ce 0xf7c0ad83f9030e) (w 0xf6c1f880fb0132 0x276004801707a6 0x30e04e800110e9 0x1c5c283804f0e5d)) (q (w 0xfc408c804f8e3a 0x127c26840fb87b6 0x19641c581e50d06 0xf8430f85670476) (w 0xf6c1b38699062e 0x8743db87c307a6 0xfc420b839b0f6e 0x188c057838f07b6)))) (q (q (q (w 0x144435782a30d62 0x5c04e80c301f6 0x1d440a3879481f7 0x407d824b0a0e) (w 0x5c04e83db07e2 0x5c1ed83f1009e 0x3ee4d088d0809f 0x1e543c0827b0e69)) (q (w 0x3ec1fc816e828f 0x8a4279820d0046 0x179c41b88b308ce 0x1e1c28886b30d4e) (w 0x2641ef80c3050a 0x274057838f009e 0x13e004801707a6 0xd9c1df81090b79))) (q (q (w 0x187c11a83c90582 0xf4c04183f90b06 0x8bc19e8209002e 0x1aa443886b30be6) (w 0x13c28886a7106e 0x10940a240838012 0x15ac31585b70d3a 0x34414480850af2)) (q (w 0x8941df80230502 0x21c4041809910fa 0x1aa435386b10bce 0x1ac104833d0d66) (w 0x24027822f0a22 0x2600b83d30002 0x5e17182dd033d 0x9ca027c5010891)))))) (q (q (q (q (q (w 0x1ec2004ca3d0012 0x1e6a041c27504a2 0x20e0418799048a 0x23e2042c9330df5) (w 0x17ec31e40098012 0x314076409d877a 0x3ee01187528187 0x4261f6826d02e9)) (q (w 0x440dd415b880e 0x19e008806682cf 0x16a443888370181 0x1aa435386b10be6) (w 0x5be00085110d66 0x1fa0c3c19d0df1 0x5240c080610756 0x8cc0ee823480ff))) (q (q (w 0x8b40c1807e8293 0x440398149040e 0xbc2bc835506be 0x944117833d0cbe) (w 0x8cc15680f2805f 0x3c0cf820700ea 0x17c02e80ad045a 0x314017800b029a)) (q (w 0x37c06d80c70192 0x1c7c13880dd01d6 0x21c04880890126 0x5bc3ae87d70e76) (w 0x41e082511492 0xfdc1f983fb07e2 0x8bc19e86a70012 0x2e28886b30be6)))) (q (q (q (w 0x1be43d6818702dd 0x8bc19e800b0f36 0x81428483f10106 0x15e42df400b91f2) (w 0x28c061402f8732 0x25c045802e80bb 0x17e0f0850a805f 0x2e005800110a1)) (q (w 0x1e8c427847d09cd 0x6241e440738f52 0xae43538847106e 0x158c28586b30be6) (w 0xc642b6407f8012 0x158c199850a8107 0x1fc00582750012 0x20dc301407f8016))) (q (q (w 0x147430f408b8d4e 0x29ea04bc32d126a 0x1e7c004800b0ac6 0x10140b0400b80fe) (w 0x188419d407f8802 0x86c17082ce815b 0x2c284875f0187 0x31600483fb07e2)) (q (w 0x158c43a40c787b6 0x2400080c700be 0x92c062405f8362 0x17c3db81b107b6) (w 0x3161d4841680bf 0x6406283a10f21 0xd0c02688750ac6 0x11bc1af83630b16))))) (q (q (q (q (w 0x22c4bf80370ade 0x17407680c90f12 0x26404d83db0e32 0xefc1dc8087011a) (w 0x1ac443888370c46 0x29c08886a90d4e 0x1c3c087350a22 0x17c02287850ea2)) (q (w 0xfec1f8800b0002 0x6600483f707e6 0x119c01bc20d09fd 0x1acc35385e7106e) (w 0xfcc00585630a16 0xbe2022c3050012 0x1a424886c10386 0x92c02287b6809b))) (q (q (w 0xfcc1b383f70c3e 0x1760048019060a 0x6418283f309fd 0x142c3538837011a) (w 0x158c02e88ad0016 0x1edc004800110ea 0x134190405d8496 0x8a4278820b0046)) (q (w 0x183c2f3884708ce 0xa1428586b30d4e 0xedc0058563008a 0xd9c2e786130bb6) (w 0xc1400483f307ee 0x402880e4808b 0xc1400483b70016 0x1aa443886b30b52)))) (q (q (q (w 0x21dc28886a7106e 0x41b3861f008a 0xc1400483f707e6 0xfb4061404d8032) (w 0x21dc2b188ad059e 0x142402689ff0e1e 0xfc4005821b0002 0x13602e800907f6)) (q (w 0x187a028c3670c3d 0xfdc1f98367008a 0x1e22022c3050012 0x1141de808d09fe) (w 0x1a9c438883710ea 0x13400385110d52 0x41f98019060a 0x647c800b0012))) (q (q (w 0x27cc23e84a105f5 0x660d38144800f 0x1acc2f981490791 0x1a9c41b80090412) (w 0x23e4000800b0a22 0x22cc22487f68003 0x123424585110d4e 0xfb402c40018002)) (q (w 0x2ac05487ea8013 0x1cb4048870c8017 0x1e7c0918852808b 0x16650587ac809b) (w 0x17639880910e21 0x17e38980910de1 0xf7c18d805701ad 0xefc18b87fc80af))))))))) (q (q (q (q (q (q (q (q (w 0x22e1e3864b10e2 0x1eaa053c82707f6 0x2a6000824d047e 0x28e05180a50fd5) (w 0xea4052c3e50d79 0x2ae20c84151242 0xf22061c907077d 0x21b41e440c78c96)) (q (w 0x149c20289da81af 0x48e08f83be81d7 0x5263fe8145862e 0x22720a6c4050d79) (w 0x2094153887f01d6 0xc6c30f40eb821e 0x31620280c482c3 0xed42998371082d))) (q (q (w 0x23a20b7c525080e 0x13042744181823e 0x60e108853103e6 0x1cb402281011221) (w 0x6261ed81878e1a 0x21c42d388db01c9 0xba0c5c5eb0be2 0x11f421b402f87e6)) (q (w 0x12a40cf418f8942 0x6b6194890a8347 0x19b2056c3290159 0xd4421583f1105e) (w 0xed429983570932 0x10bc47a86968363 0x8ca0ddc41f0652 0x12b42c341c3935e)))) (q (q (q (w 0x77619488a90676 0x20f20f0c5eb0465 0x194a0f1c83f118e 0x40448441e5931a) (w 0x5a432841f18122 0x1f44df41f9865e 0xc6c1b68a1280fb 0x1e843cf8944840b)) (q (w 0x20c2f9892c840f 0x85e41f81f90ca6 0xee210ec94d0771 0x298c056423b9366) (w 0x1ff41e783170302 0xfb4075426f8002 0x9ce1d5806084e3 0x7c4396810f04dd))) (q (q (w 0x15fc1f887fd062e 0x1f5415c88490e92 0x16b438682511012 0x96405487c102da) (w 0xcc405b426f8002 0x9f43068a1e84eb 0xe1442c85a711a2 0x28ac1ed89dd016a)) (q (w 0x61c08083dd07be 0x149443f872d008a 0xcf41378827104a 0x16b438682510faa) (w 0x405487c102da 0x1884081426f84b2 0xc944854103864e 0x41442142819212))))) (q (q (q (q (w 0x7600e83be8527 0x11c0f689030171 0x21c1c380448537 0x28a215dc14f0002) (w 0x24b414083f107b6 0xf3c210870d0316 0xa9c396428187a6 0x2104413810110b2)) (q (w 0xf6c15d82810afe 0xa0600088250e1a 0x209414082bb1295 0xdfc39642818002) (w 0xae4413852510fe 0x4412870d0502 0x1f0413780010ffa 0xcf412882590faa))) (q (q (w 0x5b400085ad0152 0x180c195894684df 0x2e64ea80b88503 0x40c30f83630159) (w 0x244054833d07a6 0x42d6826f0df2 0x70a15dc3b702da 0x213433685f30932)) (q (w 0xf1c2bf88bd0ca6 0x70c15d87a08387 0x1e8c0548799076e 0x81215dc3db04de) (w 0x17cc30f823309e6 0x70c32383d30206 0x1e8c18b886b03e2 0xcf415d87a107b6)))) (q (q (q (w 0x1e640b685ad0df2 0x1eac12f879b0152 0x1e820e1c00104de 0x9bc3d181c30302) (w 0x1cdc20380588387 0xab415c82b70f5e 0x2a43cc81c300b3 0x43d5825f0f36)) (q (w 0x2c410341c384de 0x8cc27881e28163 0xcea102c7a903e3 0x8142f788fd0f3e) (w 0x2e402386d71482 0x212439b810f0162 0xb3c3d5825f0f36 0x5b400085ad0df2))) (q (q (w 0x232c0e781de8163 0x1ebc28188591416 0x40c30f83630162 0xf6c3aa83f107a6) (w 0xcf43cc87ab0f5a 0x1be404882cf0152 0x5b400085ad04de 0x296c39b40b9876e)) (q (w 0x216413e81df061a 0x194c3d786050be6 0x2e41e3857f117a 0x1eb41ed8755059e) (w 0x16b43d5825f0f36 0x5b405487990002 0x62c0f840b984de 0x41436b8a410f52)))))) (q (q (q (q (q (w 0x1be41ed842101ea 0x24241f880010b5a 0x40e00085ad0df2 0x404515892d0649) (w 0x40c18a861f0316 0x16b437c842107ee 0xb7a081c3d30002 0x149450588cb039e)) (q (w 0xfc408187af0a06 0x1eac3d683db0eaa 0x296c14a41038002 0x140c2548205880e) (w 0x114c3d7884d0e6e 0x1d5405c81030afe 0x1e6c0e187ad07b6 0x1e642d686f904be))) (q (q (w 0x1eac0b680a9067a 0x9bc3d0800104de 0x140c292893c8173 0xae415b87af0e6e) (w 0x1e643d680b9055a 0x1eac12f879b0152 0xc8a05cc00104de 0x10d421b836f02a2)) (q (w 0x40e23f853309fa 0x20c1e4803d1071 0x105c1cd80b1064a 0xb3c04483ed021e) (w 0x1cdc1f983f7067a 0x1be42bf83f11092 0x5b42d680a90f32 0xf6000826f0f5a)))) (q (q (q (w 0x17cc36b81f1050d 0x1fcc32380f5020a 0x2c62bf83f10776 0xfcc1fb833d042d) (w 0x9bc05487990afe 0x4041f6871a82a3 0xf40a887f30162 0x5b42d686f90f5a)) (q (w 0x97c3cd80a90f32 0x2e413780010f56 0x2c6169863c807b 0xa6a0a8c4730b3d) (w 0x5444b041f1820a 0x1b5c39b8047042f 0x1b5a143c11b021e 0x3a40e9803900c6))) (q (q (w 0x16c417e89611086 0x194c302859f01fa 0x102c1e388bd0e6e 0x5d2031c3f1080e) (w 0x224c46583ed039e 0xb3c14380630f5a 0x5b42d686f90eaa 0x27b4281825f0f36)) (q (w 0x43d5847f0f5e 0x1e6401e80b1077a 0x2e40e1826f0152 0x18e1f68a68807b) (w 0x164137803d0f41 0x97c3cd80a90f32 0xf613780010f56 0x236c33d86c90aa5))))) (q (q (q (q (w 0xfdc25b83c30c9e 0x93c3e24059865a 0x2e61d481828153 0x107c0ee84990439) (w 0x23f431e88b3062e 0x602074c8e90c86 0x2024088816f07b6 0x2961f580a48307)) (q (w 0x46c1fd88430dd1 0x3ac040874901ea 0x5641f6889b0d7a 0x1ff4412870d054e) (w 0x4040d640eb879e 0x3ac08dc72d008a 0x1ff43868565103e 0x149443f811a81d7))) (q (q (w 0x1c343fe80eb104e 0x9443ea80eb904a 0x401e816d0b5a 0x6c20d6c2590237) (w 0x70e20f818107b6 0x1b5a0e9c1ad0f59 0x11c1cd84eb0402 0x13410380ad095a)) (q (w 0x1be400087ab0902 0x2b63d188ed0f42 0x1cc10082930dad 0x1ce26484ad0a82) (w 0x17cc33d8a090465 0x77641f86530c9e 0x1e84056842100e6 0xae40b685ad0df2)))) (q (q (q (w 0x43d5824d0f32 0x2b2039c03d035a 0x1ebc28181cb0842 0x16b43d584c900e6) (w 0x5b400081ad03a6 0x2b612f879a80e7 0x40d687ab00e6 0x1eac3cf81c280e7)) (q (w 0x1ebc29287a30002 0x1320e1c7a111da 0x1e8c3d081c30fba 0xab425681dc809b) (w 0x70e2818a0b1196 0x9f40ee84cf05ed 0x1cdc42c80fd056e 0x183c0e184070812))) (q (q (w 0x15943d7883f0ca6 0x27b42d686f90f42 0x1e640b685650f5e 0x43d5847f049a) (w 0x1cc3d4804d015a 0xf40d687ab03a6 0x21c43b1403d8002 0xc5c41f86a10c96)) (q (w 0x87c217404d883e 0x21c416c85dd077e 0x2b6000882480e7 0x20dc2d3864501c9) (w 0x20d4072c5df0bca 0x8c00d80c2835b 0xa04018890c8037 0x39411241c38656))))))) (q (q (q (q (q (q (w 0x876277838c83a7 0x105c06483a90d79 0x464490877501da 0x11c0f6855e81db) (w 0xebc40f86e9020a 0x20420086bd075a 0x2bc1e7841b082a 0xeb420d41ed821e)) (q (w 0x100420286bd014a 0x38c09240a58156 0xef449c89110c8e 0xc5c07240ab812a) (w 0x82404a88351466 0x9be07e80b4843f 0xa1e1e488dd0d7d 0xa4e05682630e1d))) (q (q (w 0x6b214dc40714d1 0xbbc09241ad812a 0x87c1df89090c8e 0x432092c095062e) (w 0x2424420865d06ce 0xad417785d71222 0xa0c13f818b0b06 0x1ffc10f8125050a)) (q (w 0x1fb43eb824d0f86 0x2b401e8293012a 0x17fa056c0ad04be 0x43611a81c7034e) (w 0xd420fdc32f03f5 0x249411942938722 0x12bc0ee42b58412 0xc41a041dd8572)))) (q (q (q (w 0x1d4c01183be8063 0xaee44b8871044e 0x9fc0fc897f0449 0xd542ec8627055e) (w 0x82444b81390bba 0x1afa166c41f007a 0xb340f042d39542 0xbe2166c03d0412)) (q (w 0x23f401842d58b0a 0x180c195864f121a 0xefc0b083bc8063 0x78444b887108ce) (w 0xf24011861682c3 0x119c11383bf077a 0x17c444b887111b6 0x8e10482330bd6))) (q (q (w 0x9d20f0ca51078d 0xef213ac5a10c96 0x154216ec3bf00a2 0x1441f084b30c6e) (w 0x8a41d2842885c3 0x124417782f30c62 0xb841a7851d0a9e 0x1a41df83170636)) (q (w 0x179c43882a30d92 0x193c46d8101020a 0x24e442086530c96 0xb8601e8095078e) (w 0x174406c82b70599 0x47c01e88e907a6 0x17aa06cc0010fd2 0xae41aa82330272))))) (q (q (q (q (w 0x197406c83f707e6 0x1f04104803112fe 0x105c42b839b0496 0x1cb41f68119082a) (w 0x1fa4056803d0132 0xc600083f10e1a 0xb7a06cc0010291 0xc406c411f87b6)) (q (w 0xfcc15c81608063 0x215a06cc20907ee 0xfb408c8415028a 0xf8c1f486bc8293) (w 0x8ce0b6884a82c3 0x2432018c0010062 0x1f020b4c169065e 0x194c2f98a6b0496))) (q (q (w 0xc4166c827078e 0xb8e000870d007a 0x7842b881410b45 0x6fc10481c30d42) (w 0xb8c00481750f82 0x1fa420a8857062e 0x26c04680310eea 0x1cb408c80ad07da)) (q (w 0x4386803d0132 0x4166803c8013 0x70e10482d28283 0x101c3a4824b0f82) (w 0x1c3401e80090282 0x22a004c0010062 0x2601880090002 0x212a018c1490e59)))) (q (q (q (w 0x26000816d0012 0xad2045c3ed02e9 0x8403841418572 0xa1c3a480a305d2) (w 0x5d429984a70652 0x50441385251476 0x105420b8775017a 0x82408c83f107da)) (q (w 0x207a05ec24b0f82 0xfec3a480ed03ba 0x1f041f883ed017a 0x21c04c872d0496) (w 0x2b438680091012 0xa1a076c001007a 0x209c0ad87490652 0x215c10480bd01da))) (q (q (w 0x46412584150f82 0x21c04c872d07da 0x1c343ba80ad007a 0xfc400080091012) (w 0xfcc15c8022817b 0x129c174807081db 0x28ec29981750042 0x14941f6809f082e)) (q (w 0xe1409f402180aa 0x19141e488af077a 0x119c2ef85e5106e 0x28c01080558e5a) (w 0xfc43ba87e901c2 0x1c641388990412 0x8e1fa82b70045 0x8c3a4811100e1)))))) (q (q (q (q (q (w 0x20243f4889901da 0x1c34000889880e3 0x22c02a409f8002 0x209c3a4811104da) (w 0x27c10480ed0046 0x1fa401e80bd00e2 0x2b4004870d0eea 0x275a02ac3f10002)) (q (w 0x1c606289f3075a 0x2f64f984fd031d 0x101c05180210e59 0x209c3a484670222) (w 0x194c15c82b70bce 0x8243ba83c703c2 0x101c084872c8043 0x209c3a484670222))) (q (q (w 0x194c15c82b70bce 0x8243ba83c703c2 0x13b4294807881c3 0x11f4250807113e6) (w 0xc4c51940798eea 0x26409584668213 0x4fe1ed83ed0e5a 0x15404f802101c1)) (q (w 0x24404870d007a 0x6ca004c001015a 0x24119402183de 0x12a432040098002) (w 0x2bc1f8828a80ab 0x3860568009013f 0x29608783cf0149 0x29440f856505c1)))) (q (q (q (w 0x2b413d882701c2 0x400480af0fd2 0x5261fd845281c3 0x114c1fa83f900a1) (w 0x24442d08871077e 0x56e3a480fd016a 0x2543f480cd01c2 0x386000803d0012)) (q (w 0x12442eb81db05ed 0x225c30680691066 0xa1404a85a10b4e 0xd542ed80b50202) (w 0x404142809500ae 0x227202bc3f307ee 0x15c37481130312 0x1cb405787e907e2))) (q (q (w 0x2b413d88271082 0x1cb4080803d012a 0x15e004800101c2 0x20dc1e383f10069) (w 0x167c1ed85250a0e 0x5245108187104e 0x38439680570e92 0x2bc0008775015a)) (q (w 0x1f0401e8009012a 0x2bc14540358002 0x9f40f687fc80af 0x100435e84a70a76) (w 0x207c2b28057080a 0x2bc13d80a5104e 0x1f0401e8009012a 0x2b41f680351012))))) (q (q (q (q (w 0x1fa4066815b0002 0x401e8009012a 0x6c30a81c080af 0x8a4314887b106e) (w 0x3941ef85a10b3e 0x2bc3f48187016a 0x1cb40808285012a 0xea41d6808e8037)) (q (w 0x2f436980070a4e 0x3ec114406993e6 0x23e44b887110f6 0xd41fb83f30035) (w 0x209c0048057007a 0x43e080ad04f6 0x40401e80951082 0x2400080570e5a))) (q (q (w 0x66416f87668037 0x14942838859106e 0x2d441383db0b3e 0x6c3a48149030e) (w 0x86c02b872d0202 0xbb404a80af0eea 0x43e0803d0012 0xe14028401b815a)) (q (w 0x194c2f38834806b 0x21041e381e105de 0x2a1a02bc209012a 0x82408084670bc2) (w 0x294c04f874881c3 0x6c070872d00ae 0xf40048001015a 0x6c12287d48037)))) (q (q (q (w 0xa2441a409f8002 0xfc4057889c81f7 0xab4472415b822a 0x1ba42c1883503fa) (w 0x191c07f85f30bce 0xfb448883bd0e5a 0x25408a815b07b6 0x2bc08e889c81ff)) (q (w 0x17520adc3db07e2 0xb04162889701f6 0xf7c41d85a10f92 0x56c39680f71442) (w 0x1fa407f87490156 0x9ac0d3819281f7 0x20d447881c701aa 0x194c2f985e7046a))) (q (q (w 0x21041e3893903c2 0x27c3e0820901f6 0xf40048095015a 0x26000801b0faa) (w 0x1bea04fc0d901d9 0x9340a080d584c6 0x366004803d012a 0x98c37780630de1)) (q (w 0x2b400080d910ae 0xf404c80950012 0x187a031c3fb07e2 0x186c19d83b9073e) (w 0xf3420c40d98c7a 0x82415c81e081ff 0x240a0c24d01aa 0x18e031803d012a)))))))) (q (q (q (q (q (w 0xca42e1821d0785 0x98c381415b895e 0x18c04f803c82eb 0x220d9c38f0327) (w 0x6cc06a41c184c6 0x5aa06ac009049a 0xef418988ef07b6 0x6ce44b8871077e)) (q (w 0xd1c1df810100a1 0x192c2d48871016a 0x14641f894b0ca6 0xf20e3c24d0679) (w 0xfcc1fb806300a2 0x50401e40d581aa 0x1efa0a0c0d50012 0xf0c325824d0366))) (q (q (w 0x3540a080570652 0x18c00480ad007a 0x3540e0870281ab 0x70612687b68283) (w 0x5040e0809f00ad 0x71c031803d01aa 0x93437d40d58012 0xfcc028814184c6)) (q (w 0x18c004803d07ee 0x18e06a856502b6 0x3563db824d0011 0x18e00480630381) (w 0x18c117833d0325 0xae401e820903c2 0xb6411d406380c6 0x134325851b10e2)))) (q (q (q (w 0x13620f8317107e 0xb64039851b0475 0x19e4265407390e2 0x107c50980730c3a) (w 0xfa40334193862e 0x140c4e081c787c6 0x1ee43e287bf102a 0x1420edc04d049a)) (q (w 0x7b604a83f507f2 0x10dc189841d009d 0xa54254814b087a 0x1ce428184ad14b6) (w 0x9343e28759138a 0x64c0f681d908fe 0x2541f8832903b6 0x2b400480630282))) (q (q (w 0x254229404f807a 0x296c16f893c83b7 0x1d6439c85030a4a 0xef41ed824d0f8a) (w 0xca41e1864b10e2 0x50404a804f03b6 0x18c0568009007a 0x130c1a8404f81aa)) (q (w 0x98c38840d59196 0xb3c37a808a83df 0xfc425688ca83fb 0x192c33c83c31152) (w 0x140c20f831700e6 0x296c109421d8652 0xca4143826303fa 0x42211dc2090436))))) (q (q (w 0x52c377843d050a 0xa54045847f0952 0x1bd43828a5b080e 0x8ec14382630de2) (w 0x140c0ba8329043a 0x892084c20903de 0x424056414b9116 0xf402780630012)) (q (w 0x10e418989088213 0x14dc09a82ef09fa 0x9f423f88f10b06 0x87c40680e50316) (w 0xcf41f68801024a 0x3843988095045e 0x24b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(2,3456759802112509794809503356645026060241616900),(3,9335137994716076343465),(4,136350784110696),(5,9150409306713055330424),(7,119860593524869),(8,119860593524871),(10,119860593524883),(11,860288145685758111),(12,10773348932546904498180),(13,1116985623434821697),(14,186918318972933),(15,29233467235619820632305282683280144284232951414790),(16,76472675527315821558046882),(17,2150183034709357619822776927117332),(18,6936846557963776775733581942325252),(22,13691822245),(23,56494765949350591555292981641659719686),(24,5132063715084386398660961360871444),(25,138550545940501),(26,262472003748216226435247390748),(27,846783026726162629682228797491),(30,92915846938676),(32,631425893485965129097560735903),(34,1116978479696379925),(38,1139467887107973173),(39,761166618121740342),(40,262470492037462821444218200084),(41,5172640913693411033638033176125590),(42,1148557008569860269),(43,423374102792151065),(44,69825968332862),(45,3300664114626700120080608254662740416550551556),(46,1144000077460652053),(47,711654513232298005),(49,761178163128369217),(50,3456788386828373837507289138230258900228161540),(51,981897982156128310),(52,626470506108633883748926300316),(53,207261633257479),(55,7261870199318887070955812499660841),(56,5132063720829588397348999016996984),(57,126039851215756281657196597),(59,27716837426),(60,5132063720829588397327008784441464),(62,316951037953331118674845065266),(63,1004414879170551860),(64,120960776265888),(65,262470492037462823644113813510),(66,819740904289386517),(69,1148557004878659741),(71,8458012414493703636367154459328518),(75,519972726879272356978646127402216506015772),(78,51683221118996),(79,314468810017885024815547850772),(81,9150301217023463555192),(82,9150670515491845636216),(83,9372062948129516019732),(84,1144051204818452534),(85,414361405844873241),(86,138549807366248),(88,22885597236),(89,10330505461644010881041),(92,626470505813427430125217325218),(94,9335137994716076122276),(96,583981373029937081151360724052727445004308),(97,37385073229832),(98,1085488470368190623),(99,3407942),(101,37887460549781589250162963966414004372),(103,30528845261952103863279645),(105,792320313167227023218662678549),(106,631425893818128133911882743983),(107,57181181886502),(108,560804118181339986443303505563783516405788),(110,1139532214645030940),(112,292764215905853465),(114,11400565274093014949908),(115,38690312209609749105418257),(116,8892375535822937227337),(117,9150400295664033398849),(118,2576128493178741313472626935898132),(119,2596462900193605457090606491222064),(125,42041865882175606802579552874665517081),(127,1121518366965891225),(129,76473745632149423563350185),(132,761166618121740312),(133,10957937992465178337321),(134,51510140682738183651674896389533638686),(139,196269604307017),(141,9150400305008338599988),(143,9335178506218914463837),(144,881518488354874911593370779676),(145,4899504148),(146,42208120932346024166368151673999106073),(147,139104999669917),(148,75564874335441879613825181),(149,20737392660),(156,229255154540621),(159,76473708671047347946823730),(160,136900539498520),(161,11363649242107861958661),(162,6778593300),(163,1148510267580416030),(164,571992888884535316),(165,93096623288778781175988244),(166,9150589483137300160632),(168,2302025),(171,810742502202318980),(172,139102919237789),(173,4722938502151708328009),(174,3456788386828252150479121295447848218536230916),(176,1139547059999326328),(179,981897982156013608),(180,3691397127),(181,762647537650246963435265237012),(183,77078356133923176580382879),(186,136900539645976),(187,1148557008100139191),(192,6778749001),(193,5172640921553310640696173934870601),(195,9150287705672744927297),(196,9150580441849694978113),(197,11474352250387853156372),(198,12101532526851450544135),(199,9335137994716478775460),(200,13208364209914352427049),(201,626431815870184203403965931540),(203,487301963811341286000979146616945768546308),(204,864795044384989340),(205,153933305765896),(206,626472621470442188529159315477),(207,102266259734690),(209,9335119980315284979874),(210,11363433064927097757716),(212,60487095108637490171915278097915912212),(213,631424986976153428354602909855),(214,32040223865872979486744601),(216,2843689420111404222820895054781308680675049540),(217,126039851832793957874966548),(219,128453091209504457738747952),(221,34155991781788153501220900),(222,9408979023553701380196),(224,136900539646006),(225,423374102792151071),(226,1148524020670759074),(227,1139532215585521718),(228,631425893485965112055130505375),(229,76473634699426770075811892),(230,1720445434923434075),(232,42374274409554355372751187503551291542),(233,262473513909231446855698817044),(234,869299742987010207),(235,1603340847951945764),(236,9335079391288017469470),(237,423374102657753113),(238,4685981958659623100471),(239,1139514621251829917),(240,51681207705650),(241,4686022496004071759934),(242,188567922049032),(243,1148522920622260386),(245,1139516821281816738),(246,32040039429960188427493401),(248,38689795520627303036166161),(250,869296994543485073),(251,869296994543542434),(252,57178765844487),(253,32039854976033549621280772),(254,77078355863677507559686165),(258,77078356174465465610158239),(259,810705112095162376),(263,819754098428919829),(264,1139514621721690274),(265,810734804546076693),(266,1139479979789565982),(267,328798509006528520),(268,619044376919470616649068347538),(271,32039227741692999170957337),(273,14905446628856040955950),(280,17614197995915266153719024705901805612),(281,92916786135064),(284,12654934847413067112486),(311,1261043631872221204),(312,626472622171364408590058324088),(313,7711671380095188181124),(314,228700096462855),(316,544759509646406076895413289100),(317,140204712583327),(320,468414497984413703),(323,315287711735234591),(326,9408843893572164059160),(327,99135754491495030840434713),(329,77078245493997729314750673),(330,77078097798411661318832287),(332,2398346975800010727444),(333,1148538865755349149),(337,3481969),(338,1148557009375109293),(344,77078356138432821441503394),(349,8458012414493703604840307800293382),(357,1080962876816883733),(359,98966516727829),(360,5132068668962635908014202881851551),(362,2596428236361126722893403149271088),(364,3416421),(365,1148555360443310239),(366,102762605782353958121209876),(367,9335178522162974015650),(371,140204712624285),(373,1026919681288339477),(376,1139543212446818480),(378,1139529466739392672),(381,1130533264413204676),(388,487335859064366767922375226486319650750468),(389,9335137994714465509540),(391,14631461010),(392,124804368744580),(401,13691822212),(414,1491011),(421,9408979019151762096290),(422,229265019519026),(424,9408965514404019552462),(442,139101979844796),(443,762617007808613081687085219860),(445,6778593318),(449,1860056472676327497),(452,1612349146516611113),(455,548888),(458,51680737902630),(460,32039965665502439871258630),(474,9335178533160573698252),(482,51681945903145),(485,3300654586387409448044185314602606844367224836),(499,9335174030108285902912),(513,93701159728911094554992664),(520,15975452360722967052326),(548,1612349146718289993),(553,423374101181308948),(563,1387144422915194909),(570,1612358493171130438),(572,2398324456702026702877),(584,14905541226988472623148),(586,11400664334043095466032),(587,139104060186781),(605,196819359965222),(610,131957436039342),(611,139654017433774),(614,886454532365473789395949920292),(634,235303676428338),(639,103367068692158524131131410),(649,454914144798801961),(651,572019279982420009),(682,1661888742619365449),(686,9335169516063364980888),(697,18858344468),(698,1878028534149185555),(699,1823994134176776196),(701,229254953140297),(702,3481897),(703,576530577600528439),(704,3383607),(705,170428463505461),(715,1751958533056086060),(723,3514649),(724,3547417),(729,3318049),(740,257506036793989633953746812936),(742,3547433),(744,191321265004572),(745,14499618272979467206722),(749,14942340130748496445506),(750,229256362475570),(755,3547445),(756,11474343210751126437896),(758,3137847),(761,3547447),(769,22951829511),(772,111527244142544980015390745),(775,3547457),(780,11363487112520941248532),(785,3514697),(786,237502699683890),(800,140204713017532),(802,3514709),(806,3837251568591855321096),(808,468412848314703910),(813,80273342496840),(819,9372085538152712339582),(823,107901352276055761768742960),(824,3481957),(827,33249297417062336535273510),(829,3481959),(830,140204712624221),(834,88520953937948),(836,1535760461839237140),(838,981897982155882520),(842,140204712763580),(846,227057339220018),(849,881506399244266231986032812052),(853,69826572263462),(854,576530579479601183),(858,32946918338680239438708780),(859,107598382910851808959569961),(860,126034354072493372836585513),(861,51177427936563469212387987541813526534),(862,1117012568181407864),(864,314468810017930061361778638892),(865,6896333734051585950770118976045076),(867,83572547723273),(882,9334903781686459678748),(889,38688024583643434395533329),(895,187473511129126),(900,9408979019151762096192),(935,76473745654667421699965096),(939,1139543212245295261),(941,11275280489),(951,9335178530949804883988),(953,3837377681476385538089),(955,40133852299272),(956,981897982156210240),(957,40134926082068),(974,1139536064882180124),(975,12080177204),(979,139103052562460),(985,864726315578892308),(986,631425893670432554441829171358),(990,1842160268512215044),(1006,1080962875139153972),(1008,139653278580805),(1009,13134550210372683866153),(1034,77078356084380282144030774),(1046,1080963974248079414),(1050,1387141674270367769),(1051,3383639),(1054,14093884496544566616126),(1055,2801737),(1056,51679194193940),(1058,140204713017564),(1059,3383679),(1061,65974992961560),(1063,1067452075250319412),(1066,119307280253000),(1067,119305065267224),(1068,140204712886460),(1070,1116981226327506974),(1073,99516070953000),(1080,3416405),(1081,8597047495454515265576),(1085,27984953364),(1087,139104999612573),(1088,3023207),(1089,1139543212245614780),(1094,4722911448664683872276),(1095,262463237744544753136515039236),(1096,1139548159443640477),(1097,1148557009710989502),(1099,3416373),(1100,92919001186358),(1101,1139543210634739869),(1103,1535756613347213332),(1104,306273915075067924),(1106,3837377684774584614932),(1107,139100838273117),(1111,186923352809492),(1112,70376864907284),(1113,3383655),(1114,9150665995397530320961),(1115,1148536666195222681),(1116,8892393620597372199081),(1117,9335137996364538290345),(1118,3383390),(1119,279253417023799316),(1120,136892821962776),(1122,11400556238304780255240),(1125,1148557009711120606),(1126,13577380161132121882672),(1129,1396149973036736553),(1132,12544848947193273139292),(1133,3514711),(1136,89464680070542517336350758),(1137,130881457452301340566282278),(1139,170427993604115),(1141,98966515687445),(1142,125356405727284),(1144,1387138925356941337),(1147,85766739009557),(1150,3481929),(1152,229254348963860),(1154,12544830931145294381076),(1155,187468410421256),(1156,37385543032852),(1157,38485054660628),(1158,38486598369318),(1159,38486598393894),(1160,50579682566164),(1162,38688024574640083901292564),(1163,1396151622304055327),(1164,1148557009711120574),(1165,170437120548902),(1167,15200626079025269907526),(1169,70377267453983),(1173,120960775880799),(1174,170428463505427),(1175,4685788276936067563551),(1176,89464679944432381115809817),(1179,186923755315220),(1180,6308986900),(1182,1148555360443285663),(1183,1531349230516961300),(1184,9335178533160036696237),(1188,124524082295756912652320816),(1189,6174613524),(1191,1085489570484183200),(1192,22952001609),(1193,1337629569448460326),(1194,1139548160853319868),(1196,1067474072463057056),(1197,99135754491495030840434705),(1198,468414497582145574),(1203,9335115476717939490980),(1206,1117018059497611305),(1209,1878068121399910453),(1213,22818824212),(1214,1148524020469465247),(1215,1842008535035191302),(1216,262463237744553761983627837444),(1225,1612358493171130441),(1227,1603340298196131876),(1229,901327947130241644524191711273),(1236,1148557009912447198),(1237,9335043396581295685780),(1243,10330505466592283009044),(1245,11437229051169969840137),(1246,1603340298196131908),(1248,1148557009711145167),(1255,468429891482976276),(1256,14831656980),(1262,51679194226713),(1264,1139543210634682525),(1268,1387141674270367764),(1270,140204444549336),(1271,1396151622304153647),(1273,1139548160853319900),(1274,9224480046622554079378),(1281,2801887),(1282,9335119980314076512296),(1285,1148557009912316094),(1288,3383366),(1289,3984965149814424109076),(1290,1603343596999450660),(1291,468429892758347817),(1293,8590925891),(1294,70376864899125),(1299,911162558709727164256689332265),(1302,999920078052122777),(1305,306277763567206420),(1309,1148557009375502556),(1318,1148557008569901229),(1321,292764215905869849),(1324,13134550210372281212969),(1325,1148557009911931039),(1326,4501446939737518915604),(1328,999917875203612765),(1330,999920078052106393),(1334,170427993702441),(1336,1387212592770359321),(1337,170428463505449),(1343,120957017251921),(1344,71335183677961894102401192),(1352,887308094182588581),(1353,71335183677961894706446504),(1361,51681207705653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef445780350791 0x17c443888db077e 0x224c15685830bd6 0x3841f881250a06) (w 0xcf4084809500ae 0xf4031804f045e 0x1ca01ac009015a 0x1dc2027c41f062e)) (q (w 0x8ca031c12d031e 0x179c53840738a12 0xf1c1ed86530a6e 0x2412056c0951272) (w 0x23c443884fd026a 0x21cc072864b0a6e 0x51441f83db0f9a 0x87c13e80951296))) (q (q (w 0x1f1c284816d0f96 0x97c12687b100e6 0x22cc2664073807a 0x42c11385df0213) (w 0x572085c209027a 0x52c4a541458276 0x22cc03783c28297 0x2282037c581106e)) (q (w 0x49a0aec13d062e 0x227c1de41ef8542 0x194322801c843b 0x89c0bc817b0bca) (w 0x171446982c3028a 0x8241c782bb0bd6 0x243a00ec10b02c6 0x516194806582c6)))) (q (q (q (w 0x142442582610e06 0x5ee1f8839482f3 0x37408c83cd082a 0x58c10480990e3e) (w 0x1cc0bc87830dfa 0x9f41ed888281bb 0xefc06880248467 0x15d446d8225077a)) (q (w 0x17c41f9889710e2 0xc47383950bd6 0x10043bc40038412 0xf6c17a84150102) (w 0x8941de811104fa 0x24bc2ef863d0e76 0xc00e832900de 0x58c06e810b079a))) (q (q (w 0x5e437e878302d2 0xe1c780730412 0x1bea012c13d139d 0x34600182610492) (w 0x34437e824f0f61 0x173408440038006 0x4f421686750cda 0xb3a068c209083e)) (q (w 0x376292821b03de 0x144aa81bf0989 0x4dc09d827d0726 0x155c449826b0e0a) (w 0x239c1bb8227044a 0x17cc2f3840311a6 0x58c1048525071e 0xca432983c28213))))) (q (q (q (q (w 0x71444983f10212 0x8240ae8705149a 0x1bd428482490df6 0x1c4406e87030a06) (w 0xe00180730dee 0x12641ed81170d6d 0x37618b864110b2 0xa084c4990d45)) (q (w 0xe4c449400384c2 0x1ec208bc5250aae 0x1e0c3e5824f028a 0xe00186fd00e6) (w 0xc13082550df1 0x58c355870a828b 0x1bf412d879a82bb 0x1e2a001c003028a))) (q (q (w 0x23c41df8171084a 0x16a42f38871016e 0x194c32588db09ea 0x2b41e383950a36) (w 0xc0a0a2c0950412 0x13cc452417183ea 0x225c09e88f082f3 0x160c0fac5eb0316)) (q (w 0x7941e34227812a 0x8ee0c58a6c83cb 0x1eda135c0950412 0x1eda085c0250216) (w 0x254085826b0ef6 0xab40b8410b867a 0x3d42c186d50a52 0x9f40c580470a6e)))) (q (q (q (w 0x1343bb83db1216 0x1e244a58329043e 0xcf408587510f02 0xdea023c249012a) (w 0x1e643d0810b82c6 0x213c24b417184aa 0x1e643d088eb0a2e 0x1e820b8c17104aa)) (q (w 0x5c412a821f8ef6 0x9543bf4171808e 0x924023817104db 0x2a42023c00300e6) (w 0x255421a8437053e 0x2102144c4a102e3 0xb240f0428b81ee 0x19c435142b587f6))) (q (q (w 0xaee32386430bce 0x29b2160c2550f5d 0x4f447885df0b02 0x5141f88893101a) (w 0x108411d41458412 0xcf411382ad028a 0x254023822f0412 0x1eda0a2c0730006)) (q (w 0x25412487b9004a 0x8ee12487c4844f 0x7141f1811700cd 0x1a5442c82490eb2) (w 0xfc4145873880cf 0xc04372889305b6 0x19c145c5250492 0x514113823b149a)))))) (q (q (q (q (q (w 0x19e0238003012a 0x1604459832f0611 0xe141fa831b063e 0x242c42089090b3e) (w 0x1c6c47580f7016a 0x1e8c16d873703de 0x954292822f067a 0xfc44ee41458582)) (q (w 0x1cdc38d889301ee 0x1d5416d81ef038a 0xb0452682550a4a 0x19c0238003028a) (w 0x9541248798828b 0x8d2033c067028a 0x20020a2c20903ea 0x7bc39880910ef6))) (q (q (w 0xc03384f70a06 0x20d41454067808e 0xef41ed885904fa 0x2d42d08871112e) (w 0x7bc38c809101ee 0x149428182db0e6a 0x11c033879704da 0x422023c00300e6)) (q (w 0x192c29d85e705b2 0x24e41e383db0ca6 0x3de2f3822880cf 0x19c1e3827d0ca6) (w 0x2543bb4067827a 0xf6c04e41098096 0x1e0c08487ca813b 0x71602380730006)))) (q (q (q (w 0x90c3d885170f95 0xf9c3e980730f06 0x7be02381c50f36 0xba410880550529) (w 0x1ecc3c140559126 0x149443f871f0122 0x7143cd80730006 0xe02381ef0fb2)) (q (w 0x284a023c0950289 0x23c2039c803062e 0x177c2f580b71376 0x82403b85dd0b3e) (w 0x97c124878d0f76 0x1c1c04a848d091e 0x1f3c12a87a504c2 0xefa001c003028b))) (q (q (w 0x179c43888f1084e 0x2541e386530c96 0x2dc19a83c8838b 0x191c31e85a9106e) (w 0x215c232884a83df 0x116422b878883eb 0x1edc13587a08423 0x25ca113c33d08ca)) (q (w 0x8d4325851b087e 0x62c072883f0296 0x1e0404a82090f12 0x7d410882270efe) (w 0x97c12a85190a12 0xc2288249067a 0x3940b988f083eb 0x24fa023c095008e))))) (q (q (q (q (w 0x9643cd809503de 0x1f2c21084710f06 0x6b4119894a82e7 0x9343cd87b1012a) (w 0x11743c187d304b2 0x1f2c0b987cd08ca 0x7d43e383cd0dfa 0x5ce00184510a32)) (q (w 0xc28484591095 0x117c144870a83df 0x97c130884b0e0a 0x13dc228850904aa) (w 0x5cc00181ef09f2 0x116412f878883df 0x1efa0fac00308ae 0x13e427b87b90512))) (q (q (w 0x84612f82550a0a 0x1e8c3d4884f02e1 0x114422f8211008e 0x141419e84f909ee) (w 0x31a023c25f04aa 0x151c220843f12e6 0x2b40c58583046a 0x1e043bf80950412)) (q (w 0x95412f80470f2e 0x141419e850309ee 0x5cc00181ef03ea 0x31e22b87ca808f) (w 0x142442584650f95 0xa0b8c0470006 0x1f4a063c047018e 0x5b422f826507ce)))) (q (q (q (w 0x3940a587ca83df 0x9643cd80950412 0xc06381ef0f06 0x5c4057833d09ee) (w 0x5cc28280470f62 0x8d422083c88007 0x8244b985eb0c96 0xe0a28002808f)) (q (w 0x31e04d812b0285 0xad2095c3d90d79 0x5e406341438412 0x1332063c09b063e) (w 0x4f42f7857d0cf6 0x58c11a81458412 0xc3fe41718412 0x1c0c12e878882e7))) (q (q (w 0x5e60b9800108c6 0x742ef858111cd 0x58c1048169044a 0xf6c27e88d8803b) (w 0x7be250888312aa 0x91c032c0650f81 0x119406e41f58652 0x5e40fa884a81bb)) (q (w 0x1eaa0fac0030e1a 0xc38681f504a6 0x846230800083eb 0x1a8a0bcc17903ea) (w 0x21c416c83bd114e 0x204c07d41f5912e 0x2bc08e8044844f 0x89c0e281ac823b))))))) (q (q (q (q (q (q (w 0x243f482450f82 0x157402241c59026 0x14da11ac3f10467 0xf6c325843f069a) (w 0x82449c83c7072a 0x9143e0423b812a 0x204c004823b048f 0x91a11dc1790006)) (q (w 0xc0bc823b044e 0x204c07d80ac844f 0x5e413e81c4815b 0x3ee001829d0f56) (w 0x1e240e2c4630001 0x3c008865a8477 0xf8c1d48247802a 0x1fd4250888309da))) (q (q (w 0x8ec0ff845505e2 0xc0a124c00108a2 0x3d41ed82ad0042 0x824420893903c2) (w 0x9243c882450f7e 0x863d081c5012a 0x8601082510475 0xe43aa809503c9)) (q (w 0x1dc40ff818504a2 0x84096812f0ea2 0x116c0e2800108a2 0x115400040218002) (w 0x23c400c88348073 0x4be057819c8033 0x22fc2f584230bb9 0x8242a1853f0b06)))) (q (q (q (w 0x223421388b0830b 0x139a0c2c001030a 0x22ec25283a9098e 0x45418181d505ae) (w 0x11443c4873f03fe 0xfec29e81c50002 0x16dc00c41158042 0x8c42cb88b1063a)) (q (w 0x69c16382c30a86 0x3940c588f10b06 0xb2c3d48185035a 0x1f9412287bf04a2) (w 0x2bc08a880f0f22 0x841f983f7038a 0x12344b987a48033 0x21c441b80c1091e))) (q (q (w 0x1a9c35885f30b52 0x286c28786b30d52 0x422d8018822b 0xc4c2b088b08033) (w 0xe43b4843900c6 0xfc40008451025e 0x1d441288133025a 0x6601081c50032)) (q (w 0x2bc3cb817704cd 0x6401083f1038a 0x4b6001817902e6 0x24220bbc03902e5) (w 0x174c2c1836701c6 0xfe41fa80ab0316 0x255439f88030f46 0x15a4292897d0d96))))) (q (q (q (q (w 0x64264880103fe 0x8bc19e8177025a 0x841f8812f022a 0x5e40b98003038a) (w 0x23c4086858281c7 0xcf4072818b035a 0x2aa086c209045e 0x208c3d4810d0cfa)) (q (w 0x4bc071845b101e 0x6401083f10002 0x5dc001817902e6 0x8612287b68033) (w 0x1e2200cc12d0032 0x5cc0e2801904a2 0x179c41a87a08033 0x1ee2055c3c70ca6))) (q (q (w 0x2ac01040e3848a 0x6b424680468157 0x1e84117833d0002 0x2ac01081150a7e) (w 0x9f401c878911d6 0x860e2829d0542 0x1dc2d386450181 0x177c2f28581106e)) (q (w 0x1e84023c209106a 0xa84475822f067a 0x1e4203bc27d053a 0x1e0422d8709097e) (w 0x12fc40040ab8f2e 0x20b2060c4a109ce 0x7dc07180c1048a 0x7ac01c80770156)))) (q (q (q (w 0xa7c0e2800108a2 0x5cc00c80210522 0x9143ac402182f2 0x1d843a88755008e) (w 0xa8414e88eb0042 0x5e40e2801904fa 0x11c4012401982e6 0x1eac08481788043)) (q (w 0x89a023c0030032 0x1eac023879301f6 0x11e00c82110006 0xbd41f680810d79) (w 0x7940228159023a 0x12c14e80af079e 0x2dc1ed857280ef 0xfec42e8233082a))) (q (q (w 0x2bc1e7807707e2 0x640258003008e 0x115c404407782f2 0x30612887928157) (w 0x844001804700ee 0x4243d540478032 0x2b605687c080ef 0x2b2071c45d103d)) (q (w 0x1eac03b8793048a 0x8d41e240778a4a 0x30402580af0eee 0x209c03b823d0f82) (w 0x11c00c81790006 0x42308018808f 0x11843e58019808e 0x6400187d50002)))))) (q (q (q (q (q (w 0x6610084ec8007 0x1e9c1de82850d11 0x4a40cf404787b6 0xd2c06887b680ef) (w 0x190424c84a509ba 0x11443b287f51002 0x76409e8046815b 0xef432385a904de)) (q (w 0x2004292853707b6 0x141428c8857012a 0x992060c003045e 0x20044f680d1879a) (w 0xc17680ad0182 0x1a1c0d440ad8f42 0x8342f386710f7a 0xef410e86470c86))) (q (q (w 0x107c452831b063e 0x30622c8095027a 0x1864106820b1301 0x19b40df85e70d3a) (w 0x14a4216819f0cea 0xc7c24c84a50a36 0x229429d853704ea 0x107c023c04703ea)) (q (w 0x1f6c3fa813d08b2 0x215c04a87f70eca 0x3ee28280030a32 0x93c3818095008d) (w 0x1f6c3fa813d083e 0x3ec22887f70eca 0x51446940478006 0x43637d80fb8572)))) (q (q (q (w 0x3ee3fa80fb0f6d 0x3ea08ac0d10a31 0x1e840568003008e 0x2b622c81d6808f) (w 0x1dbc2f184990ce2 0x19a07dc13d0452 0x68415580cd0242 0x1ef432e86871336)) (q (w 0x20dc338820d0182 0x178c182831f14ba 0x229428d85290bbe 0x116420f80fb0452) (w 0xc13e82ed027a 0x93c3fa8703012a 0x1eda023c0470992 0x1e8402387f502e2))) (q (q (w 0x12f40958558808f 0x1294251834b03ce 0x14943ba86410a6e 0x11c3fe40678a0e) (w 0x13e45498954808f 0x30623d84a109ee 0x215c3d381010169 0xf6c1de86470b52)) (q (w 0x11ec06085190e9e 0x1c0a08ec0470006 0x476127811d012a 0x27bc47382af0009) (w 0x4dc09d85f311a6 0x8241de821d0c8e 0x47408a400582c6 0x11ec060800305da))))) (q (q (q (q (w 0x582023c7a1008e 0x47651d85071382 0x11e3c480470ff9 0x13cc106820b032d) (w 0x4a650b87248243 0x1dea095c4710099 0x4ac127870505d6 0x1241b183a68257)) (q (w 0x1dcc19f833b0ba2 0x25fc31d865d0652 0xdc112412d831a 0x16842cf8897106e) (w 0xde08083dd0176 0x49c44d80810ccd 0x1cc41e683ed0232 0xf6c074412f8e22))) (q (q (w 0xf3428c84f70a6e 0x26406e812f021a 0xc2388025012a 0xf6c1f6812881d3) (w 0x4640a1871c8253 0x14ec270841b0d0a 0x3a408683cd0252 0x25409580dd025e)) (q (w 0xc23880250132 0x1ae430e812c81bb 0xc5c04c80dd04fa 0xcf42648471004a) (w 0x6f2012c0470256 0x1e7449540dd8a06 0x177c46d84670786 0xca4469806f0be2)))) (q (q (q (w 0x1d041e6811108ca 0x9ac15c81430e0a 0x1ee410480dd101a 0x4ac19e80251006) (w 0x81a012c0470006 0x23b412786f90096 0x1e6206ec7a308e2 0x943d180dd0216)) (q (w 0xdd40164025808e 0x255427e8435086e 0x1ea016c47b0942 0xac013800f072e) (w 0x80c09a843d0646 0x1394276876f035e 0x103420782cf0332 0x93c1f483e307da))) (q (q (w 0x1464250800305da 0xb429780c108f6 0xbb406880278e9e 0x30423d85190006) (w 0x12c16787768057 0x8bc12788c107da 0x30428c802b01a2 0xbb4012847b0e9e)) (q (w 0x132012c0470006 0x452015c77f08ae 0x1e2c23d80c1004e 0xbb4012877f0056) (w 0xcea012c0470006 0x20dc31183c314fe 0xca43f1866d0ce6 0x1c3439683ed0232)))))))) (q (q (q (q (q (q (q (w 0xc5c01080950132 0x12e4224402788e2 0xc4c228818d0d76 0x8a409a843b086e) (w 0x179c45988fd034a 0xef4323863d0c86 0x13cc3968099050a 0xf6c09f83ed104e)) (q (w 0x2554441864109fa 0x128400187e91026 0xef2015c0271012 0x20dc32283c30d86) (w 0xc540b585df0bca 0x186435d404d8626 0x191c01f85e700f7 0xc02683bf0c9a))) (q (q (w 0x3141be86bc809b 0x34014827900e2 0x149c250896702ae 0xe9a006c3ed13e6) (w 0xd8c31d865d0ba2 0xcfc19d897f0092 0x21c447e83b9031a 0xc4c41f864b0c9e)) (q (w 0x2543868119001a 0x1144194804d010e 0x6fc41384fd1502 0xaa40ef8a3b13e6) (w 0x204c26480cd07da 0x202425087750fd2 0x1e4c015827d004e 0x3602380250f56)))) (q (q (q (w 0x22cc2328329032d 0x1dbc31e81370276 0xef4279820d0416 0x204c1ed813f0a5e) (w 0x202425080030fd2 0x223a014c02b004e 0x82c226864d0086 0xca433c84f3041a)) (q (w 0xc4c228887b1466 0x6840da8967086e 0x27cc27e85290556 0x1fa440982ed0052) (w 0x9c40484a10006 0x1cb404c802b04fa 0x943c9800d0f56 0x206c02d400d808e))) (q (q (w 0x2b2012c8230fe2 0x9fc01286410932 0x19c42e6813d0452 0x191c2f386190c86) (w 0x11640634027877a 0x4f410e820d004e 0x191c13e80f6804f 0x9e09e83bd004e)) (q (w 0x27d2014c69309a5 0x4e00981310266 0x11ac32084990575 0x9f4142872b0e62) (w 0x191c2f3813d0452 0x10e0b8871c8057 0x149442c827d01f5 0x11e3fa83ed1002))))) (q (q (q (q (w 0x14ec0fa84990051 0x265c0fd402988d6 0x19c41068475039a 0x178c52e88b3108e) (w 0x3ec114851b0bbe 0xc7c18d802904fa 0x107c25788a5060a 0x159423581e9027a)) (q (w 0xfb43fd80298006 0x11e00687f5008e 0x2002024c4c51231 0x92026c3db10b2) (w 0x15f4106820b0342 0x14a42f18a5d0556 0x3ec114851b0a4a 0xbb420f804d04fa))) (q (q (w 0xac1df831f027a 0x1c12012c003004e 0x7642d4824f04de 0xef400286470f72) (w 0x9e3ef88030006 0x6641ab82df0091 0x9c1ed8859076a 0x1da440685250a06)) (q (w 0x9600182ed004a 0x126c4708a59111d 0x82c2e686710912 0x191c32182bb041a) (w 0x4f41de821d018e 0xf6c014402788d6 0x9e00187fb004e 0xa614281011229)))) (q (q (q (w 0x1c1400e824f0f71 0x159422f82850052 0x200c403872503d2 0x340238025004e) (w 0x25641da401d8006 0x120c4f640258a66 0x215c0068801004f 0x2852014c01d012a)) (q (w 0x82c03e402b8cde 0x14cc44784910a36 0xac24484990936 0x12bc33b81650aee) (w 0x7a42358565083e 0x1fd41c7813d0ff6 0xc00683ed0052 0x7404a808d0136))) (q (q (w 0x1c9412780428053 0x7404c8029059e 0x14a40d1401d8f12 0x282c174808a8053) (w 0x1d94400873f0e46 0x15c07083f114a6 0x280c505402b8006 0xf6c29984a903ce)) (q (w 0x3f42cf8911106e 0x1edc10a852504de 0xc01587651002 0xa64102873e8057) (w 0x14dc299827d0952 0x140c3db800507b6 0x2004381824f0a4a 0xac1c787f70eca)))))) (q (q (q (q (q (w 0xae00e84210006 0x14e4254801700ed 0x129c1f785328087 0x1360b1817a808f) (w 0x20420a83ff048d 0x1c8c3d38119008e 0x215c40085250e06 0xac04c8095003a)) (q (w 0xec0f2402b8f12 0x16e10681d28077 0xbe430c82bd0d75 0x21c430785e704ea) (w 0x245408082dd0c8e 0xeac36381e480e3 0x129c1238405082e 0x43c093853b0a4e))) (q (q (w 0x9f414287230f4e 0x25a03bc0af0006 0x19141de83bf06ce 0xf0c15e807b0bca) (w 0x181c32586c505f2 0x1f6c3fb8421011e 0x16c001856503d2 0xec03b89150202)) (q (w 0x15940f481490e7e 0xc21087f70fb6 0xa8c25784d680b7 0x14ec321839b0932) (w 0x1e9c16e810f082e 0x1fdc13e82850e46 0x1c42b281e90fb6 0x16c1f883f707e6)))) (q (q (q (w 0x1fec39f81e90aca 0xc0a487f70fb6 0xc15c857e80b7 0x159412787b701da) (w 0xe3c3fb87fb0e06 0xac210800300b6 0x763c4800d003a 0xe6c15c83f101dd)) (q (w 0x117c25787b7082a 0x159412781190836 0x1c0c39187a703d2 0x26442b87890ff6) (w 0x34001801d012a 0xd9435a401d8056 0x1cda015ca2709a6 0x16e15682b7127a))) (q (q (w 0x186200ec01d0f41 0x46420d40718bce 0xe6c3888731079a 0x6ec04a809907b6) (w 0x1f8409e80210ee6 0x14ea03bc477101a 0xa60ef85370052 0x66c35d827f111d)) (q (w 0x7a4025803b1262 0x179c30c85cd0b52 0x21c41df83190ca6 0xee19483c30c96) (w 0x1c4412783c50f89 0x206c3f880030076 0x1c441e68a6480f7 0x6fc03d83f10ef6))))) (q (q (q (q (w 0x1dc3be83ed0052 0x19ec227407d9046 0x1ec32784b102be 0x1ee19484770786) (w 0x11e40028a610e99 0xf34054881b0fe2 0x1ec1f8877b0e22 0x10840f4807d0e62)) (q (w 0x16001882300ee 0x1f1420a82090099 0xf34127811907da 0x25404c87110e62) (w 0x114c3854005800a 0x1efc40a824f07e2 0x296c13e87470532 0x201c04583ed024e))) (q (q (w 0x13629280030ee2 0x1aec01f816502f9 0xa429b81bf04fa 0x21c430c83bd07b6) (w 0x194c32585cd0bce 0x1d041f8845280ef 0xf3452d83510e0a 0xed44f6808b06ae)) (q (w 0x149400184830ed2 0x9ec399407b87da 0x1bd402b875908a6 0x1d0c01d407d8006) (w 0xf0a01dc4530e7a 0xe3c383832900ee 0x22c0df8a5b0076 0xc0f4847700fa)))) (q (q (q (w 0xc3c10c403b8a4a 0x1ed421983ff002a 0x4644f6829b0102 0x14cc28183cd049e) (w 0x11c093829707da 0x4c04540818a4a 0x282c1a881cf06b6 0x20401d83f11196)) (q (w 0x1494176804d00f6 0x4e00180210a06 0x186423383190241 0x193c2f3887b0cf6) (w 0x12201dc6530c96 0x27416f4049822e 0x47a026c52500fa 0x21c446983bd0eb2))) (q (q (w 0xf0c329864b0be6 0xab4026824f0652 0x12628185250092 0x1240cc809d10b1) (w 0xaaa024c00305da 0x149442c894104ee 0x282c1a8835713a2 0xbb4009804907e2)) (q (w 0x362009c5250006 0x45c14640498106 0x83a026c5031416 0x13415681e71546) (w 0x192c02782eb008e 0x149409382a912a2 0x352023c0950dea 0x7f423b804707e2))))))) (q (q (q (q (q (q (w 0x25428185250596 0xf340408026808f 0x4c00182ed008e 0x22dc14988ca804f) (w 0xa1c3898047880e 0x93c194871d0412 0x26401382cf079a 0x1429285030026)) (q (w 0x7b40ed40058006 0x296c37b87350027 0xc176808b0102 0x51a013c7510f1a) (w 0x1e3400180e10026 0xa6402387348027 0x1bdc1e6824f0f02 0x9c38c82850026))) (q (q (w 0xca422e81930f16 0x140c29287910006 0x92009c0050f2e 0xf3408c83ed0102) (w 0x25404c86f70e32 0x143cb85250026 0xaa002c00305da 0x190c2f382a30c32)) (q (w 0xef2009c1e90c8e 0x1684438887b006e 0xa1402581010176 0x203c3f2872b0e16) (w 0xfcc00982dc804b 0x1dec385402787ee 0x183c2a482f88057 0x15940f486470026)))) (q (q (q (w 0x12342aa88cc806f 0x11dc0ad40478916 0x13e001804d8aca 0x193203dc90705b9) (w 0xfcc03d8307060a 0x334025804f07ee 0xc0f48565008e 0x9c0ad404f88ee)) (q (w 0x11c027838f095e 0xac23b81e90aca 0xae06680210006 0x8240b184110ca5) (w 0x134027c7bf12a2 0x93c08c841507e2 0xc1f6802b079a 0x13602880028057))) (q (q (w 0x1bbc01dc03b107d 0xfdc1f9804d071e 0x1594023832902b6 0xc012847703d2) (w 0x1bc2ef8466804b 0x1efc23283290412 0x734009404d8e56 0x18f44238383095e)) (q (w 0x11dc057838f0042 0x1ce2009c0030aca 0x7741f883fb145a 0x4c1de83db02b6) (w 0x93c02684770aca 0xc0158025079a 0xe0c48f4013800a 0x122012c327073a))))) (q (q (q (q (w 0x2844348402b82d2 0x12620b839b144e 0xfc41fd8213021e 0xfb419484af02b6) (w 0xb2c16784770aca 0x464495404d8006 0x13e395804f07da 0x46420a83f102b5)) (q (w 0x159403dc3cd07da 0xaa03ec4770006 0x82403783f707e6 0x1f438e832902b6) (w 0x11dc0f48565008e 0x1341e6824f009e 0x25404c808d071e 0x4e00280030026))) (q (q (w 0x1e0412780510ded 0x56c1fb83f303ba 0x1e442b2878d08ba 0xae00180050026) (w 0x1bdc38c845d00f5 0x159401580950132 0xc00280130f22 0x1ad424882d4800b)) (q (w 0x1c434d40138bb6 0x4e0f484d90026 0xe741c184b31291 0x11e0b186508057) (w 0x87c026c8c100b6 0x14943d484770f3e 0x1dfc00187af0a06 0x13e006801d000a)))) (q (q (q (w 0x22c52d82170e6d 0xc37c82cf0096 0x2bc02640518eaa 0x140c027879f00a2) (w 0x11dc00187af0a4a 0x34002877f0f52 0xfb4014404d803a 0x3fc1f4807e8053)) (q (w 0x13e08883cd0836 0xe6c0c88881144d 0x13e127804f0f32 0x105c1cd8609144d) (w 0x1b5c167811307da 0x13c37c80e70ef6 0x56c1f883fb0e6e 0x1342b287dd0f3e))) (q (q (w 0x1ea43bf847703d2 0x34001801d000a 0x7611083ca800b 0x9a026c4950451) (w 0x1ff2013c0030aca 0xb9c396404f800a 0xc3d5827d050a 0x20fa028c005104e)) (q (w 0x1fa4409800300ee 0x149401088090eea 0x16c01d872c80b7 0x1fa440988270652) (w 0x3440f847703d2 0x13c00187ab0f26 0xa3c083403b800a 0xc541cf82fd12b6)))))) (q (q (q (q (q (w 0x1b0430788fd0b66 0x152432386430446 0xfcc01382dd096a 0xa142b2802b07f6) (w 0x11dc010827f0506 0x204c0ad800303d2 0x13c23b87ab0fd2 0x207c01d85650f26)) (q (w 0x9e001800d000a 0x4dc30586b5036d 0x1360f4804d05f2 0x124409b88c50c31) (w 0x176c0098337009a 0xfcc01b83bf062a 0xac01384af02b6 0x204c010803b0aca))) (q (q (w 0xc0f487ab0fd2 0x207c3c9804f08ee 0x254a009c00d000a 0xca4257801d111e) (w 0x204c141827f00a2 0x11dc00181e90fd2 0x3440f8793009e 0x1eac009808d0136)) (q (w 0x129c404401d800a 0x192c16c88450fc6 0xfc41ff89510d7a 0xfb40f38893022e) (w 0x1dd428382e70552 0x264396881f08ee 0x34413832900ca 0x1eac009804f0f26)))) (q (q (q (w 0x22f43024021800a 0x7a41fd82bf05f2 0x4cc03140278aca 0xee0e587ac806f) (w 0x56a026c30703f5 0x101c0e8405188ba 0x18e18b851280b7 0x1c62021c1df0085)) (q (w 0x90c002406590fe 0x1dec12d871080df 0x246a038c7971002 0xfc42cf88930b02) (w 0xfc425689a880ef 0x2d403b884080f7 0x21fc0b187230202 0x1edc29285030006))) (q (q (w 0x1bc03887890e06 0x1de002825b000a 0x230203ec3db00c5 0x24da03fc21b0ef6) (w 0x96c38240818dfe 0x15620380548107 0x1bc2047c2b70ca1 0x23c12d86f500aa)) (q (w 0xca423280810106 0xc03f877b02c6 0x19204bc0710a06 0x1494001890b0202) (w 0x26e12d86f680cb 0x1dc04b832900ca 0x91a032c00500e2 0x43c0ac89e1018a))))) (q (q (q (q (w 0xdc41d5824680e3 0x15fc36f83f1082e 0x1c43fd85650de6 0xa9c0ac810f0a76) (w 0x1cfc15c87230f4e 0x29ca038c0030292 0x40405a859f0b02 0xc3db82b900e2)) (q (w 0x1c412d870280e3 0x1e24002806500de 0x12c18b80c280e3 0x1c140b1808080ef) (w 0x2760b1895c812f 0x1dec03f825b012d 0xf6c4808678812f 0x107418989f3089a))) (q (q (w 0x58c194846509fa 0xb41158437087a 0x1fc04b847b0942 0x2a62b28050812f) (w 0x1fc04b825b02b9 0x90c3c0407f8ef6 0xeac0b3409780fe 0x56429d8417094e)) (q (w 0x2812056c2a707da 0x146c29d878b03c6 0xa9c43f83ed126e 0x404325871910e2) (w 0x25c15c890b0792 0x26c03f83290006 0x14032807100fe 0x1eba038c1c100cb)))) (q (q (q (w 0x1fe001881b024a 0x1cfc045ca5b0115 0x1d940708a530e46 0x5d4001807f0f42) (w 0x189204bc07100ca 0x27c2f9848f091a 0xae410480570b06 0x1e8402bc22f067a)) (q (w 0x25c03881750006 0x1c6032825900ca 0xc04bc4570069 0x27040e38a3a8137) (w 0x2ee22e87be813f 0xd404d87b9013e 0xc3e287bb0a06 0x122424680728183))) (q (q (w 0x9340604073806a 0xcd44de80348183 0x190c41b86710792 0xc5c49b80c30c7a) (w 0x824072814a8187 0xc061822f067a 0x31422e803a818b 0x1fc2928503006a)) (q (w 0xee06080030186 0x3843a1808b0e4d 0xec3b687a514a6 0xee00180c100fe) (w 0x25a03fc8030069 0xec13180030e0e 0x22e2045c06500e2 0x128420381ab081a))))))))) (q (q (q (q (q (q (q (w 0xa1c38586f11476 0x82428c832908ba 0x1bd438285030a4a 0xd413187110df2) (w 0x1c401d81410006 0x1c1a04bc08b00ca 0x1c401d809704c6 0x11fc03f403b80ca)) (q (w 0xc045803b08a2 0x414059403b80ca 0x40c0f984ec80ff 0x1b641d880188117) (w 0x6cc25085a100fe 0x9343cc87b90176 0x6604d8003006a 0x6600c824d0f75))) (q (q (w 0x1ce228847f00e5 0x2c43bb8339077d 0x6402b87a5007a 0x50400cc00300e6) (w 0x19144bd800680af 0x89451985e50626 0x1c2c104802d04fa 0x115c22e86f90e0a)) (q (w 0x15c1318707006a 0x194038803b0032 0x6603282590006 0x6a016c4010299) (w 0x64409800308ae 0x2940c480688077 0xec404845d103e 0xc009801b05da)))) (q (q (q (w 0xee00c87fd1026 0xec3a4815104dd 0x6438687fd0006 0x15e009824b0077) (w 0x6c032c4570ff9 0x6440980030026 0x207c22e87fc80d3 0x1a4404807900e3)) (q (w 0x1f041048111027e 0x6c01d87ab00ae 0x6440980030026 0x15c053874880af) (w 0xc4c00340698032 0x21c41de83bf07b6 0xfec3fe89510c96 0x209c03488090026))) (q (q (w 0x1e00c80570e92 0x207c2b280510ff9 0xc41383fb000e 0x1e00c80570e92) (w 0x1f0408e80651011 0xc4011406580e2 0xa640e1828507e2 0x2bc3a4800700ca)) (q (w 0x4c01d80570036 0x643f488130f56 0xbec29c40078006 0x1cb2009c3db0626) (w 0x3f4080874904e2 0x26dc3c940238e1a 0x54438680230063 0x643fe80070006))))) (q (q (q (q (w 0x1f04003823f0482 0x1dc3c9403b8032 0x204c3fe84690236 0xec40f80070436) (w 0x209a02bc0190e1a 0x1b02032c7fd0152 0x15240d38a27073e 0xbf417f82b3057a)) (q (w 0x169c2e482a30c1a 0x7a402584770b4a 0x1fa440987930062 0x117400d40318aca) (w 0x204c032803100d3 0xec40f88270006 0xc600c87fd0e1a 0x209c01d80a9103d))) (q (q (w 0xee00c87fd0006 0xb44021806d01e1 0xebc35e85270192 0xec1f884130756) (w 0x1d2439686e907da 0x3d407e8101020a 0x15c40483cf0062 0x1c00187750e1a)) (q (w 0x1f0412080190f82 0x22d2018c019000e 0x1c420857f0046 0xc38688270572) (w 0x242201dc0190062 0x160441b892d09fe 0x8c1f980b50b3e 0x1fa4409870d0076)))) (q (q (q (w 0xc01882b9000e 0x8e00c87fd104e 0xee32388e30c79 0x10e1948465008d) (w 0xae400382570f26 0x1ff441380030062 0x8e00c881f0046 0xc01882b90139)) (q (w 0x209c3fe802308ee 0x1a43c940318032 0xc40980230062 0xd2a011c0190ffa) (w 0xa943ba80670562 0x10620380408063 0x28ea023c0190ff9 0x21c440483bd07b6))) (q (q (w 0x192c327867b0976 0xc43e0816312a2 0x15e00c80070046 0x20243a481c912a9) (w 0x11940b18081011e 0x11c02b83f10652 0x1f0429280030eea 0x1c011881f0062)) (q (w 0x274451d40318032 0x6c02384571012 0x204c40f80310f26 0x6e01180030032) (w 0x8c00c827b0f81 0x64229870c8063 0x15e00382410006 0xb7c1ed8241030d)))))) (q (q (q (q (q (w 0x15c1f8855905ca 0x141c018874910fe 0x1c00187750f82 0xc600c80230a4a) (w 0xc43c983c5008d 0x1dec02340578032 0x1052032c0190f26 0x2fc11684370a62)) (q (w 0x28c24280a102aa 0x15402d84f909f6 0x16e3ba81110306 0x1d241948163011d) (w 0xfc4032870d00b6 0x1e4c23b803100ae 0x8c00380030032 0x1a4023801b0992))) (q (q (w 0x64409801b008e 0xfcc1e340078006 0x17c409c88db009a 0x116432882370bd6) (w 0x13cc486401982c6 0x1641cc401b81ae 0xc606982fc8047 0x11e37a80910e2d)) (q (w 0x26ac29481b90195 0x21fc15381590a76 0x1bc042404d87da 0x1c0438005009a) (w 0x19647b870280af 0x181a01fc03f0501 0x19e01883990af6 0x1a637b80910e31)))) (q (q (q (w 0x22439380190e49 0x1c0a00cc0930122 0x7e402c839900c6 0x1c1c38286ef08b2) (w 0x17415c80690032 0x96c02b822f067a 0xc0038087009a 0x12bc2694019800a)) (q (w 0x11dc0bf85cd0d36 0x1efc025856503d2 0x12643db87c50f02 0x14ec09a82431182) (w 0xfb43ab82a71356 0x90c04240578436 0x15e001808700ae 0x11940b183290035))) (q (q (w 0x8da036c8010037 0x1fec0b1883d0bda 0x17a411b406f8572 0x1bc025846502c6) (w 0x146c001806d0572 0x9cc20b404b90fe 0x1bc4087840501be 0x1c2c34685651246)) (q (w 0x44c056406d8e22 0x15fc36a873507e2 0xae42b281f11246 0x12c3cb87890f22) (w 0x54c0aa84a700da 0x5644d5853b026a 0xc1f68757054e 0xae402180648097))))) (q (q (q (q (w 0xbc2bf406d8006 0x1a2037c22f067a 0x15c025805d00da 0x640028007010e) (w 0xf1a00cc00504b6 0x19ec46d838900f6 0x17a025c5ef0be2 0x8dc48b82ad127a)) (q (w 0x24439281630096 0x12e28185250006 0x23c0d8804100bd 0x107c0b1832907b6) (w 0x20c2388063062e 0x90c04280650096 0xc12d804700d2 0x10a025c52510fe))) (q (q (w 0x15402f8057856e 0x11c034808500ca 0x12c292887f0006 0x64121825b0a06) (w 0x1e82002c007000a 0x264a00cc7230132 0xc5c40f86b90cf2 0x74010800d08e2)) (q (w 0x143d58793009e 0x132023c0051012 0x12e0238007010e 0x1e4c3ba807d0081) (w 0x10602380051012 0x60406783f90731 0x1043a480f9056e 0x204c2388317007e)))) (q (q (q (w 0x1cb440487930fd2 0x11c12087c10006 0x14003804b008a 0x5ba020c0050ffa) (w 0x20243c9811100fa 0x14003804b008a 0x13402b8748809b 0x11c12087c10006)) (q (w 0x104003804b008a 0x143fe80050f26 0xfc01180628083 0x204c12087c10572) (w 0xc39680470fd2 0x1e4c2388041104e 0x12c0228855062e 0x8e0028809000e))) (q (q (w 0xfec07c82bf019d 0x143fe404d8e92 0x584016894e809f 0xeb4016405587d2) (w 0x44402a841b082a 0x8c027804d00ab 0x12c022872d1012 0x1044138003000e)) (q (w 0xfc0334023800a 0x1f0201fc3170572 0x204c012803f0482 0x1cb402388090fd2) (w 0x25b4003804b008a 0x1e4c0f488270aca 0x207c3fe8003000a 0x8e00280410046))))))) (q (q (q (q (q (q (w 0x96087802d082d 0xb403a800b01e5 0x1ab43a4810f002e 0x129c2b286bd04d2) (w 0x14ec28d882702aa 0x56440f82e71356 0xbb43ab82a71122 0xa400187ab032a)) (q (w 0x1c34022809507da 0x143ba8007010e 0x2fc029400b8046 0x5e08884070c82) (w 0xec11c802f12a1 0xae40b1805903f2 0x5c41382410f82 0x1d5c39684650652))) (q (q (w 0x1c00684a100aa 0x1e4c3ba87e91026 0x143fe80030046 0xfc402440178016) (w 0x14419484af07da 0x8404c85650e5a 0xc08880070f56 0x1e4c00b881f08ee)) (q (w 0xb600580050ffa 0xbe002840700b5 0x9401dc3ab0d79 0x37c0aa84a700c2) (w 0x5640ca89ab0a76 0x1dd41f68029054e 0x21c4301806e804b 0xc43028607106e)))) (q (q (q (w 0x1cb412087c10572 0x209c2b2802b004a 0x7a423b802d005e 0x1ff40018017103e) (w 0x204c00380870222 0x2c01180050f26 0x34013881e802f 0x1e4c001801d0042)) (q (w 0x1400b8749000a 0xadc02187fc801b 0x1d2400582410f82 0x143c9800d002e) (w 0x115c01e40058006 0x1e8417580050f4a 0x22a005c007012a 0x10841f682cb109e))) (q (q (w 0x117416787550052 0xf422887a10016 0x1c00280950f4a 0xd422b87028017) (w 0x2c00280030e0e 0x5e250808a801b 0xa400b845d0595 0x1144381800d0e0a)) (q (w 0x2c37a8707006a 0xb3c002800307da 0x9640028263000e 0x363fe800b800a) (w 0xfb408c80790155 0x240a1874901c6 0x226404c872d1026 0x1c04a870d000a))))) (q (q (q (q (w 0x2aa00bc00d0016 0xfb4409800913e6 0x1c00280990e5a 0x5c4138525001a) (w 0x2400680e30016 0x1eac0058813000a 0xdcc01d40098016 0xf3c0f884130dd2)) (q (w 0x36c06f80c90ffa 0xfc4138810f103e 0xae4491857f0e92 0xfb4173882701d6) (w 0x1c3402287c1054e 0x1c0438863047e 0xc005800502da 0x4c1de40058012))) (q (q (w 0x21c400084511162 0x1e002850f0d52 0x26002875b0001 0x1fd2005c0390009) (w 0x14000800b08c2 0x8a409a830a8017 0x1c1df827d0626 0x1acc2f384a10012)) (q (w 0x1428786a910e2 0x42308800800f 0xc440c7400d800a 0x4d40078011002a) (w 0x1dbc1f183e91382 0x342928a3b0a0e 0x4e00584a10012 0x26440087a71475)))) (q (q (q (w 0x1400084610026 0x27a404f40138016 0x191c0c785e709f2 0x14943b783bd026a) (w 0x190413e8a3b07b6 0x28ec1f680190942 0x40098461001a 0x36002800b0012)) (q (w 0x4e230824b0e05 0xae4104806b003d 0x143c35985e70c1e 0x11843db40178ac6) (w 0x7bc13e8013002e 0x1aa4046809510e2 0x158c2878a1d000e 0x42288003001a))) (q (q (w 0x1084004816d000a 0x11843d040038016 0xe00280010006 0x4400a800f0621) (w 0xfa427e89550172 0xdc05e818f07c6 0x1324001800b029e 0x11843fd40038012)) (q (w 0x116c00280010006 0x1eb4001c0050002 0xc23087fe800b 0xce405b40018002) (w 0x1c3c12c80330246 0x1ffc41f86530b52 0x1f5c1318817006a 0x6c003c79504be)))))) (q (w 0x93c3e180098ffe 0x1f0c12180048017 0x42400340058012 0x143ff800b0e1e) (w 0x140008824800b 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h92 h100 h112 h122 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4113 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1227,(R u112 Z2412 112),Z3612⟩,⟨Z405,Z1506,Z2691,Z3813⟩,⟨Z789,(R u92 Z1633 92),(R (R u121 Z2945 121) u122 122),Z3927⟩,⟨(R u92 Z1026 92),(R u37 Z1960 37),Z3335,Z4018⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4163 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1305,Z2541,Z3656⟩,⟨Z499,Z1542,Z2790,Z3840⟩,⟨(R u112 Z822 112),Z1735,(R u57 Z3124 57),Z3947⟩,⟨Z1076,Z2030,Z3433,(R Z4038 u100 100)⟩⟩,⟨⟨Z155,(R u92 Z1423 92),(R u51 Z2604 51),Z3710⟩,⟨Z619,Z1565,Z2842,Z3880⟩,⟨Z901,(R Z1843 u44 44),Z3219,Z3973⟩,⟨(R u21 Z1130 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3496,Z4062⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1439 92),(R u51 Z2655 51),Z3752⟩,⟨Z724,Z1595,Z2897,Z3910⟩,⟨Z944,(R u37 Z1906 37),Z3269,Z3991⟩,⟨Z1195,(R (R Z2353 u48 48) u62 62),Z3564,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4145,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1239 57),(R u112 Z2462 112),Z3616⟩,⟨(R u42 Z463 42),Z1517,(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨(R Z800 u48 48),(R u37 (R u1 Z1678 1) 37),Z3052,Z3935⟩,⟨(R u21 Z1048 21),(R u37 Z1971 37),Z3351,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4167 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1314 u28 28) u58 58),Z2560,Z3665⟩,⟨Z550,Z1546,Z2797,Z3859⟩,⟨(R u21 (R u1 Z847 1) 21),(R u51 (R u43 Z1773 43) 51),(R u121 Z3138 121),Z3956⟩,⟨(R u21 Z1085 21),(R u112 Z2045 112),Z3439,Z4046⟩⟩,⟨⟨Z160,(R u92 Z1427 92),(R (R u51 Z2615 51) u59 59),Z3716⟩,⟨Z648,Z1572,Z2859,Z3885⟩,⟨Z920,(R u37 Z1875 37),Z3231,Z3978⟩,⟨(R u21 Z1142 21),(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3512,Z4066⟩⟩,⟨⟨Z331,(R u92 Z1445 92),Z2659,Z3757⟩,⟨(R Z749 u11 11),Z1599,(R Z2909 u128 128),Z3915⟩,⟨(R u51 Z956 51),(R u37 Z1911 37),(R (R Z3288 u48 48) u62 62),Z4002⟩,⟨Z1200,(R u112 Z2369 112),Z3572,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1251 57),(R (R u112 Z2482 112) u128 128),Z3620⟩,⟨(R u42 Z472 42),Z1530,(R u101 (R u85 Z2736 85) 101),Z3826⟩,⟨(R u112 Z810 112),(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3939⟩,⟨(R u21 Z1057 21),(R u101 Z1987 101),Z3385,Z4030⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1363 u28 28) u59 59),(R Z2567 u58 58),Z3680⟩,⟨Z576,Z1556,(R u51 Z2813 51),Z3863⟩,⟨(R u85 (R u65 Z873 65) 85),Z1819,Z3204,Z3960⟩,⟨(R u85 Z1105 85),(R u112 Z2057 112),Z3467,Z4050⟩⟩,⟨⟨Z164,(R u92 Z1431 92),Z2647,Z3722⟩,⟨Z681,Z1583,Z2880,Z3898⟩,⟨Z925,(R u37 Z1882 37),(R Z3236 u59 59),Z3982⟩,⟨(R u85 Z1171 85),Z2276,Z3521,Z4074⟩⟩,⟨⟨Z343,(R u21 Z1458 21),Z2663,Z3780⟩,⟨Z774,Z1610,(R u57 Z2925 57),Z3919⟩,⟨Z992,(R u101 Z1934 101),Z3321,Z4010⟩,⟨Z1214,Z2382,Z3578,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4159 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1282,(R (R u112 Z2486 112) u128 128),Z3641⟩,⟨(R u42 Z478 42),Z1537,Z2753,Z3830⟩,⟨(R u112 Z816 112),(R u42 Z1727 42),(R (R Z3099 u122 122) u128 128),Z3943⟩,⟨(R u85 Z1066 85),Z2009,Z3408,Z4034⟩⟩,⟨⟨Z141,(R (R Z1367 u11 11) u59 59),(R Z2591 u122 122),Z3694⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1560,(R u51 Z2824 51),Z3870⟩,⟨Z896,Z1834,(R Z3209 u122 122),Z3965⟩,⟨(R u85 Z1109 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3489,Z4057⟩⟩,⟨⟨Z284,(R u92 Z1435 92),(R u51 Z2651 51),Z3746⟩,⟨Z719,Z1588,Z2884,Z3902⟩,⟨Z932,(R u101 Z1892 101),(R Z3260 u128 128),Z3986⟩,⟨Z1189,(R u101 Z2304 101),Z3528,Z4078⟩⟩,⟨⟨Z400,(R u85 Z1481 85),Z2667,Z3786⟩,⟨Z780,(R Z1628 u28 28),(R u121 Z2936 121),Z3923⟩,⟨(R Z1011 u28 28),(R u101 Z1939 101),Z3327,(R Z4014 u62 62)⟩,⟨Z1221,(R u43 Z2400 43),Z3606,(R Z4109 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1229,(R u112 Z2416 112),Z3613⟩,⟨(R u1 Z414 1),Z1511,(R (R Z2696 u100 100) u115 115),Z3814⟩,⟨Z791,(R Z1656 u128 128),(R u121 Z3026 121),(R Z3928 u100 100)⟩,⟨(R u92 Z1029 92),(R u37 Z1961 37),Z3337,Z4019⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4164,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1310 u28 28) u58 58),Z2545,Z3658⟩,⟨Z539,Z1543,Z2793,Z3841⟩,⟨Z830,(R (R Z1760 u100 100) u106 106),(R Z3129 u62 62),(R Z3949 u100 100)⟩,⟨(R u21 Z1077 21),(R Z2032 u48 48),Z3434,Z4042⟩⟩,⟨⟨Z157,(R u92 Z1424 92),(R u51 Z2606 51),Z3712⟩,⟨(R Z642 u5 5),Z1566,Z2852,Z3881⟩,⟨Z903,(R Z1844 u44 44),Z3221,Z3975⟩,⟨(R u21 Z1131 21),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3508,(R Z4063 u62 62)⟩⟩,⟨⟨Z300,(R u92 Z1440 92),(R u51 Z2656 51),Z3754⟩,⟨Z734,Z1596,Z2904,Z3912⟩,⟨(R u51 Z945 51),(R u37 Z1907 37),Z3271,(R Z3993 u100 100)⟩,⟨Z1196,(R u112 Z2358 112),Z3568,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1242 57),(R u112 Z2466 112),Z3617⟩,⟨(R u42 Z466 42),(R Z1523 u62 62),(R u37 (R u21 Z2716 21) 37),Z3822⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3073 u44 44) u58 58) u59 59),Z3936⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),Z3352,Z4026⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1325 92),(R Z2562 u58 58),Z3666⟩,⟨Z555,Z1547,Z2802,Z3860⟩,⟨(R u21 (R u1 Z849 1) 21),(R u43 Z1774 43),(R u121 Z3144 121),Z3957⟩,⟨(R u21 Z1086 21),(R u112 Z2046 112),Z3449,Z4047⟩⟩,⟨⟨Z161,(R u92 Z1428 92),(R (R u51 Z2616 51) u59 59),Z3718⟩,⟨(R Z670 u69 69),Z1574,Z2862,Z3888⟩,⟨Z922,(R u37 Z1876 37),(R Z3232 u59 59),(R Z3979 u62 62)⟩,⟨(R u21 Z1144 21),(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3514,(R Z4067 u100 100)⟩⟩,⟨⟨Z332,(R u21 Z1449 21),Z2660,Z3763⟩,⟨Z761,Z1600,(R Z2910 u128 128),(R Z3916 u62 62)⟩,⟨(R Z985 u115 115),(R u37 Z1912 37),Z3317,Z4006⟩,⟨Z1201,(R u112 Z2370 112),Z3574,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1256,(R u112 Z2483 112),Z3632⟩,⟨(R u42 Z474 42),Z1532,(R u101 (R u85 Z2742 85) 101),Z3827⟩,⟨(R u112 Z812 112),Z1712,(R (R (R Z3077 u28 28) u44 44) u59 59),Z3940⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z3390,Z4031⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1364 u11 11) u28 28) u59 59),Z2568,Z3689⟩,⟨(R (R Z587 u11 11) u44 44),Z1557,Z2814,Z3864⟩,⟨(R u85 (R u65 Z875 65) 85),Z1822,(R (R Z3205 u122 122) u128 128),Z3962⟩,⟨(R u85 Z1106 85),(R Z2060 u100 100),Z3473,Z4051⟩⟩,⟨⟨Z172,(R u92 Z1432 92),(R u51 Z2648 51),Z3724⟩,⟨Z683,Z1585,Z2881,Z3899⟩,⟨Z927,(R u37 Z1885 37),(R Z3237 u59 59),Z3983⟩,⟨Z1182,(R u37 Z2278 37),Z3522,Z4075⟩⟩,⟨⟨Z344,(R u21 Z1461 21),Z2664,Z3782⟩,⟨Z775,Z1614,(R u57 Z2927 57),Z3920⟩,⟨Z993,(R u101 Z1935 101),Z3322,Z4011⟩,⟨Z1215,(R u43 Z2394 43),Z3579,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1288,(R (R u112 Z2487 112) u128 128),Z3652⟩,⟨(R u42 Z479 42),Z1538,Z2766,Z3832⟩,⟨(R u112 Z818 112),(R u42 Z1729 42),Z3105,Z3944⟩,⟨(R u85 Z1068 85),Z2011,Z3412,Z4035⟩⟩,⟨⟨Z149,Z1393,(R Z2592 u122 122),Z3696⟩,⟨(R (R Z591 u28 28) u44 44),Z1561,Z2830,Z3871⟩,⟨Z897,(R Z1839 u44 44),(R (R Z3210 u122 122) u128 128),Z3966⟩,⟨(R u85 Z1110 85),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3491,Z4059⟩⟩,⟨⟨Z288,(R u92 Z1436 92),(R u51 Z2652 51),Z3747⟩,⟨Z720,Z1589,Z2885,Z3903⟩,⟨Z936,(R u101 Z1895 101),(R Z3261 u128 128),Z3987⟩,⟨Z1190,Z2329,Z3559,(R Z4079 u100 100)⟩⟩,⟨⟨Z401,Z1496,Z2684,Z3789⟩,⟨Z782,(R Z1629 u28 28),(R u121 Z2938 121),Z3924⟩,⟨(R Z1013 u28 28),(R u101 Z1940 101),Z3328,Z4015⟩,⟨Z1222,(R u43 Z2401 43),Z3608,(R Z4110 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4143,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1230,(R u112 Z2417 112),Z3614⟩,⟨(R (R Z429 u11 11) u41 41),Z1512,(R (R Z2698 u100 100) u115 115),Z3816⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R u121 Z3029 121),Z3932⟩,⟨Z1038,(R u37 Z1969 37),Z3339,Z4020⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4165 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1311 u28 28) u58 58),Z2551,Z3661⟩,⟨Z543,Z1544,Z2794,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u121 Z3132 121),Z3953⟩,⟨(R u21 Z1080 21),(R Z2033 u48 48),Z3436,Z4044⟩⟩,⟨⟨Z158,(R u92 Z1425 92),(R u51 Z2610 51),Z3713⟩,⟨Z645,Z1570,(R Z2855 u115 115),Z3882⟩,⟨Z906,(R u37 Z1873 37),Z3225,Z3976⟩,⟨(R u21 Z1133 21),(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3509,Z4064⟩⟩,⟨⟨(R Z323 u5 5),(R u92 Z1441 92),(R u51 Z2657 51),Z3755⟩,⟨(R Z745 u11 11),Z1597,(R Z2906 u128 128),Z3913⟩,⟨(R u51 Z946 51),(R u37 Z1908 37),Z3273,(R Z3994 u100 100)⟩,⟨Z1197,(R u112 Z2359 112),Z3569,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1245 57),(R u112 Z2472 112),Z3618⟩,⟨(R u42 Z469 42),(R Z1524 u62 62),(R u37 (R u21 Z2719 21) 37),Z3823⟩,⟨Z805,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3074 u28 28) u58 58) u59 59),Z3937⟩,⟨(R u21 Z1052 21),Z1983,Z3353,Z4028⟩⟩,⟨⟨(R u65 Z71 65),(R Z1339 u122 122),(R Z2563 u58 58),Z3668⟩,⟨(R Z562 u107 107),Z1553,Z2806,Z3861⟩,⟨(R u85 (R u65 Z862 65) 85),(R u51 (R u43 Z1782 43) 51),(R u121 Z3150 121),Z3958⟩,⟨Z1102,(R u112 Z2051 112),Z3454,(R Z4048 u62 62)⟩⟩,⟨⟨Z162,(R u92 Z1429 92),(R (R u51 Z2618 51) u59 59),Z3719⟩,⟨Z671,Z1577,Z2863,Z3895⟩,⟨Z923,(R u37 Z1878 37),(R Z3233 u59 59),Z3980⟩,⟨(R u85 Z1169 85),(R u112 Z2268 112),Z3515,Z4071⟩⟩,⟨⟨Z334,(R u21 Z1452 21),Z2661,Z3775⟩,⟨Z772,Z1606,(R Z2911 u128 128),Z3917⟩,⟨Z989,(R u37 Z1913 37),Z3318,Z4007⟩,⟨Z1202,(R u112 Z2371 112),Z3575,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1265 121),(R (R u112 Z2484 112) u128 128),Z3635⟩,⟨(R u42 Z475 42),Z1533,(R u101 (R u85 Z2745 85) 101),Z3828⟩,⟨(R u112 Z813 112),(R u42 Z1723 42),(R u92 Z3087 92),Z3941⟩,⟨(R u85 Z1060 85),(R u101 Z1999 101),Z3399,(R Z4032 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2588 u122 122),Z3690⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1558,Z2815,Z3866⟩,⟨Z883,Z1828,(R (R Z3206 u122 122) u128 128),Z3963⟩,⟨(R u85 Z1107 85),(R (R Z2112 u106 106) u107 107),Z3475,Z4052⟩⟩,⟨⟨Z181,(R u92 Z1433 92),(R u51 Z2649 51),Z3742⟩,⟨Z687,Z1586,Z2882,Z3900⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R Z3258 u128 128),Z3984⟩,⟨Z1187,(R u37 Z2284 37),Z3524,Z4076⟩⟩,⟨⟨Z346,(R u21 Z1462 21),Z2665,Z3783⟩,⟨Z777,Z1621,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3921⟩,⟨Z995,(R u101 Z1936 101),Z3323,Z4012⟩,⟨Z1216,(R u43 Z2395 43),Z3598,(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1294,Z2488,Z3653⟩,⟨Z480,Z1539,(R Z2777 u62 62),Z3833⟩,⟨(R u112 Z819 112),(R u42 Z1730 42),(R u57 Z3117 57),Z3945⟩,⟨(R u85 Z1073 85),Z2017,Z3413,Z4036⟩⟩,⟨⟨Z150,(R u92 Z1421 92),(R Z2593 u122 122),Z3707⟩,⟨Z600,Z1562,Z2840,Z3872⟩,⟨Z898,(R Z1840 u44 44),Z3211,Z3967⟩,⟨(R u85 Z1111 85),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3493,Z4060⟩⟩,⟨⟨Z290,(R u92 Z1437 92),(R u51 Z2653 51),Z3749⟩,⟨Z722,Z1591,Z2886,Z3905⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),(R Z3262 u128 128),Z3988⟩,⟨Z1193,(R u42 Z2336 42),Z3560,(R Z4080 u100 100)⟩⟩,⟨⟨Z403,Z1500,Z2686,Z3791⟩,⟨Z783,(R Z1631 u28 28),(R u121 Z2939 121),Z3925⟩,⟨(R Z1014 u28 28),Z1957,Z3331,Z4016⟩,⟨Z1225,(R Z2406 u48 48),Z3609,(R Z4111 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4144,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1235,(R u112 Z2418 112),Z3615⟩,⟨Z459,Z1514,Z2700,Z3817⟩,⟨(R Z799 u48 48),(R u37 (R u1 Z1672 1) 37),(R u121 Z3038 121),Z3934⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),Z3341,Z4021⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4166,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1312 u28 28) u58 58),Z2557,Z3663⟩,⟨Z544,Z1545,Z2796,Z3858⟩,⟨(R u21 (R u1 Z842 1) 21),(R u43 Z1770 43),(R u121 Z3137 121),Z3955⟩,⟨(R u21 Z1081 21),(R Z2035 u48 48),Z3437,Z4045⟩⟩,⟨⟨Z159,(R u92 Z1426 92),(R u51 Z2613 51),Z3715⟩,⟨Z647,Z1571,(R Z2858 u115 115),Z3883⟩,⟨Z908,(R u37 Z1874 37),Z3227,Z3977⟩,⟨(R u21 Z1140 21),(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3510,Z4065⟩⟩,⟨⟨(R Z326 u5 5),(R u92 Z1444 92),Z2658,Z3756⟩,⟨(R Z747 u11 11),Z1598,(R Z2907 u128 128),Z3914⟩,⟨(R u51 Z954 51),(R u37 Z1910 37),Z3282,Z4001⟩,⟨Z1199,Z2365,Z3570,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4154,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1248 57),(R u112 Z2474 112),Z3619⟩,⟨Z471,Z1527,(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨(R u112 Z807 112),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),(R Z3938 u62 62)⟩,⟨(R u21 Z1053 21),(R u101 Z1986 101),Z3359,Z4029⟩⟩,⟨⟨Z88,Z1341,(R Z2565 u58 58),Z3670⟩,⟨Z565,Z1554,(R u51 Z2811 51),Z3862⟩,⟨(R u85 (R u65 Z868 65) 85),(R u51 (R u43 Z1785 43) 51),Z3194,(R Z3959 u62 62)⟩,⟨(R u85 Z1104 85),(R u112 Z2052 112),Z3463,Z4049⟩⟩,⟨⟨Z163,(R u92 Z1430 92),(R (R u51 Z2619 51) u59 59),Z3721⟩,⟨Z678,Z1582,Z2868,Z3897⟩,⟨Z924,(R u37 Z1879 37),(R Z3234 u59 59),Z3981⟩,⟨(R u85 Z1170 85),(R (R (R Z2273 u100 100) u106 106) u107 107),Z3517,Z4073⟩⟩,⟨⟨Z335,(R u21 Z1455 21),Z2662,Z3776⟩,⟨Z773,Z1609,(R u57 Z2923 57),Z3918⟩,⟨Z990,(R u101 Z1932 101),Z3319,Z4009⟩,⟨Z1213,Z2375,Z3577,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4158 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1274 121),(R (R u112 Z2485 112) u128 128),Z3637⟩,⟨(R u42 Z477 42),Z1536,(R u101 (R u85 Z2746 85) 101),Z3829⟩,⟨Z815,(R u42 Z1726 42),(R u92 Z3098 92),Z3942⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),Z3403,Z4033⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1366 u11 11) u28 28) u59 59),(R Z2589 u122 122),Z3692⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1559,(R u51 Z2823 51),Z3868⟩,⟨Z894,Z1831,(R (R Z3207 u122 122) u128 128),Z3964⟩,⟨(R u85 Z1108 85),(R u42 Z2135 42),Z3488,(R Z4053 u100 100)⟩⟩,⟨⟨Z262,(R u92 Z1434 92),(R u51 Z2650 51),Z3745⟩,⟨Z697,Z1587,Z2883,Z3901⟩,⟨Z930,(R u101 Z1889 101),(R Z3259 u128 128),Z3985⟩,⟨Z1188,(R u37 Z2290 37),Z3525,(R Z4077 u62 62)⟩⟩,⟨⟨Z377,(R u85 Z1475 85),Z2666,Z3784⟩,⟨Z778,(R Z1627 u28 28),(R u121 Z2935 121),Z3922⟩,⟨Z1001,(R u101 Z1937 101),Z3325,(R Z4013 u62 62)⟩,⟨Z1219,(R u43 Z2399 43),Z3602,(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1296,(R u57 (R u51 Z2490 51) 57),Z3654⟩,⟨Z496,Z1541,(R Z2778 u62 62),Z3835⟩,⟨(R u112 Z821 112),(R u42 Z1732 42),(R u57 Z3118 57),Z3946⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2023,Z3432,Z4037⟩⟩,⟨⟨Z151,(R u92 Z1422 92),(R u51 Z2598 51),Z3708⟩,⟨(R u92 Z601 92),Z1563,Z2841,Z3875⟩,⟨Z899,(R Z1842 u44 44),Z3214,(R Z3969 u100 100)⟩,⟨Z1129,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3495,Z4061⟩⟩,⟨⟨Z291,(R u92 Z1438 92),(R u51 Z2654 51),Z3750⟩,⟨Z723,Z1592,Z2888,(R Z3906 u100 100)⟩,⟨(R u51 Z943 51),Z1905,Z3263,Z3990⟩,⟨Z1194,(R u42 Z2347 42),Z3563,Z4087⟩⟩,⟨⟨Z404,Z1501,Z2688,Z3810⟩,⟨Z788,(R Z1632 u28 28),(R u121 Z2941 121),Z3926⟩,⟨(R Z1015 u28 28),(R u37 Z1959 37),Z3333,Z4017⟩,⟨Z1226,(R u112 Z2411 112),Z3610,(R (R Z4112 u62 62) u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
