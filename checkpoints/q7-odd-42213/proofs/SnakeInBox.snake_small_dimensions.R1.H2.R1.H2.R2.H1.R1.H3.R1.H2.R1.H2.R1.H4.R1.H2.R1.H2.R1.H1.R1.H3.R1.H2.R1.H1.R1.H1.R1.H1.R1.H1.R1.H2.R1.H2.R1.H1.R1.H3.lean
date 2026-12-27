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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771762704) (lf 57349) (lf 57349)) (lf 101716705222793) (lf 1630403) (lf 811059)) (node (node (lf 112710479093893) (lf 1925283) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 16040714439) (lf 70927023808577)) (node (node (lf 50029859676187) (lf 17047249022) (lf 50029859676187) (lf 50029859676187)) (lf 9076653869361651925142) (lf 12913288357382577569822) (lf 3326251)) (node (lf 864779649745649808) (lf 35738356244535) (lf 16712016101) (lf 3342687))) (node (node (node (lf 1089541) (lf 876568) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 15638143173) (lf 206716776947816)) (node (node (lf 82209907429028706310520840) (lf 15771959336) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607917) (lf 16174948557) (lf 3547567)) (node (node (lf 51131384569877) (lf 16913399920) (lf 51131384569877) (lf 51131384569877)) (lf 1116994424628740264) (lf 122060556402848) (lf 3211583)) (node (lf 55528894341157) (lf 96114251527134608856825886) (lf 2056427) (lf 3342701))) (node (node (node (lf 13221798021) (lf 15771861020) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 1925325) (lf 17114833147)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 22952001606) (lf 3375385)) (node (lf 10551960982613844549658) (lf 16845856923) (lf 130307766132901) (lf 3162443)) (node (lf 30239724216359) (lf 140200551768223) (lf 7584210991) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 16912728094) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 15906480325) (lf 69827243663455)) (node (node (lf 99516339626131) (lf 136352327729216) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 6241755165) (lf 3309861)) (node (lf 35736342749209) (lf 103916399665309) (lf 1612349146718060582) (lf 3539285)) (node (lf 22542605918217) (lf 106115691421873) (lf 111225898279995991999184976) (lf 3441023)))) (node (node (node (node (lf 155655) (lf 139647641436176) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 6778626117) (lf 2023635)) (node (node (lf 9961593105863934074886) (lf 16644333688) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446953) (lf 1712209) (lf 3162371)) (node (node (lf 120407194837147) (lf 136354743648356) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 14966972575) (lf 3375413)) (node (lf 417827) (lf 35738356211743) (lf 136905372803241) (lf 3457381))) (node (node (node (lf 4630618117) (lf 2064408) (lf 4630618117) (lf 4630618117)) (lf 1925307) (lf 972891882010476680) (lf 136905775456441)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607889) (lf 16174948497) (lf 3227913)) (node (node (lf 85837127663781805736280076) (lf 17047715966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4094124083) (lf 1859683) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 106115691372719) (lf 13429734148749316948012) (lf 3342703))) (node (node (node (lf 4764803079) (lf 139648446742556) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 1053962173398220994) (lf 17114816699)) (node (node (lf 1677893651) (lf 12214689846) (lf 1677893651) (lf 1677893651)) (lf 12282388627) (lf 8255152219) (lf 3490073)) (node (lf 122606352326807) (lf 35738222026781) (lf 1044961022799544484) (lf 3293515)) (node (lf 2751782919) (lf 70922862583869) (lf 110621361578709332567638062) (lf 3473785))) (node (node (node (lf 9731907719) (lf 12080021539) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 15906480269) (lf 14093889002893577404478)) (node (node (lf 100615985488007) (lf 15302418532) (lf 100615985488007) (lf 100615985488007)) (lf 846776247694688404) (lf 139103053766813) (lf 3309863)) (node (lf 35736342732817) (lf 106115557138589) (lf 8121032805) (lf 3473751)) (node (lf 26940786647049) (lf 106115288670369) (lf 111225898279995991730552880) (lf 9663873040)))) (node (node (node (node (lf 1335429) (lf 1335320) (lf 1335429) (lf 1335429)) (lf 483373) (lf 15369609413) (lf 2056371)) (node (node (lf 96217938927759) (lf 17046986878) (lf 96217938927759) (lf 96217938927759)) (lf 97318524493969) (lf 1712335) (lf 3252619)) (node (node (lf 981886983952629915) (lf 16108052592) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184567) (lf 1144036915530023070) (lf 3522869)) (node (lf 1466531) (lf 69823350956063) (lf 1925227) (lf 3408231))) (node (node (node (lf 10000343173) (lf 10940022812) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 647245) (lf 136905708208312)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 186923151294484) (lf 3326223)) (node (lf 103914654638221) (lf 8254906427) (lf 57731139264549) (lf 3473729)) (node (lf 125906229469349) (lf 140200686117039) (lf 132507057823917) (lf 3457393))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 7315529805) (lf 139105000063196)) (node (node (lf 29139004497941) (lf 16912924726) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 14967087323) (lf 3440925)) (node (lf 8191210140627843104918) (lf 35738221912093) (lf 7449944135) (lf 3244369)) (node (lf 100617059377319) (lf 70922862469153) (lf 140203773255855) (lf 3219847))) (node (node (node (lf 11342585993) (lf 12885426211) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 7449747535) (lf 140204310388927)) (node (node (lf 1261025489527668744) (lf 1925315) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463505458) (lf 139103053652125) (lf 3457321)) (node (lf 88521357631633) (lf 139101174472861) (lf 8121032745) (lf 3244381)) (node (lf 10920940892388331913224) (lf 869299194305052832) (lf 1085498367919587536) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 12885426200) (lf 1597575) (lf 1597575)) (lf 876603) (lf 647239) (lf 16712130743)) (node (node (lf 113811198828687) (lf 11274838056) (lf 113811198828687) (lf 113811198828687)) (lf 106114751766697) (lf 14027448465) (lf 3350935)) (node (node (lf 51131384569883) (lf 2064619) (lf 51131384569883) (lf 51131384569883)) (lf 136901614280873) (lf 14966988961) (lf 3506487)) (node (lf 55528357437477) (lf 34638307647519) (lf 1007723) (lf 3539303))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (lf 7315234829) (lf 876623) (lf 8523833435)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 22952001606) (lf 3391763)) (node (lf 8117414157133615890572) (lf 12685107355) (lf 13134568226422340206660) (lf 3178821)) (node (lf 6641602578041397330052) (lf 140200551866527) (lf 139104127590573) (lf 3391859))) (node (node (node (lf 1122313) (lf 10604077086) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 7315628109) (lf 139104060407996)) (node (node (lf 1946329093) (lf 125357211287616) (lf 1946329093) (lf 1946329093)) (lf 1387137825643986964) (lf 16846119067) (lf 3178789)) (node (lf 1318945) (lf 11658617006051033448476) (lf 7449665575) (lf 3391829)) (node (lf 783718705347707014) (lf 96718788228421268288176160) (lf 1974385) (lf 3416479))) (node (node (node (lf 86321394720901) (lf 15301640227) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 7449731087) (lf 1148555359906676926)) (node (node (lf 1261025489527668744) (lf 16644595832) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015642742935) (lf 6376087583) (lf 3195179)) (node (lf 12953329823) (lf 139100905906333) (lf 66528037642281) (lf 3162463)) (node (lf 128104984289447) (lf 565315) (lf 1085498367650955440) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 131951059927056) (lf 155653) (lf 155653)) (lf 6789194545579406164104) (lf 1728707) (lf 203417839222834)) (node (node (lf 918828891648401540) (lf 16107044899) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 16040845519) (lf 70927023743041)) (node (node (lf 10404369013426501156891) (lf 15301697636) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9076626847213796245654) (lf 17114587355) (lf 3391789)) (node (lf 1335331) (lf 35738356244511) (lf 136904835899561) (lf 3514795))) (node (node (node (lf 1409359877) (lf 1925144) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 15638143185) (lf 25233981561)) (node (node (lf 82209907429036952849072140) (lf 131952670539816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751733905) (lf 1974481) (lf 3383707)) (node (node (lf 51131384569869) (lf 139654083887216) (lf 51131384569869) (lf 51131384569869)) (lf 1116998273120780456) (lf 122060556337312) (lf 3244351)) (node (lf 55528894275589) (lf 106115691405495) (lf 1941613) (lf 3244399))) (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 1794255) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 2040025) (lf 3408153)) (node (lf 10551960982613844549646) (lf 9224227824150620029082) (lf 130307497435301) (lf 3195211)) (node (lf 3154452519) (lf 7084410014100092207262) (lf 69826572574799) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 139648580960286) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 13758931085) (lf 69827243532351)) (node (node (lf 99516339626117) (lf 16913006656) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163571364) (lf 1567303803656044572) (lf 3326245)) (node (lf 35736342749201) (lf 139100906021045) (lf 1612349146315407398) (lf 3359063)) (node (lf 57727112241189) (lf 106115691389105) (lf 111225898279995991999184944) (lf 3506559)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469212184) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 5167947781) (lf 2023603)) (node (node (lf 9961593105864873598982) (lf 2064419) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695639569) (lf 62127843434513) (lf 3187075)) (node (node (lf 102814874558611) (lf 16913301604) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 17114587295) (lf 3391797)) (node (lf 811043) (lf 69823350956087) (lf 16175145129) (lf 3506533))) (node (node (node (lf 2483200005) (lf 17046683672) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 1044949476048404616) (lf 136905775325369)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 119860928987282) (lf 3326217)) (node (lf 85837127663781805736230924) (lf 4094124059) (lf 827491) (lf 3375425)) (node (lf 99517413531813) (lf 106115691372703) (lf 13429720636300764741676) (lf 3375473))) (node (node (node (lf 4765048839) (lf 10603487262) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 1679437) (lf 16846119099)) (node (node (lf 29139004465171) (lf 15772074038) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 6241869851) (lf 3522841)) (node (lf 105014032031887) (lf 33539064504349) (lf 1062975421309026468) (lf 3342667)) (node (lf 3691372583) (lf 35738356162593) (lf 140203907735759) (lf 3506553))) (node (node (node (lf 11342520455) (lf 12080930868) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 8707854109071898083468) (lf 14093889002893577273406)) (node (node (lf 86871553228934) (lf 876611) (lf 86871553228934) (lf 86871553228934)) (lf 846777897163456660) (lf 16980353229) (lf 3375401)) (node (lf 35736342700049) (lf 139101174472885) (lf 7047258153) (lf 3490135)) (node (lf 10920940892388331929636) (lf 7121298999747529801888) (lf 111225898279994892218925104) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 11274616856) (lf 1597573) (lf 1597573)) (lf 876589) (lf 15369543813) (lf 1859763)) (node (node (lf 113810124972175) (lf 98967321215016) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 16174948559) (lf 3260675)) (node (node (lf 981886983818403986) (lf 16643981419) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297257) (lf 14967087321) (lf 3359031)) (node (lf 1859747) (lf 34638576148511) (lf 893035) (lf 3424615))) (node (node (node (lf 11074084997) (lf 92369446043676) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 745549) (lf 1121531562716496056)) (node (node (lf 3422724115) (lf 125356405981236) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 22817767444) (lf 3457297)) (node (lf 6936696433977169445004) (lf 3959840795) (lf 55531981545509) (lf 3506497)) (node (lf 125905424130181) (lf 140200686117023) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 6241755205) (lf 139105000063164)) (node (node (lf 1946361877) (lf 139650191573046) (lf 1946361877) (lf 1946361877)) (lf 33538661720085) (lf 14832853147) (lf 3522845)) (node (lf 8191210140627843104910) (lf 33538661785629) (lf 7047012391) (lf 3293521)) (node (lf 96218610196615) (lf 11806208975238779502624) (lf 1144046262788374702) (lf 3277179))) (node (node (node (lf 15944059559941) (lf 12886237248) (lf 15944059559941) (lf 15944059559941)) (lf 35737416622121) (lf 6375989319) (lf 1148555360443678942)) (node (node (lf 153933775577108) (lf 16107044931) (lf 153933775577108) (lf 153933775577108)) (lf 170427993702438) (lf 1135028616763637916) (lf 3506473)) (node (lf 106113677910173) (lf 103915996946589) (lf 66528037642341) (lf 3277149)) (node (lf 97318121824421) (lf 869299194036617376) (lf 1085498367919587504) (lf 92368640737296)))) (node (node (node (node (lf 1335443) (lf 548888) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 581639) (lf 17114783927)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 1712333) (lf 3416479)) (node (node (lf 33537319477269) (lf 17046683755) (lf 33537319477269) (lf 33537319477269)) (lf 136902151184553) (lf 14832836769) (lf 3522871)) (node (lf 29139809902597) (lf 69823216672815) (lf 1941739) (lf 3178861))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 876635) (lf 8523833403)) (node (node (lf 14161191059) (lf 136351522422836) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 22952001606) (lf 3490067)) (node (lf 1302559) (lf 12819325083) (lf 13134568226422340206628) (lf 3227973)) (node (lf 8412490009117514285188) (lf 105015642808479) (lf 8855504637150434525356) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 15771877406) (lf 13745036271623) (lf 13745036271623)) (lf 11879702695) (lf 14832771277) (lf 2089087)) (node (node (lf 3557007381) (lf 12885778496) (lf 3557007381) (lf 3557007381)) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3195173)) (node (lf 18144022470681) (lf 106115557187765) (lf 1612349146718289990) (lf 3424597)) (node (lf 819750800901554310) (lf 11806492703664705503264) (lf 62129856946225) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 15302156388) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 14966989007) (lf 1148553160883421374)) (node (node (lf 1269787) (lf 2064451) (lf 1269787) (lf 1269787)) (lf 135801968320663) (lf 8523604047) (lf 3244331)) (node (lf 10805813393) (lf 7084401006900703232156) (lf 136905372803301) (lf 3211615)) (node (lf 101716705222821) (lf 581699) (lf 1085497268139327664) (lf 9664225296))))) (node (node (node (node (node (lf 286725) (lf 136349106503696) (lf 286725) (lf 286725)) (lf 8560118009301034123428) (lf 1859779) (lf 2056439)) (node (node (lf 918828892453707908) (lf 16107462768) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446957) (lf 16040714383) (lf 70926621089857)) (node (node (lf 87421711769747) (lf 15772450916) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651826838) (lf 14967070879) (lf 3277107)) (node (lf 303139) (lf 69823350956091) (lf 15638241449) (lf 3375461))) (node (node (node (lf 2483101701) (lf 16107044888) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 14564335753) (lf 25233924200)) (node (node (lf 82209907429036952849055752) (lf 136350717116456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607913) (lf 1712273) (lf 3178761)) (node (node (lf 85835946946058649289785356) (lf 16913465464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1116998273120764072) (lf 122060287901856) (lf 3277119)) (node (lf 88253503491431971867082756) (lf 106115691405471) (lf 62129722662989) (lf 3260783))) (node (node (node (lf 1006706695) (lf 136349911810076) (lf 1006706695) (lf 1006706695)) (lf 11611185293) (lf 1925327) (lf 16980598971)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 1794139) (lf 3424537)) (node (lf 88521357615255) (lf 1548349) (lf 1062977070778040516) (lf 3244363)) (node (lf 30239321546759) (lf 1581121) (lf 69826572574767) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 11274616867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745419407) (lf 15906611405) (lf 69826438225983)) (node (node (lf 85771907383428) (lf 139650862661696) (lf 85771907383428) (lf 85771907383428)) (lf 846777897163571348) (lf 16980353243) (lf 3227943)) (node (lf 18143888220177) (lf 139100906021021) (lf 1908841) (lf 3408215)) (node (lf 26940786663433) (lf 106115557171377) (lf 111225344864161882050265136) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 10603446296) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 6778560517) (lf 2056419)) (node (node (lf 87420906365063) (lf 2064547) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 1513271052884099148) (lf 3195139)) (node (node (lf 102815008776339) (lf 139653278580836) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 140202699612319) (lf 3473717)) (node (lf 1351843) (lf 35738356146207) (lf 16712016041) (lf 3539301))) (node (node (node (lf 4630683653) (lf 86871887822876) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 1044953874766020744) (lf 136905708339416)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 6241689621) (lf 3211535)) (node (lf 121506840682651) (lf 4228341811) (lf 1053967672365564066) (lf 3408193)) (node (lf 125905692598437) (lf 140200686117047) (lf 139104396091621) (lf 3408241))) (node (node (node (lf 10134560903) (lf 92369580261406) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 5436448837) (lf 139105067049149)) (node (node (lf 1946329107) (lf 131953610063926) (lf 1946329107) (lf 1946329107)) (lf 1482805) (lf 8255168603) (lf 3195163)) (node (lf 105014031999119) (lf 35738221977645) (lf 1062977070777794724) (lf 3178833)) (node (lf 3691307015) (lf 70922862583841) (lf 140203907735727) (lf 3539321))) (node (node (node (lf 9731907717) (lf 12214255651) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 5436465223) (lf 14093889002892771967038)) (node (node (lf 100065692762246) (lf 1925187) (lf 100065692762246) (lf 100065692762246)) (lf 1499191) (lf 14832738461) (lf 3408169)) (node (lf 10625473221738958618640) (lf 106115557073053) (lf 8121098345) (lf 3539287)) (node (lf 10920940888539839889416) (lf 869299194305118384) (lf 132507057856721) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 12080021528) (lf 1204359) (lf 1204359)) (lf 876591) (lf 1026932878448541828) (lf 1126035161941164210)) (node (node (lf 96217938911367) (lf 100066832859176) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783057) (lf 14027448465) (lf 3293443)) (node (node (lf 981886983952621714) (lf 16644923512) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703145) (lf 14967087265) (lf 3408183)) (node (lf 1351717) (lf 69823216705591) (lf 909419) (lf 3457383))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 876621) (lf 136904768684216)) (node (node (lf 1234013787435204627) (lf 12080472116) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 3691421747) (lf 22817570836) (lf 3522833)) (node (lf 8117414157133615939732) (lf 12819341499) (lf 57731139018789) (lf 3522881)) (node (lf 125906229502117) (lf 105015911309471) (lf 139104396091565) (lf 3539313))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 7315497029) (lf 139104999932092)) (node (node (lf 1677893637) (lf 12885450816) (lf 1677893637) (lf 1677893637)) (lf 1387141674136125476) (lf 14967070931) (lf 3522847)) (node (lf 8191210140627843072142) (lf 11658630518499585720348) (lf 7449894983) (lf 3342673)) (node (lf 100616656707719) (lf 11806492703664705601584) (lf 1080995317913600174) (lf 3309947))) (node (node (node (lf 24740957921293) (lf 1597475) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 7449731143) (lf 1148555360443678910)) (node (node (lf 153933305774088) (lf 16107724912) (lf 153933305774088) (lf 153933305774088)) (lf 170428463505446) (lf 1826911) (lf 3522857)) (node (lf 10805829789) (lf 139100905971885) (lf 62129454227497) (lf 3293533)) (node (lf 101716705222823) (lf 869298094524989600) (lf 8892402629997261095088) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 1597464) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 113263053914246) (lf 2039929)) (node (node (lf 26939175837705) (lf 125355600674856) (lf 26939175837705) (lf 26939175837705)) (lf 132503030833321) (lf 16174948557) (lf 3449251)) (node (node (lf 51129505521685) (lf 17047576702) (lf 51129505521685) (lf 51129505521685)) (lf 864792845495992488) (lf 122060556402896) (lf 3178813)) (node (lf 55528894308389) (lf 69823216672799) (lf 1958123) (lf 3244397))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 12175328519692063703106) (lf 8255135803)) (node (node (lf 10403111059) (lf 16912908340) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 2801758) (lf 3522835)) (node (lf 52231030448159) (lf 16845889723) (lf 13134550210374361710628) (lf 3260741)) (node (lf 8412526040113556504708) (lf 140200551833775) (lf 1957999) (lf 3539315))) (node (node (node (lf 22541666164743) (lf 131951999451166) (lf 22541666164743) (lf 22541666164743)) (lf 12819243183) (lf 15906513101) (lf 70927023824991)) (node (node (lf 3556941829) (lf 15772155968) (lf 3556941829) (lf 3556941829)) (lf 103916265447603) (lf 1810525) (lf 3227941)) (node (lf 35736342749213) (lf 106115557187741) (lf 1612349146718289958) (lf 3473749)) (node (lf 1384489) (lf 11806492703664571285536) (lf 62129856913457) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605737) (lf 16040730831) (lf 9408965512754617893054)) (node (node (lf 17044376608787) (lf 2064579) (lf 17044376608787) (lf 17044376608787)) (lf 7010591510958326464662) (lf 6375989279) (lf 3260715)) (node (lf 12953329821) (lf 9298023808194401632412) (lf 16175145189) (lf 3277151)) (node (lf 128104984289445) (lf 811075) (lf 1007715) (lf 13087408144))))) (node (node (node (node (node (lf 548869) (lf 16912613392) (lf 548869) (lf 548869)) (lf 8560081976655523119240) (lf 1613893) (lf 2023651)) (node (node (lf 43432789811215) (lf 16643981347) (lf 43432789811215) (lf 43432789811215)) (lf 35737416572945) (lf 8781650092566125265038) (lf 1729453183866896448)) (node (node (lf 102815008792731) (lf 131956697071716) (lf 102815008792731) (lf 102815008792731)) (lf 9076653868811560468630) (lf 17114587343) (lf 3309875)) (node (lf 319523) (lf 35738356211759) (lf 16712081641) (lf 3391845))) (node (node (node (lf 4630585349) (lf 16643981336) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 1044953874766020804) (lf 206716776947816)) (node (node (lf 6493974569610265067656) (lf 16912810024) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 16174948497) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 139654620758136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228358203) (lf 120960776274080) (lf 3326271)) (node (lf 88255274378863047984037892) (lf 140200686117051) (lf 62129722662957) (lf 3285391))) (node (node (node (lf 2617319431) (lf 16912711708) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 1925339) (lf 17114816731)) (node (node (lf 29138736029715) (lf 125356540198966) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 6376104027) (lf 3473689)) (node (lf 105014166282395) (lf 35738222026805) (lf 1062977070778040484) (lf 3260747)) (node (lf 3691323431) (lf 35738356260897) (lf 8523735119) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 11275624488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 14832738445) (lf 14093889002893577404510)) (node (node (lf 100615985488019) (lf 15301640259) (lf 100615985488019) (lf 100615985488019)) (lf 828761849185206420) (lf 14832853149) (lf 3260711)) (node (lf 35736342732825) (lf 106115557138605) (lf 7584161893) (lf 3424599)) (node (lf 57727649128487) (lf 106115557171361) (lf 111225898279995991998988336) (lf 3211649)))) (node (node (node (node (lf 1204357) (lf 286744) (lf 1204357) (lf 1204357)) (lf 385069) (lf 11953940561512599404548) (lf 2056403)) (node (node (lf 96216999387271) (lf 17046683683) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 1513254010252525584) (lf 3227907)) (node (node (lf 981871590655615122) (lf 16107044971) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 140202699514015) (lf 3506485)) (node (lf 1368227) (lf 69823350956079) (lf 1117024664621449384) (lf 3359079))) (node (node (node (lf 4630814725) (lf 10469269532) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 1044953874766004360) (lf 136905708339384)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 22817767492) (lf 3244303)) (node (lf 86322065875085) (lf 4228341787) (lf 1876069) (lf 3440961)) (node (lf 99517145063557) (lf 106115691307167) (lf 132507057823949) (lf 3441009))) (node (node (node (lf 11208302727) (lf 98966650126366) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 6241787981) (lf 139104127525053)) (node (node (lf 3556941843) (lf 136351656640566) (lf 3556941843) (lf 3556941843)) (lf 33538661834789) (lf 6376087579) (lf 3326235)) (node (lf 8191075032088930599054) (lf 35738221977629) (lf 7047241767) (lf 3211601)) (node (lf 88858040197222780681601030) (lf 35738221944865) (lf 132507191861423) (lf 3187075))) (node (node (node (lf 11342520453) (lf 12215148598) (lf 11342520453) (lf 11342520453)) (lf 8781505959783715618958) (lf 6376005711) (lf 14093884496544365527102)) (node (node (lf 18143619751945) (lf 1597547) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973036711974) (lf 16980353181) (lf 3424553)) (node (lf 10625612834976808796184) (lf 139101174472877) (lf 7584161833) (lf 3178845)) (node (lf 10920940892388331929608) (lf 869299194305118368) (lf 132506789224625) (lf 9663963152)))) (node (node (node (node (lf 1335431) (lf 12214255640) (lf 1335431) (lf 1335431)) (lf 483363) (lf 1630279) (lf 17114800375)) (node (node (lf 113810124955783) (lf 105564391079976) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607919) (lf 16174948559) (lf 3326211)) (node (node (lf 1286173) (lf 2064491) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 14967054497) (lf 3473719)) (node (lf 29140078370853) (lf 69823216705567) (lf 876643) (lf 3506535))) (node (node (node (lf 10000375941) (lf 100066027552796) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 745551) (lf 2056315)) (node (node (lf 10134659219) (lf 15772057652) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 186923151294484) (lf 3358995)) (node (lf 8117414155484147122316) (lf 12685107379) (lf 59930162274341) (lf 3547567)) (node (lf 125906229436549) (lf 140200551866551) (lf 139104127590605) (lf 3359091))) (node (node (node (lf 13355901063) (lf 125354929586206) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 5167947789) (lf 1139548160517701820)) (node (node (lf 3556974613) (lf 13087801408) (lf 3556974613) (lf 3556974613)) (lf 1387141674136125460) (lf 14967070875) (lf 3326241)) (node (lf 8191210140077751713934) (lf 11658630518499585654812) (lf 6644359207) (lf 3375445)) (node (lf 100617059360903) (lf 11806492703664705601568) (lf 1144045712696787118) (lf 3342715))) (node (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 7449862223) (lf 1148555360443547838)) (node (node (lf 153933775577096) (lf 16643981379) (lf 153933775577096) (lf 153933775577096)) (lf 1396149973036711974) (lf 8523604059) (lf 3162411)) (node (lf 10805829777) (lf 139100905971869) (lf 66527500738601) (lf 3342685)) (node (lf 97318121824393) (lf 1597507) (lf 1085498367919390896) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 15301640216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 14027366537) (lf 206716776947816)) (node (node (lf 44531361882121) (lf 11275165736) (lf 44531361882121) (lf 44531361882121)) (lf 106114751766673) (lf 14027432081) (lf 3514795)) (node (node (lf 51131384602653) (lf 136355548954736) (lf 51131384602653) (lf 51131384602653)) (lf 1116998273120780468) (lf 999920078052524192) (lf 3277117)) (node (lf 55528088969221) (lf 69823216607263) (lf 1925347) (lf 3309933))) (node (node (node (lf 13221666949) (lf 10469859356) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 1695949) (lf 13946306040904549089338)) (node (node (lf 14161207443) (lf 139650057355316) (lf 14161207443) (lf 14161207443)) (lf 92484965266054652776169490) (lf 2801734) (lf 3178773)) (node (lf 10551816850933027127310) (lf 12550824091) (lf 13134568226422339960868) (lf 3342661)) (node (lf 1368103) (lf 140200551833759) (lf 8523751535) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 136350046027806) (lf 13745036271621) (lf 13745036271621)) (lf 11879702671) (lf 14832738501) (lf 70927023595583)) (node (node (lf 83417800140907063963435012) (lf 131954281152576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916265447589) (lf 6241869853) (lf 3260709)) (node (lf 18144022437905) (lf 139101174472891) (lf 1612345847780524070) (lf 3490133)) (node (lf 26940786663461) (lf 106115691421881) (lf 70926084153393) (lf 3408255))) (node (node (node (lf 95118293049477) (lf 1335403) (lf 95118293049477) (lf 95118293049477)) (lf 26941055115281) (lf 14966972615) (lf 70927023808625)) (node (node (lf 32437673631771) (lf 17046683715) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925158) (lf 8523603999) (lf 3309867)) (node (lf 12953329809) (lf 1564735) (lf 132506789388457) (lf 3318163)) (node (lf 101716168319113) (lf 1614019) (lf 1007667) (lf 9664552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233231fc5990c7d 0x182c182492b8ada 0xb0418042fd85fa 0x38c0d782ea860b) (w 0xe9c1d8822a925b 0x55402b8486874f 0x97413081150a12 0x1f643c340578446)) (q (w 0x12ea497c7ad0f0f 0x3dc36086a30ec6 0x118e23180829263 0xad4499c0d705ad) (w 0x24de3ee8762926b 0x1b0449cc7dd0e25 0x35c15a80f305e2 0xe6c0e082ee9277))) (q (q (w 0x1b6437d81a70436 0x1a24347868b0d22 0x16fc33441c18016 0x183c339493d8d06) (w 0x24dc360460f8c12 0xbc24a0c4bd127f 0x1f8438c866b0bfe 0x1d9c3b5869d0d3e)) (q (w 0x1a7e15a82f08d3b 0x1f6a4a1c6410ca1 0x7fc17249458fba 0x1a7425e494785d2) (w 0x1b9a4a4c4ff0d3b 0x250c45f46e78f4e 0x16b44594943917a 0x21824a5c8b9117a)))) (q (q (q (w 0x8aa4a6c8e302f2 0x156a1d2c3a5075e 0x130c413494f8a56 0x254e320865492a3) (w 0x1d5a4aac58d0c69 0x23824abc7630fba 0x12e24acc85f02f2 0x1f64396495b92ae)) (q (w 0x1ab43e8874292bb 0x1c000808b087a 0x1ab61b58952800f 0x12e44afc9570969) (w 0x1a8c3db860292c3 0x258e340866a8f6f 0x259632083750ca9 0x1da24b3c56d0bd1))) (q (q (w 0x1c224b4c7950f66 0xefc180496b9272 0x1f643ac496d8c36 0x207c2c0882692df) (w 0x225c2c288d892e3 0x204c187881892e7 0x25743854975902e 0x206418d882692bb)) (q (w 0x1f1c3ad49779026 0x1b4609584b70da2 0x1d6e40983151031 0x8aa4bcc6410ca5) (w 0x6340d581b1120a 0x25f618c895492f7 0x1b324bfc7dd0e55 0x24e439546cd8fa2))))) (q (q (q (q (w 0x260e2c386349303 0x8aa4c2c60b05c9 0xa941fa49878532 0x262e23486569313) (w 0xb62389c71305dd 0x1f743d5498d856a 0x26462d68658931f 0x1eb24c9c1b105c5)) (q (w 0x1dfc3a449958fb2 0x265e10d843d0dfe 0x18c24ccc5cd0455 0xa941f6499b8c32) (w 0x267e1b58654933b 0x268626e83450ca9 0x1c0610d86990e01 0x268e38587d90f85))) (q (q (w 0xc024d2c98d0c46 0x75417e49a78c36 0xe9c1f649a98756 0x14f24d5c36b0356) (w 0xddc32a49ad8c02 0x26c6322822a935f 0x1c2a4d9c23d0455 0x23e400f49b58fb2)) (q (w 0x16cc32c48f99112 0x1e0c38749b789e2 0x26ee16c89b98ebe 0x1ecc3ae49bd896a) (w 0x14f425a89bf8f12 0x270e1bb82e49383 0x8aa4e2c1d105f9 0x25fc3ed43b7876e)))) (q (q (q (w 0x1d7e3c1875e92ff 0x271e0c6818f0411 0x1f124e4c5a30cb1 0x272e39787c58f8e) (w 0x273e1ed89cd8c42 0x12d44e8c96f0f85 0x8aa4eac62313a7 0x1f743c749d78482)) (q (w 0x276e341891e93b3 0x18c237fc6ff0435 0x137429349dd8c2e 0x1f6e4c787da93bf) (w 0x26ba4c7c4d30a41 0x117c22449e189de 0x1494293847f09a2 0x279615285f893c7))) (q (q (w 0x279e2da829d0bf5 0x13bc31686050ca9 0x1a8c3b184bc93d3 0xbc434d871493d7) (w 0x27b64c682b50e16 0x82a4e1c2c11385 0x205a4f7c58b054a 0xbba4f8c815061a)) (q (w 0x1f6437649f38716 0x1304350876c93eb 0x6540f549f78e36 0x1f843e3876693f3) (w 0x19ca4fdc4b90ecf 0x1efc34749fd8c82 0x8aa4ffc00b0df6 0x1f1c3774a0186ea)))))) (q (q (q (q (q (w 0x28061b18a008ddf 0xb9a501c7bf0e89 0xad41774a058582 0xd941bc822a940f) (w 0x282e0ce853c9413 0x30a34bc6990d2d 0x1d6425740c3858a 0x101c2a246998d36)) (q (w 0x1e0c3b54a0d895e 0x7aa508c719141f 0x28562ba8a13833a 0xfc250bc2c70455) (w 0x25741eb4a19868a 0x19241154a1b85ae 0x287e50882f2943b 0x3e4365c6a10d95))) (q (q (w 0xfcc1b683a49443 0x20d2511c17307ea 0x1a3c0054a2581a6 0x1a8c389468f8d22) (w 0x1a8e4fa87588d23 0x542389c7590965 0xb0417149f5820e 0xcf619e8614944f)) (q (w 0x1c6a37ac6a10de9 0x35c4c6471b8d42 0x1a8635087109453 0x3e2388c9ff0435) (w 0x1bec10d49ff81a6 0x28ae30082ee8df7 0x8aa3a2c7450879 0xd841154a2d86b6)))) (q (q (q (w 0x1ecc3d8436186e6 0x1c2c3ec86c28f63 0x28561448a148e17 0xb92517c03d05c9) (w 0x35c16c4a318486 0x289606b8a249467 0xba2165c0c10595 0xc345134a358566)) (q (w 0x28e639783da946f 0x12d251dc5b90a8d 0x25bc3614a3d880e 0x2a520c4b5147f) (w 0x1c4a344c68b0d12 0x1a6e361868b8d36 0x1b1c378c7b30de1 0x3cc49f84be8e27))) (q (q (w 0x290e50f84be927f 0x3ca50ec5a11439 0x28ca522c4b3147e 0x1b12523c1850312) (w 0x3cc39786c58f8e 0x292e1c482f49493 0x199a526c6410ce9 0x1f743754a4f8bfe)) (q (w 0x294e1ce894894a3 0x12fa52ac0c50965 0x295e17b8a119422 0x12aa516c3671459) (w 0x1f6c2f14a59817e 0x25ac16b47db8cce 0x2976261862c94b7 0x297e0698167127d))))) (q (q (q (q (w 0xf72530c6f503d5 0x1f743c24a499492 0x39c086815694c7 0xe443354a65876a) (w 0x180429d4a6789fe 0x17f43374a6985b2 0x296430a4a6b8ab6 0x1684223859f11e2)) (q (w 0x6c00b80ea94b3 0xfbc14a8a2c802f 0x34c41b4a6d87e6 0x194c2a082e294df) (w 0x18d431886050c16 0x29c605b80e48a83 0x194c1f785b9074d 0xb8a539c64106d6))) (q (q (w 0x9043298611047a 0x29de04880ac94eb 0x265a53cc5bf0ccd 0x1f8207fc0ff0202) (w 0x1d9c33741018f8e 0x340754a7b897a 0x28bc51b4a7d801e 0x255c2594a2f8582)) (q (w 0x24645164a7f897a 0xdb41154a8186d6 0x142c33b435d86ba 0x1a6e34d80f086db) (w 0x2a0e2b08969097d 0x87c16181bb05c5 0x2dc01e88f8843f 0x2a1616082e5144e)))) (q (q (q (w 0x1e4c2f187c70f5d 0x17fc17b4a878aba 0x24be49785e285ef 0x18043c187970abd) (w 0xea41ae476b8ed6 0x295a544c3f307ea 0x149a3b5c4bf0ed6 0x244252bc4eb0936)) (q (w 0x26fc29c4a8b8b0e 0x4060808792937f 0xfbc1fa82a10749 0x1e563d98794951b) (w 0x19ca3c7ca510f1d 0x13fc4304a518b7a 0x1ecc3c44a8f9252 0x9be048826e8f13))) (q (q (w 0x146c2dd824107e9 0x2a46329865508ca 0xe8c1d482a10455 0x1f02549c3ef07ea) (w 0x2a5e25e8a95926e 0x13bc0724a998c3e 0x2a6e00680150caa 0xd0a54ec3a30455)) (q (w 0x1d9c25e4a9f820e 0x186c1d682fe8ecf 0xc401982ea9543 0x187c4e884b29547) (w 0x2a962d6865293a3 0x1d8a553c6531231 0x9744d9476394c6 0xb9417582c31367))))))) (q (q (q (q (q (q (w 0x184c1714a6387ea 0x2aae22e85269553 0x2ab62be84a30bf1 0x28b234bc6970015) (w 0xea45164aaf852e 0x1782558c3f507e6 0x2440aa4ab38f5a 0x2ade04680ac956b)) (q (w 0xbfa1dbc3bd076d 0xef433a8ab984ce 0xc0a55dc61b0c82 0x2af6160830504c6) (w 0x8aa4bfc97f0cd9 0x2afe3028645157a 0x1d62560c52b0ab9 0x1d6625985e3132a))) (q (q (w 0x16ea4caca3105cd 0x19542a0824709d6 0x182c17186050ca6 0x1cdc39a4a318c62) (w 0xbf413281548e6b 0xedc1824ac38776 0x2b1e01c8138958b 0x299a564c52b0abd)) (q (w 0x2b12565c4ff0ece 0xa2c4124ac58c36 0x186c1824acd8fd2 0x24c2434acf875a) (w 0xb0455d8a0095a3 0x201c145892095a7 0x5e41d283f295ab 0x2b66080866c95af)))) (q (q (q (w 0x14823c9c7c70f25 0xd7c11547c789ea 0x9845264adb86de 0xeac17e4add95b6) (w 0x2b8614588de95bf 0x1f1a36ac7370da9 0x130c4c14ae389ba 0x188c4e583da9307)) (q (w 0x12fc20b842895cb 0x19dc2e68a1c95cf 0x280c39d4ae98cf6 0x248a501c40f087a) (w 0x2482575c6810d0a 0x2abc5494aed8d0a 0xa841fa4aaf9562 0x18342a54ab186ce))) (q (q (w 0xee433b4aef8ca2 0x194a578ca1d0456 0xb9453186110b36 0x24a2531c36b07de) (w 0x181433d4af38cfe 0x9140dd46798cf2 0xec231467b8072 0x118e0c6867a8077)) (q (w 0x10722ebc59d0bad 0x16742ea44018802 0x174e2ce85d2883b 0x12aa296c4050a59) (w 0xffc20a44038806 0x76e0c781da882b 0x16ea0ecc18f03b1 0x6340dd44ab8b36))))) (q (q (q (q (w 0x6e60c681b88377 0xb2a0dec18d0379 0xc2456742cb867e 0x17560c689b28b77) (w 0x16a22d5c5930b55 0x61c0e745a98b26 0xafe0c482be839f 0x692207c3f9081d)) (q (w 0x16542e441a5830a 0x69e0c281a68b93 0x26a20d4c1850351 0xc34517467b81d2) (w 0x26ce1ba8a749353 0x87a4f1c3ff13c5 0x97c02b421f844e 0x89e0c689aa80af))) (q (q (w 0x2a0e0c1850381 0x1a3400546958d2a 0x2e349800a8d1b 0x2d2349c6b70169) (w 0x1aec05a46b78d72 0x2d635e80b48d73 0x86a35dc6f70435 0x1bf410d46bd8df2)) (q (w 0x8ee381823a8437 0xafa37bc705057d 0x1d0421e42bf8e0e 0x1bf63a1843c8df3) (w 0x10f2381c7470879 0x1d2c21e47058e92 0x1c1e3dc8602887b 0x180a3a0c7bd0c05)))) (q (q (q (w 0x1f4c31f46038f76 0x1d1e3eb863e8e87 0x1a4a31fc7d50c7d 0x1f6435b46938fba) (w 0x8ee3ec823a8d6f 0x1aca383c7d90e0d 0x1e0c36446b38f66 0x1ae63c186b88d93)) (q (w 0x1ad2369c7370da5 0x1cdc05a46b58e6e 0x1cde3e78778816b 0x1be235dc7cf0d75) (w 0x1f4436d46f98f9e 0x1a363e8868c8db7 0x1bf235ec7d10d79 0x1efc35446fd8fa2))) (q (q (w 0x1b763df86dc8d53 0x1cea372c7bf0dc9 0x1e9c36f473b8f7e 0x1d263d387a48dbf) (w 0x2a39ec7a70e79 0x1e9c10d400b8f4e 0x1c0e3d387028437 0x1dd23a5c77f0ea5)) (q (w 0x1dfc34a47538efe 0x1c163bf87048d2b 0x1ac2393c7290e4d 0x1ca437146b18e52) (w 0x1b3e39486ce8dc7 0x1b5a355c7290d55 0x23c400f46d78e52 0xffe1ff801e8e53)))))) (q (q (q (q (q (w 0x7a3bac875003d 0xfdc00f477991de 0x1016202801e87ef 0x7a3bfc89b003d) (w 0x235c00f478391d2 0x1e9e47e801e8f4b 0x7a3d9c901003d 0x231400f47b991ea)) (q (w 0x1ef640e801e8f77 0x7a3dfc8b1003d 0x74224401f8ffa 0x4e0098448803b) (w 0x1ca200cc0190891 0x64c29644499102 0xb2e0c882ca8a5b 0x1de2394c1830ee9))) (q (q (w 0x21dc1fb477590fe 0x10160c9840487ef 0x1dfa33dc30f0cf5 0x21ec3c1477990ce) (w 0x1e0e43987a48eff 0x1eca3d2c88d0f4d 0x22143dc47a79122 0x1ee643787ba8f67)) (q (w 0x1efa3ddc8110f79 0x1fc400f47bd90d6 0x1efe1f08adc803f 0x89a02bc01500ad) (w 0x6745344227862a 0x1f464e683dc8f9f 0xe2434f898107a5 0x1f560ce853e8fa7)))) (q (q (q (w 0x1f5e0ce89ad05a9 0x1f6615c82b70e21 0x1f7616d82d70336 0x1f5e4da87870fad) (w 0x4c00c801d11f1 0x1e1c29d47f1922a 0x20761c482f08ffb 0xdea43ac71b05e1)) (q (w 0x19442fd8645053a 0x22062bf85ad0cb2 0x226e28185070031 0x22c625582490ca9) (w 0x19244ca837d05c9 0x268c16b48c58c22 0x23a61db89a691af 0x1f42477c9cb07ad))) (q (q (w 0x274c31248f1869e 0x23be477862091eb 0x23f6251858b0859 0x164c1188455132d) (w 0xf0a480c53b0a7a 0x19044fe867704d6 0x13f427c87049303 0x269e2df88b89347)) (q (w 0x273a4d5c2b51039 0xb9a4d6c685051a 0x273e16089cd835e 0x19424e9c6811251) (w 0x1cc36848b19162 0x3f43494a2f881a 0xd3c3e946938572 0xad452d869e8fa7))))) (q (q (q (q (w 0x272c3114a5b8712 0x1efc1d883f29397 0xa7c54e47bf95b6 0x29a61fa83ef052a) (w 0xa5453ac3a907e5 0xfba567ca6915b6 0xf417147bf8f7e 0x87e10f82c315bb)) (q (w 0xfbc4d9825d0456 0x4e257aca6307ea 0x28fc2584af788c6 0x12aa57dc0f915f3) (w 0x19541718465048e 0x2bf6302860b0ca6 0x26c257fc96f0969 0x26c632c86550482))) (q (q (w 0x2c060e181c90e21 0x2bd2581c6410ced 0x91c0dd4af586d6 0x184417182e5007a) (w 0xb92582c6590caa 0x8aa10fc2c3043e 0x157214fc29f052a 0x14ac2df8b07838e)) (q (w 0x2c2e0e38ac09613 0xa7c32282c3153d 0xaec3884b0d87e2 0x164c2ca85e28e23) (w 0x61c0c281ea961f 0x2c4e36587b49623 0x222448a829f1009 0x2c5636580f6853f)))) (q (q (q (w 0x16ae382879f0b55 0x12d23cfc2bd05e1 0x13744e44b17818a 0x14e42d189789633) (w 0xfe41fe88e711fe 0x234c1d988509637 0xeac1d68862963b 0x3240794b1d963a)) (q (w 0x2c861848a26963f 0x2c8e32984650955 0x314592c19505d1 0x2ca63228654964f) (w 0xd661ac821b0e3d 0x1952595c1c70abd 0x743c14b2d88ca 0x17aa597c0130032))) (q (q (w 0x7141794b318a6e 0x4c00c87a69667 0x1b40574b35923a 0x1a455b406d80f2) (w 0x2cde26e84b2956f 0x156a59cc3b307e1 0x2cf62958b3b8b7e 0xc0259fc30907d5)) (q (w 0xeac59f4b418612 0xe5e1cb866a967f 0x21e25a1c05d01ed 0x2d160c2818b0a76) (w 0x5025a3c5bf0bc1 0x86c3924b498daa 0xfc2392c3270742 0x2adc47c4b4b86fe)))))))) (q (q (q (q (q (q (q (w 0x94c3344ab780da 0xfe42574b4d84a2 0xba41608322969f 0x1e6c2d44b5185d6) (w 0x8c45a9c5930df2 0x2d5e37c874c96ab 0x16a25acc39505dd 0xaec5ac4b5b8462)) (q (w 0xb0418482e496b3 0x9be1dd826e96bb 0x28d25afc3bf1605 0x165c29d4b61832a) (w 0x16741338a0096c7 0x93c17a4b65831e 0x93c560425184a2 0x35407c425384a6))) (q (q (w 0x1e243e44b6780c2 0x2da629586250a76 0x2dae23984770ab5 0x2db61b58369108d) (w 0x1f325b7c36b16b9 0xdfc1774b718d96 0xc241b58a2696e7 0x114c22c853e96eb)) (q (w 0x1d14064868e96ef 0xba4308865496f3 0x258a5bec36b16f7 0x246a4b1c3850c76) (w 0x2dfe48b88db0d5a 0x14e25c0c6010a71 0xd240924b8388b2 0x2e1e2d18650970b)))) (q (q (q (w 0x2d025b1c59316c5 0x1041ff4b418582 0x2e2e2da81ba9713 0x1dfa5c6c02b03d9) (w 0x1dfe009801d0032 0x2e3e0cf806103e1 0x7ba5c8c1e105e5 0x1c4c0f84b938de2)) (q (w 0x22345404b9581f2 0x2bdc5a84b9786d6 0x2e260c68b8895ef 0x14fa597c8dd165d) (w 0x113434c453f832a 0x164c2cb85388d33 0x2e6e31d86689733 0x1f225cec5cb13f9))) (q (q (w 0x16d44bc4b9f8f2a 0xacc1724ba186ea 0x87e10f822a9747 0x2e96139827d0dfd) (w 0xfb25d3c37716a1 0x2ada5d4c3090752 0xedc33b4ab782e2 0x87a5d5c6411742)) (q (w 0x1cbc1eb421f9402 0x25fc1ed4bad8d8a 0x2ebe322865692ff 0x7ba5d8c3a715d1) (w 0x11d42af4bb38f1e 0x71c295856b1616 0x124c24e87f0976b 0x2ee64db87f0976f))))) (q (q (q (q (w 0x6ea5ddc6450ca5 0x26a61868a271352 0x8ac50085b50ca5 0x2c7c5b3868e977b) (w 0x645c44b439686 0x2e2638d879896cf 0x2dea348c6910dd5 0x7459a4bbf86ee)) (q (w 0x16f43364b35923a 0x7bc38980f69783 0xa8414b822a8e27 0x1684339891c8543) (w 0x6440c682e29787 0x2f1e2ce8bc2978b 0x2f125e4cba1074d 0x1eca5e5c83106d2))) (q (q (w 0x1ece488801d0032 0x10b251cc6c51471 0x167c2964bcd894e 0x10b401a84268a5b) (w 0x2f3e20a8426806b 0xbd2570c28715c1 0x1bbc4fc4bd19272 0x27e656e82e48ddf)) (q (w 0x25e256ec26b0839 0xf0433a4b2d965a 0x2b4c4d44bd38b9a 0x91c51b49a9861a) (w 0x190456989a90ca6 0x1e4c39749a9861a 0x2f5630b862c946f 0x194c4fc8b8b05c5)))) (q (q (q (w 0xbba5c5c6050c16 0x156a5ebc3870396 0x1e0a238c47108da 0x2b4057808d00f2) (w 0x7441de82fe815f 0x2f6e14183dc97b3 0x12c25eec1d105fd 0x15725efc40d01aa)) (q (w 0x2fc2014be18b7a 0x14242488524817f 0x2f9638387de97c7 0x2f9e30b841d0ce9) (w 0x19425f4c61b1499 0x91c4bc4beb8b5a 0xeb430d87be97db 0x1da43d885e08f7f))) (q (q (w 0x2fc626e852097df 0x1de25f9c5af0bf5 0x16fc3364bf58026 0x2fe6062868a97ef) (w 0x2fd600e801917e9 0x103a5c5cb8b15f9 0x229a5fdc6890e72 0x9940ec4bfd96de)) (q (w 0x300627a867697ff 0x300e2d881b50a8d 0x1de255cc26b1571 0x762602c0e701d2) (w 0x25a42ad4c0780aa 0x157a25dc4bb1813 0x9841ae496992d2 0x5cc1d983ef0cf2)))))) (q (q (q (q (q (w 0x185c5814a239446 0x19dc55c8a1c9817 0x12fa50ec3b70cf2 0x13fc53f4c0d926e) (w 0x289c1d185d4981f 0x304e25185fa9823 0x19a260ac1190281 0x26fc25a4c178202)) (q (w 0x2b3e0bf8ace937f 0x14ea60cca010ca5 0x1c4260dc52b0ace 0xbd4178879f0396) (w 0x307625185248e23 0x188a60fc4c70965 0x308625f8a95952a 0x257c25f4c2387f6))) (q (q (w 0x309606b89d492bf 0x2ea454e4c2787f2 0xc544c44a9d87da 0xfbc19d85d49313) (w 0x24e43e045d587ea 0x3ca614c2f10c46 0x3440794af995f2 0x30b606b84b49857)) (q (w 0x12fa617c0d3127d 0x34c0794c3187f6 0x206c61ac1671867 0x30de618876d0d96) (w 0xb5a61cc1611035 0x173433c4c3b9372 0x30fe60687c0987b 0x23ea620c3fb1819)))) (q (q (q (w 0x12d4069883b135e 0x134c26c83f90eae 0x1f043124c439882 0x1d5a623c937188b) (w 0x312e25a8c499882 0x22bc626c3f901ae 0x14e2621c81b1886 0x31043e04c4f8ad2)) (q (w 0x314e254852298a3 0x55262ac1b705d1 0x2d243b64c578132 0x2d3a5a4c3fb0982) (w 0xfda4abcc3112ae 0x23ea62cc01d0026 0x13744ab4c5b89de 0x317606d82d692af))) (q (q (w 0x196262fc4eb11f5 0xdc432a4c6186e2 0x2caa632c64118c7 0xbaa595c3fd07f6) (w 0xc5417545d58baa 0x311c25f4c678362 0xb144f0811298d3 0x310c17486110586)) (q (w 0x1f0c3124c6b86d6 0x15dc29e878718db 0xfdc0d78c6f9132 0x31c60ca83fd07f2) (w 0x304172831518dd 0xff41fc88e718e2 0x315a637c19506d6 0x8ac0bc83a50a12))))) (q (q (q (q (w 0x13ac3228111003a 0x21dc32c865309de 0x31a262bc0bd11da 0xfec2d688f30af2) (w 0x6d41fb8c571132 0x31ac6378c67036e 0x315e47d8c4306d6 0xfec62b80c512bd)) (q (w 0xd45e7495f87f2 0x22bc626881a979f 0x194a4afc95f189b 0x315e2dc864106de) (w 0x1db2635c64113c1 0x58449d4c6f90ea 0x172c0094c718712 0x22bc4f0883a98e7))) (q (q (w 0x25bc25a80d701a6 0x23fc32084bf0eca 0x308c1fc83fb0d02 0x297e52f883a98eb) (w 0x257c46a8c751035 0xfe4505495f91f6 0x29843c64c7587fa 0x31de06b893e94c3)) (q (w 0x31e61fe86370f6d 0x185c32083c106d9 0x24d4620870898f7 0x44c1bb88af1036) (w 0xba2620c3450672 0x12d445780c5158e 0x1c6c4b782f1056a 0x5d4618876d0eca)))) (q (q (q (w 0x23fc322838b022a 0xfe427789530caa 0x34c57c4ac79882 0x31f61fc881b02ce) (w 0x44c1a0865509ba 0x230c6208ac71076 0x2b1e46a83f71886 0x44c620c61113c1)) (q (w 0x310c56382cb067e 0x38c09685d4958f 0x1844165899f062e 0xc5c4fc42cb86e2) (w 0x31e43ab84b498ff 0x31e615a83f901ae 0x13bc40d83710caa 0xdc41658c7f115e))) (q (q (w 0x2b1c1fb88c311da 0x12da165c95f11ee 0xfe406d84b79892 0x195445784dd1076) (w 0xcfc19c834118fe 0xfdc56382cb0226 0x44e4af88f71886 0x56c165c3fb127d)) (q (w 0x215441d881b01a6 0x275a085c10d0216 0x21dc1f783f504ba 0x5e4088410d91da) (w 0x12da086c10d025a 0x44626e83f901a2 0x22bc08884ef1075 0x42c40d810d062e))))))) (q (q (q (q (q (q (w 0x2f52085c6550ca6 0x31f441d410d8b0e 0x235432a84dd09de 0x1c2416b410b8216) (w 0x30e45a441118f6e 0x20ec082885509fe 0x23fc1c580fb186e 0xcfe18b82e4825b)) (q (w 0xcfc4578c791035 0x304320812d11aa 0x30c2060c10b0172 0x297a085c719141e) (w 0x1a8449a88af06ee 0xd141fd8c310eda 0x3441fc8c4a825b 0xdc41b5883b115e))) (q (q (w 0x30440d812d11aa 0x23dc62188c30226 0x2f5447f40c192be 0x4b60718c548227) (w 0xe2419fc9f70d3d 0x13d41fd850b10aa 0x24f4080855a87ef 0x4061fe83fb0b7e)) (q (w 0x12de1ce84ff1691 0xfec2df8c091861 0xfec260495f87fa 0x27de0be852293af) (w 0x1edc2ad863714a1 0x29461fe83fb13b2 0x1492060c0c111f5 0x294447f4ac782ee)))) (q (q (q (w 0x4062b7810094a3 0x2352604c5ad0a8d 0x5640be8b490712 0x30de0ba85209693) (w 0x2d3a616c3f91859 0xb7c2a34c3989ba 0x181430386531887 0x31262d6862d0c6a)) (q (w 0x278440d8a5f11a9 0x18b431a8605062e 0x13d428e4a5f87f6 0x31e631b870698ab) (w 0x135c23d84a10031 0x2f9a63ec5210a4e 0x144411183410676 0x31f426b847b022a))) (q (q (w 0xcee00a85210a4e 0x13d426b8b49021d 0x19da1a0c85501f6 0x144630b867315ba) (w 0x136428884b711fd 0x126c24884a30032 0xcec0ac83410a3a 0x130c00a80fb11da)) (q (w 0x316c087433b90aa 0x5600a833b09a6 0xc5c1b589831461 0x1e6438d89f2821f) (w 0x16fc08085630bfe 0xe2c0e383fd07f6 0x23cc2c38a5e8203 0x226408788d50202))))) (q (q (q (q (w 0xbc219dc8ed12fa 0x22bc15a838b0216 0x230c26188fb0676 0xd0626b898e8677) (w 0x5e45f18a570032 0x12dc19d88d4896f 0x130c00a88ed11f6 0x144219dc8c30182)) (q (w 0x51c2c384b797c6 0x185c3208c0b0c5a 0xcec47f88fb0a16 0x230c06084c3002a) (w 0x51e2ff8c28802b 0x312a19dc4dd12a5 0x20ec40d83f901a6 0x13662b6862489a7))) (q (q (w 0x27844c7cc2d115d 0x308c34088ff0c82 0xfec25f876512de 0x263e356898e9463) (w 0x15dc24189e51131 0x135c29c80190aca 0x26444db852311ce 0xff41fc88ed0946)) (q (w 0xdc432c85a302fa 0x19fc61144d789de 0x263c47f84d711e6 0x25bc3c38a3111aa) (w 0x13bc40d84bf0eca 0x23dc06083fb09a6 0x2aac32c4015802a 0x134e15a87068183)))) (q (q (q (w 0x148a26bc2b505ad 0x5447d498f8946 0x5f41b48134802b 0xe240b083d693cb) (w 0x2aae1fd8c689463 0x17c256ec1b105cd 0x28046098b4984c2 0x128c47d89910b5a)) (q (w 0x3ca5f3c8ed10ee 0x19045f54a419482 0x2f9e2be8be69853 0x1892625c5691555) (w 0x312c4734c5b8aee 0x31624abc95717ce 0x272c1ee4be78032 0x2eee2d68bba9397))) (q (q (w 0x13625f3c8ed17cd 0x139426d44d998a2 0x255c26c88f29897 0x255e284851e89b3) (w 0x295a628c96f18d9 0x13646264c5982b2 0x30ee61d84b489b3 0xf52613cc271035)) (q (w 0x317c28e4c4d8716 0xad463789d698bf 0xfdc47f838b18db 0x31b21fbc4f51186) (w 0xf9c4a94c6d89ea 0x31b41ce88ff13ba 0xfdc46a817910aa 0x23dc275851d0a4e)))))) (q (q (q (q (q (w 0x31b647d88c309b2 0x1fec4be80631131 0x30bc498883b02f6 0x30e4293815907f6) (w 0x206c4eb876512de 0x31b44578c5f09ea 0x230a498c4d911ee 0x25f62b289d91656)) (q (w 0xad41fb8b3d14a1 0x160c45788d511ce 0x25f444c83190636 0x23dc46183fb0c62) (w 0xfde2b289d909b2 0xfdc30b8b3b11fd 0x23dc1fe83fb0aca 0xbc21fbc9d909b2))) (q (q (w 0x294615a897d8716 0xc6418d88af11aa 0x16fc2b181c71132 0xff41fd861711fe) (w 0xfdc31a862d0ac7 0x23dc461893913b2 0x42c2b143f789b2 0x23dc31688c30c6a)) (q (w 0x25f446a410b89b2 0x71c17945638636 0x1c6c2b1889912fb 0x18d415a810b0f32) (w 0x42e26c88f71186 0xc5c44c810111a9 0x18d408588af0632 0x40646184d911ee)))) (q (q (q (w 0x18b4080861711fd 0x2b1a080c4d911ee 0x1fec42a810b8a16 0x7bc38d80631496) (w 0x71c59582890f32 0xc5c40d889911aa 0x1c6c17945638632 0x71c59587990ff7)) (q (w 0x27742b188af056a 0xfdc37581010aca 0x2b1e46184d911ee 0x2c6c595c3451269) (w 0x22642c1881b11f6 0x27742b188af158e 0x1c2437588c311fe 0xfdc3c281010aca))) (q (q (w 0x15944af84d911ee 0xe7419f41018202 0x141419fc8ff10aa 0xfde27a83fb0a06) (w 0x2f9c2848507067d 0xcfe27a83fb07ee 0xbd42c3838b0225 0x71c4eb876d0e36)) (q (w 0xc6418b889911aa 0x44e27a833f115e 0xcfe2c38a5f11f5 0x5641fd8c771035) (w 0x44c292833f115e 0x23dc498810111e6 0x23cc4c188c309b2 0x40626c88f70202))))) (q (q (q (q (w 0x1394089c49117cd 0x17b42c084aa867f 0x190c32a86510492 0x404316833f0226) (w 0x158e26c88f711f6 0xcfc00a84db0225 0x23ec2b186050c12 0x71c17a40158202)) (q (w 0x1db419fc71b0227 0x23fc42a839d0982 0x11ec5f385030a0a 0x230c1fd801509ea) (w 0xfdc45744c18202 0x11ec5f389550632 0x230c2608899002a 0x126c08084d911ee))) (q (q (w 0x136447b84c30202 0x40614485e8802b 0x26421fbca3f01e9 0x3145d144c186ee) (w 0x136e24985f889b3 0x313a2b1c1950a99 0xf722f6c3fd07f2 0xdfc1ea48558e6a)) (q (w 0x14e426e8b869187 0x257e135822a9263 0xc1a4ebc5071739 0xb9251fc61b077e) (w 0x6c45024a5f8616 0xda441d4a058616 0xd42308414958f 0x35c0794461884e)))) (q (q (q (w 0x6c416182e29637 0x261e14789869677 0x10bc24080510801 0xfc20a4051884e) (w 0x1164263843c970f 0xe541cd8996973b 0x20e44d788ac9747 0x6e25f3c0d301ae)) (q (w 0x15141218c398082 0xddc41c4c4f8a8e 0x31b6189895498bf 0x2ce2568c49515a1) (w 0x28245d74b3982f2 0x37434b4baf8456 0x743dd4c77819e 0x31f641180130032))) (q (q (w 0x31fe248849b0031 0x8aa5f4c3b717d1 0x19543288249066a 0x244400987b29903) (w 0x30ae0ad8c2a8f67 0x12cc178871b0ec1 0xf401882029907 0x1f663ec82d68407)) (q (w 0x69a54aca950979 0x1bec34a86dd1666 0x12c25f46dd8dfe 0x1f0438d893705e6) (w 0x24e41794b338f9a 0xa245888c858dd6 0x61c2b285871106 0x2f343f74c878312))))))))) (q (q (q (q (q (q (q (q (w 0xa1c02c84171106 0x2c440f6855f1612 0x15ac38b86f10f2a 0x18b430b888f13e6) (w 0x6140c48187190e 0x21b418b88710316 0x130c18c8865061a 0x322650784bc979b)) (q (w 0x323634f8c8b8e32 0x2a52647c7050c7d 0x281443c4c9189fe 0x324e2b8856910ca) (w 0x2dc60798b710c49 0x31464ac4dd14fd 0x32661ba888a992f 0x186464dc58d0c5d))) (q (q (w 0x18c264fc30d193b 0x328e30c8ca18986 0x38c3944ca5861a 0x59c425882f01d2) (w 0x3ca653c0b702c2 0x16fc2ae4bad975a 0x62c0c3857d1106 0x32a63e089d90aca)) (q (w 0x5640628b71101d 0x2e84552821e9957 0x21f40c18ad31576 0x2a7210fc6410582) (w 0x21f40c181ab03fa 0x222c5ba836b0612 0x7b4031880e83fb 0x2b3c3f78185030e)))) (q (q (q (w 0x1892656c87d0306 0x219465686f10f92 0x3294443830903fa 0x17da0fec88b0aca) (w 0x21e429d85a317c2 0x62c0c281871952 0x27643e187870aca 0x18944434be18f82)) (q (w 0x2fa2657c565194a 0x223c2ae8ba10b7a 0xa2444184a317c2 0x1bd44ec8b1104e2) (w 0x61c65787cd0f82 0x15940c5887d0306 0x7f60fe88711116 0x32a41718ad3111d))) (q (q (w 0xb0443e81830362 0x25e25f0c30b1116 0x222c43e818315a6 0x15742df888e9953) (w 0x21e429d85a31952 0x27642c5888317c2 0x32bc3e187c10f0e 0x15940c58185030e)) (q (w 0x7f60fe88650616 0x222a5f0cb9f0ab9 0x32be4388ca996de 0x6c4115852d0679) (w 0xcf643e81830356 0xc2c160833505c5 0x8ac64c82e29963 0x60c05d833d1962))))) (q (q (q (q (w 0xb041828abd10fa 0x8fc4fc40bb8616 0xc41068cb10456 0x75405d8729035e) (w 0x60c1818abd060a 0xc2c0fe82c110fa 0x6bc01882088177 0xcf63408c90860b)) (q (w 0xedc648c871111e 0x212c17081ab1822 0x13407482090416 0x60c17c83050e52) (w 0x7f4652888710fa 0x222a17cc0b70616 0x220c2a68c118b5a 0x2dc42b4856d10f2))) (q (q (w 0x2dd44454c9982ce 0x38c4178c9910e2 0x15439481af007e 0x2ec05b82f905fe) (w 0x7f465288870582 0x156062880f0616 0x19fc2df8be10c3d 0x21c42b482a51106)) (q (w 0x212c0d8833d10f2 0x13407482090416 0x2dc17d83050e52 0xc2c0fe818b030e) (w 0x221c02a861b111e 0x128c2fa40bb994a 0x16f42df8883054a 0x27645a2855d0b46)))) (q (q (q (w 0x187c3e187c10f0e 0x21e42b4818b030e 0x220c1528a9c85f3 0x6ac0d882f90cfe) (w 0x221c43e818305c2 0x223c18581fd194a 0x271217cc0550c36 0xbe41718a2d0752)) (q (w 0xc2c160887d0306 0x280444542f98176 0xb8c17dc87d0306 0x812516c30b0582) (w 0x74417e8a9d84ba 0x2ec18581fd145a 0x2f8602c80f4945b 0x32660e882930416))) (q (q (w 0xd0c0ea80b90e51 0xcf442583b505fa 0x16fc4418c990456 0x1f0436589d91582) (w 0x21e42b486230f9a 0xf417081ab0362 0xbe44388681145a 0x181430d888f0176)) (q (w 0x60c0c380c500aa 0x329444382c110fa 0x156407830b03fa 0xbf407380e90e51) (w 0x6bc17d81d10776 0xc2c16082e505ce 0x2f407540bb80aa 0xbec17240bd83aa)))))) (q (q (q (q (q (w 0x2f6402a830b0582 0x212c19e888f0c36 0x329444382c10176 0x15602a8caf0616) (w 0xa1c2de826f0fdd 0x2764588855d04e2 0x212c3e687c10dea 0x21c4340833d0c4e)) (q (w 0x21940c581871952 0x324c30d888f00aa 0x118a05dcca5110e 0x2ac2fa842b0a86) (w 0x105c44187ef094e 0x157c144828700b2 0x1bd44ec8b1103da 0x1a0431387cd0f82))) (q (q (w 0x21940c58185030e 0x1540fe8caf01d7 0x96c65288871926 0xb04173826704ca) (w 0x2ee05d861b111e 0x3242133c4ff0979 0x223a17cc3a9077a 0x97413483bd01d6)) (q (w 0x2b4098837c84d3 0x223c253821f0156 0x21c414480eb1106 0x7f455c8223043a) (w 0x1fbc02c8b1104e2 0x1f3437a81ed00c6 0x329444380bb0c4a 0x21944078185030e)))) (q (q (q (w 0xb0417382e500aa 0x212a055c2651952 0x2ae417f826f05f2 0x9c403187ef0156) (w 0x1f3437a8b1103da 0xb040c281870c4a 0x2ec407805510ca 0x221c2b88ca5110e)) (q (w 0x2ae02a8865194a 0x59465580a70fdd 0x38c018882f16e2 0x96c0eb8729006e) (w 0x2dc2b880c504ca 0x221c02a88650156 0xde55e880f194a 0x1a0417183451759))) (q (q (w 0x21c44478ca704d2 0xbfc1bf83a9077a 0x2ae455e880f006e 0x2ac06281fd0582) (w 0x219465288870ae2 0x129c441403780aa 0x16fc053c7ef0856 0x1640318407082e)) (q (w 0x7b425a855f0aba 0x1f0437a896f13b2 0x61c31287cd0f86 0x203c2b8818b030a) (w 0x31401b861b111e 0x7f465288870156 0x29a01bc05510ca 0xa1c02c8407082e))))) (q (q (q (q (w 0x7b425a855f0512 0x1bd44b789d91622 0x18943e687c30f82 0x62c0c281870ae2) (w 0x21c402a886503fa 0x221c01b80c50612 0x168c29d40a7994a 0x222c2e68be88157)) (q (w 0x2da460888788177 0x1fbc25385f50b46 0xa2414385bd1106 0x2764588855d04e2) (w 0x61c3e687c10dea 0x3ae443818b030a 0x1a1444780bb1105 0x87443e81830d02))) (q (q (w 0x324c07586268177 0x29c02a886503fa 0xdc18488710176 0x221a01bcca5110e) (w 0x1544328ca50ae2 0xc24656888a814f 0x1f3437a805510ca 0x29c65288870c4e)) (q (w 0x220c25385fa8177 0x7f405d88710512 0x18c3f78b1104e2 0x1f3437a81ed101e) (w 0x29c0c281870c4e 0x3294443805510ca 0x220c6088b4481d7 0x168c05d88710512)))) (q (q (q (w 0x2c443e1878701d6 0x221c31387cd0dea 0x15443280a7194a 0xde01b82fa8177) (w 0x2b12075cc510965 0x190412389e114e2 0xb9443e818312f2 0xb0401b89f905c6)) (q (w 0x75e03180f88263 0x1bcc0ac87ef0d92 0x220c6568a93159e 0x223c340867f10e2) (w 0x60c17280c50262 0x2ec05382c110fa 0x154432880f006e 0x1564458ca5110e))) (q (q (w 0x226c00e80130e51 0x2eac27584e50a0e 0x222c441861b12a6 0x60c3408685111e) (w 0x2ec652888710fa 0xc2402a4037806e 0x157201bc03710e2 0x1fec3e640558f2a)) (q (w 0x21b40c481870c4a 0x15b444140a7806e 0x6240c382f28177 0x278461a882e8263) (w 0x188c340888f0c82 0x24e43e087190d92 0xdc436880f0262 0x219418a899283fb))))))) (q (q (q (q (q (q (w 0xfb44af85f8843f 0xc544c384a30b6a 0x15dc2b988651106 0x29c2b2887d0306) (w 0x267c322836b0cb2 0x87a132c1fd10e2 0x21e42d688830af2 0x267c32c861104ca)) (q (w 0x29c0fe887106d6 0x2ee2d680ba843f 0x15e444182971825 0x6d40d8822b10ca) (w 0x194c30686450a8e 0xdac43e81830176 0x29c2b281fd10e2 0x26240ac8a448177))) (q (q (w 0x15dc2b988651106 0x20bc06980bb10f2 0x29c10f84dd09de 0x203c0fe887106d6) (w 0x2ee2618634814f 0x60e0538887062e 0x2a940fec56f1105 0x2f3431688790c0a)) (q (w 0x2ec18c88650986 0x87e05388870aca 0x181c2a385ad03f9 0x130c5e6862d10f2) (w 0x87c16f831910ca 0x29c44385650176 0x20bc0b389fe83fb 0x27cc447864113c2)))) (q (q (q (w 0x1bac37989390d92 0x6140c4818703da 0x2ec18c886503fa 0x21b40c18871101e) (w 0x60e0538887006e 0x27840ac8c2f105d 0x10bc302841713c6 0x130c252862d085a)) (q (w 0x60c02c80630fde 0x21f405d831910ca 0x60e0538887101e 0x130c0878c8710e1) (w 0x60c053888710fa 0x219201bc03710da 0x221c0c180370b1a 0x287c25e4037814e))) (q (q (w 0x43e0da8a3a814f 0x2cea0c1cad90ab9 0x3e20c3c31506b6 0xdc44541fd82ca) (w 0x87e2e584da806f 0x18ca132c2c705fd 0x4c2134c6190626 0x21a40c28a2912d6)) (q (w 0x1cf43a14131806e 0x16b4441867f081e 0x85c00288790ca2 0x1892002c6371116) (w 0x291c4da87c30ad2 0x188c002803710d2 0x114c26489b50f86 0x12cc25a8a4709ba))))) (q (q (q (q (w 0x62c0c487b701ae 0x16407803710d2 0x616234824b0955 0x203a002c005110d) (w 0x143848189948e 0x21a2002c03710d2 0x1d8435080370312 0xc446514005800a)) (q (w 0x4c4407418b800a 0x62e0c5886d0263 0x326a10bc4ef0ca9 0x2972137c6190626) (w 0x4c443682f98c32 0x26d40c442fb800a 0x220c1448b110dda 0x219417d85650b0e))) (q (q (w 0x21c4098886d04de 0x1401b88690316 0xde2e68ada800b 0x149a098c29114ed) (w 0xeec0aa418988f6 0x2a7a047c08f0317 0x26e425942fb858e 0x11a61a28b1886fb)) (q (w 0x17ea23dc5b50cb1 0x302253c5b30942 0xd1416a40c189d6 0x117c5c344db8d42) (w 0x18ce616881a8a87 0x2b22394c30b139d 0x15a456047438ad2 0x203e2c98b9c8fdf)))) (q (q (q (w 0x2c22065c0cb0d25 0x159c59e46938ade 0x1f4e0ae87d2905f 0x2da2425c6411189) (w 0x190459648658ad2 0x15e221805690d3 0x16aa436c309155d 0x186c5d545ab8b26)) (q (w 0xb2e165881a90e3 0x2ba43cc0d9145d 0x186c50e40af82e2 0x220e0b98b0c90fb) (w 0x1a62443c56b1615 0xdc44414699889e 0x229403888049107 0x229403588f89117))) (q (q (w 0x223e0d58b7480d7 0x130244dc52b1415 0x745b344c189de 0x19640c28138918b) (w 0x235e46b8624830b 0x1fea4afcc010979 0x7aa3fdc1c7056a 0x15ac12982590d22)) (q (w 0x3212348c887038e 0x2d6a4b5c1c7056a 0x14f429d84550bb6 0x25ac0f587fb0f1a) (w 0x71c2b586bb0f36 0x67415a86910a56 0x1a4600288870b2a 0x2d4a31ec63d0e81)))))) (q (q (q (q (q (w 0x8c4348863d08aa 0x1e3429e853b0bb6 0x2ed417680150ff6 0x71c2b581eb110e) (w 0x169c2e445db8a56 0x143d185950df6 0x1e6e0d182d88c7b 0x18ba3d1c00517f5)) (q (w 0xb6a4b5c6190626 0x13741a284b31372 0x4524c9c6510ca6 0x4dc09c800f02ea) (w 0x20e2231c4630376 0x13a44d749b989de 0x161c52e49ff8c86 0x282e27789af0c0a))) (q (q (w 0x149a50ec30d1335 0x1fe426e8a1f894a 0x3cc0ac81650966 0x1db43b286cb12de) (w 0x2bea516c83901a6 0x137402c840702b2 0x147421684270a4a 0x12f420b84f50946)) (q (w 0x34c2618a2d097e 0x20642c38a0b1072 0x28b62c4896a9417 0x3ca517c61b16bd) (w 0x171437f49419282 0xae415b86670d2a 0x169c29b82d90bfe 0x28ac2ae4537800a)))) (q (q (q (w 0x291e57989209457 0x19623bfc9050efd 0x1dfa538c5b506ea 0x2ba253bc4e509d6) (w 0x27f42e682491902 0x19442d9877f0a06 0x24144eb8a7712a6 0x73a53bc64110f6)) (q (w 0x11742554a93808e 0x1bf43bd8500953f 0x2b1647f891b155f 0x2b262df867f0bc5) (w 0x37a567c2bd05e5 0x37e00286890d7e 0x316a35fc22f0351 0x311c25e4a97952e))) (q (q (w 0x4c00e801e95b3 0x148200fc8010032 0x13bc32b41898312 0x1284276852295e7) (w 0x2bee1d9836c89db 0x1a84584c7870f9d 0x35c31287cd0f86 0x17a411885aa9617)) (q (w 0xb0452f42318bc2 0x2c360b58bda94bf 0x1ebe3d787c50c41 0x14ec22a85a7132d) (w 0xbd23e2c0050a7a 0x13dc3334b11873a 0x13e425e4b2d8c72 0x51e0a38668967b))))) (q (q (q (q (w 0x1427b84fb132d 0x24ce15b8932968b 0x2d4e45885b90ca1 0x3fa5afc16101ed) (w 0x143ee40ff800a 0x2c060028b008fbb 0x1a22480c0051201 0x140054689800a)) (q (w 0x1a36002868c8017 0x1a3a34bc0050d2d 0x1434a468f800a 0x1bfe00286fe8d2b) (w 0x1bea380c0050e01 0x1435d46fb800a 0x1af600286bc8d77 0x265a10dc0050435))) (q (q (w 0x145d24997800a 0xd66002835896cf 0x2de25a1c0051685 0x143924b69800a) (w 0x1c4600287108e4b 0x1f625bcc0051745 0x1463b47d9800a 0x1600286dc970f)) (q (w 0x286a36ec569118d 0x11542d44b9d81ae 0x674295889b0a76 0xc0c0e8822a9137) (w 0x2e8e30286110c8a 0xf401c8115026d 0x159c0c1400f801e 0x1a9208ac52b0b7e)))) (q (q (q (w 0x60e03381378d12 0x2e9637d86e5039d 0x19b25d5c61713f9 0x13246474bcd89f6) (w 0x2f664b787070966 0x17c25edc0d31281 0x10f25fdc5b3093a 0xb143dd4c018d2e)) (q (w 0x2672551c2e31546 0x30461e288130eb6 0x30b6268848318f9 0x1ab42328bb1149a) (w 0x20445e4836b12f2 0xba25d8cba11046 0x18940ca87c317f2 0x182c30b882710ca))) (q (q (w 0x2f24608856b1762 0x1ab426e88111046 0x207c1b589790b46 0x29346168b029763) (w 0xdac4bc86ad08ca 0x19045528bb097f3 0x139463e4bb186d6 0x18042ae4c1188ca)) (q (w 0x1c6c4ec82f3185b 0x71c3e687c1188f 0xf141f6875b0c4a 0x61c1574c7786d6) (w 0xfa41208afd0456 0x2044411817f18ee 0xfa6412856d06d6 0x25bc0f58b270965)))))))) (q (q (q (q (q (q (q (w 0x71c3e687c30dea 0xfc43ad82710c4a 0xdac1e283e907de 0x20942b6860b09ba) (w 0x25e42de8c110ba2 0x1ab430d881706d6 0x2fe430b88271762 0x17462838c7c87d3)) (q (w 0x11941f4867909a2 0xfa61b589790d5a 0xba4593c0c501d5 0x17444fe4bf98c16) (w 0x119426e8bf909ca 0xdac4bc82470d5a 0x207c5d888250ae6 0x20441f483a718ae))) (q (q (w 0x145c1fa45d19046 0x185c4fe83170c62 0xe9c12085d1104e 0x25e4411881107d2) (w 0x2a44318424186d6 0x10a22e8c36b062e 0x2a442a18a9b1546 0x2a461b5882305d6)) (q (w 0x1d6c3128b9f110d 0x159c2e888271522 0xf1463e848108fa 0x209435684650c82) (w 0xdac4bc82471762 0x20441d38c57103e 0x90433885bd1046 0x13941f483ad102e)))) (q (q (q (w 0x1a7c40b42418d5a 0x17ea1f4c37f075a 0x174625184658b5a 0x205c15a819d05b1) (w 0x209c40c831112ee 0xde01b8a4c8ce3 0xce10580330409 0x4e2548c6110ca1)) (q (w 0x250254dc24b0492 0x88c1bd4aa382c2 0xc2c5134223843a 0x23a40e88a16944f) (w 0xedc33e48e985fa 0x2e7e1a78c5c942f 0x2a9a5d8c68511c5 0xf84553c59b0b42))) (q (q (w 0x2474133885a87c3 0x1a7c46583ad0756 0x1d843ab871b126e 0xa944504bf986fe) (w 0x128c2f84c119222 0x194a62ec59b0b3a 0x27e263bc59b0b42 0x71c5034c858c16)) (q (w 0x15b42b88c10940f 0x321e06b80ea9823 0x3172647c15f01ed 0xf945534c918afa) (w 0x12c620384b09927 0x13ec2288b57091d 0x2b2425e85e9165a 0x2d5e47685910b7e))))) (q (q (q (q (w 0x29fa64dc6cb01e9 0x167433c8ca789ea 0x247433f89d09953 0x22dc26e80db1952) (w 0xdc41b586511082 0x32a62b7859b0b42 0x19e4655c4f50979 0x32a448c4cad8b3a)) (q (w 0x324c48a817f07de 0x89411082af07c2 0x22844828c911222 0x32462c080ba855f) (w 0xabc48c8c7707ca 0x185c33a42af920a 0x19e427a8a9687cb 0xf841f289151142))) (q (q (w 0xf9615785a10b3a 0xb541ca82370d21 0x24e44da82b5140e 0x1e1c29d86eb13b2) (w 0x15ac295819d0dda 0xbfc603830085ab 0x2986530853a8d23 0x89448c8b9718ed)) (q (w 0xbd43328ac0952f 0x1bac49c89d913d6 0x71c2b5806303de 0x2d0460382fe9953) (w 0x19fc5ab4b418582 0x18c40082a91222 0x2284157856b04e2 0x2b62603c3e5123a)))) (q (q (q (w 0x301c4114caf89fe 0x24dc4a287b103e2 0x1f343e087c90dea 0x6742b582710c4a) (w 0x2a5c45b88a1055e 0x301c6518914980f 0x328e16a81ea980f 0x67460388cb038e)) (q (w 0x15ac1388a97116e 0xf9448e88a1055e 0x34442042af9926 0x24dc65643e591ae) (w 0x210406d82d70e12 0x232c1a28371056a 0x166c526861b0ca6 0x24642d0859d07c2))) (q (q (w 0x235e526891887c3 0xf861f08a97116d 0x2514527ca4f05ad 0x18843e687c10d42) (w 0xdc445b884101a2 0x16843298345172e 0x16fc48c859b044a 0xa94488867f1822)) (q (w 0x301e1f0891d055e 0x1d14658c04b0d1d 0x133c245855d0ab6 0x180415c807700e6) (w 0xb5c095812712ce 0x1a8436989d90f62 0x18843e687c10f92 0x22dc42080d102ca)))))) (q (q (q (q (q (w 0xd145cb837109ba 0x8942d086530ca2 0x2464476859b0b22 0xa8c00f8271180e) (w 0x16fc2208447088a 0xa94488867f1822 0x208c1f0891d055e 0x1ce2b280ba803f)) (q (w 0x2454093c4c312a9 0x7e1578c93003e 0x24642cd85a10ca1 0x30e42a242af89ba) (w 0x166c11083e18a8e 0x7cc2a344458b3e 0x122e2ce88d6888f 0x17c246bc34505d1))) (q (q (w 0xab42cd859d0952 0x8941108c078556 0x324e1a28aa69823 0x7c46e827107ba) (w 0x31363408c4c9967 0x894482897b0a8d 0x25ee2cf859b0452 0x210265ac2b305c5)) (q (w 0xd3c65bc91915e6 0x16841ea83451973 0x11c45eb89969977 0x17f431c8451046e) (w 0x2b242f48b9b0bfe 0x16442b685bf127a 0x276449c827111da 0x7c46e838b128a)))) (q (q (q (w 0x32f60b48cb688e3 0x11c448882a71002 0xe2c62683db068a 0x2374138859b0b42) (w 0x1ec43e68735003e 0x168465e44718f92 0x2d5a65ec3450b36 0x200415389110ada)) (q (w 0x32fe4a2893704e2 0x23741388cbd07b5 0x9c465f83d5003e 0x1f3439a801f11ba) (w 0x2d5a65ec7c90f62 0x15b44a2893704e2 0x33060b58cbe96af 0xf7400f88dd1046))) (q (q (w 0x330e00f88dd04e2 0xd142cd85a11971 0x33160628b709973 0xc2c4bd82e50ad2) (w 0xd141e38cb9116e 0x232c65e88231986 0x1f2439a87b108e2 0x182c00f88dd0f9a)) (q (w 0xb940fd82e888e3 0xf1c41180f3018a 0x32f600f88dd068a 0x216c2ce850b0cf1) (w 0x186c465837f0712 0x188c3e08471123a 0x32da238c01f11ba 0xf541a2882302ce))))) (q (q (q (q (w 0x166c2d0847107b6 0x188c3e6873504e2 0x2e92238c01f11ba 0x33041ee4ba58b4e) (w 0x1cd413888231972 0x1f243d887c10f9a 0x32de00f88dd0c46 0xdfc65b86751239)) (q (w 0x196265bc59d0b42 0x32e6420891909de 0x9c42cd8cb71975 0x237431187cd0e6a) (w 0x122a65bc471003e 0x237413888c308e2 0x187c3e68735003e 0x9c4461448b8ad2))) (q (q (w 0xbfa65dc01f11ba 0x3134465830b0582 0x1cd4245891d1976 0x9c42b4861f0f9a) (w 0x22dc238801f11ba 0x2964181448b996e 0x2f0a52cc30b0582 0x27ac0b584f5197e)) (q (w 0x167465e882315ca 0x1f3436587c104e2 0x15a430f87c90f62 0x2f0e00f88dd12f6) (w 0xe2c48e850b0cf9 0x19f62ce85a106fe 0x2f0c15988750f99 0x15a430f8a591196)))) (q (q (q (w 0x32dc45b897b0916 0x207442d867d08e2 0x29644658bc30566 0x11c400f88dd0916) (w 0x15a430f87cd0e36 0x11c665b88b712f6 0x122e11982370a75 0x11c43428c5d1221)) (q (w 0x18b2238c01f11ba 0x16844fe86510a26 0x19f630b859b0b3a 0x21d623889151232) (w 0x296623884c31229 0x320a4aec95d07a9 0x22dc06b82b5055e 0x232c1c586350632))) (q (q (w 0x247452c88dd04d2 0x7c238891510ea 0x67465142699046 0x2c02157c56b038e) (w 0x1052238c2b70572 0x167c2cd84410a8e 0x7c1348c1090eb 0x29660cd81f084d3)) (q (w 0x12fa09bc13700c9 0x59c4204bc38836 0xe2442d4c1189de 0x19e430d850b1196) (w 0x16742d0837f0cea 0xcfe19f87cc9907 0x232c30d8cab0ce5 0x320c2ce85a1067e))))))) (q (q (q (q (q (q (w 0x1f0449b801f11ba 0x328e2b288a10c4a 0x16841ea83450ca5 0x237464182710b36) (w 0x18943e68735003e 0x320e48c82690aca 0x320c342858b1221 0x9a400f88dd1946)) (q (w 0xab42ec8a8a9907 0x320c48a858d196f 0x9a400f82250442 0x32ee38d82f49907) (w 0x89400f8221196d 0x32de134858d04d2 0x2da265ec60b05c5 0x137425784b30812))) (q (q (w 0x15f448281770a46 0x106427a84f70042 0x12fc25e84490836 0x23b42c880e901ce) (w 0x1cd40b38cb28893 0x9a42b286270f9a 0x237465b89150d02 0x2da6641891d003e)) (q (w 0x1684659c9e11231 0x2da64118b691082 0xa9c192844905f9 0xf741bf816b1002) (w 0x1cd41388c9307aa 0x24dc3e1896f0f9a 0x1a042b286210f82 0x247419e885b0bde)))) (q (q (q (w 0x237465b89151906 0x2da41348823003e 0xac404d8b568893 0x1f243d884491222) (w 0x89411086210f82 0x245434082690aca 0x247400f88dd196e 0x32fc3e044499906)) (q (w 0xac404d82ad0c4e 0x15943d78221044a 0x7c46e868104d2 0x320c48e8cb7122a) (w 0x26c2c582688137 0xe2c65d87cc8137 0x228431085ef838e 0x159422488cb0136))) (q (q (w 0x32dc48a868104d2 0x320c48e801f11ba 0x13c0fb81d88137 0x166c0fc8446809f) (w 0x15320fbc09b0b3e 0x2412134c1f903e6 0x15a445081f783ee 0x104c43a44478ae2)) (q (w 0x208a134c1f304d2 0x32e2224c407184a 0x166c4e588f1068a 0x7c46e868104e2) (w 0x33141754621888e 0x272c3108345116e 0x5ac0f981f504e2 0x244415388011046))))) (q (q (q (q (w 0x6fc0fb8ac10b7e 0x187c3e089d90136 0x7c46e8681088e 0x67465988b683ef) (w 0x2a404281eb0b42 0x228419e885b02ee 0x1f3437a8271037e 0x237422386810c3e)) (q (w 0xaac02782ad0952 0x8842208053003e 0x8940fb81d9001a 0x21d42a640858136) (w 0x166c04289050afa 0x7640068221055a 0x22840f58195044a 0x1bd4138809b037e))) (q (q (w 0x7dc340861f0f9a 0x216223801f11ba 0x301c04d859b04d1 0x76600f82250442) (w 0x8840fc857d0559 0x76404d801f044a 0x7de0fc8ca283b3 0x26c342891118ba)) (q (w 0x7c46e8085123a 0x24740fb809a84d3 0x1ca40ed4085810a 0x1124006803f116e) (w 0xab4252842b082a 0x9a40428c5d0562 0x1f044ec8743082e 0x76448285690c4a)))) (q (q (q (w 0x13c0df84410442 0x13e00f82250136 0x7e402780bb1229 0x2452042c09b03ea) (w 0xab42ec804f1516 0x7c04282250442 0x89400f8c06809f 0x7e0278221010a)) (q (w 0x13e509878f1581 0x1c24042c9d90d25 0x2414068819d05b6 0x111445088231082) (w 0x2a5c18d8371116e 0x167400f85f31222 0xd1417c88cb0b36 0x246433e891d18ee))) (q (q (w 0x13bc61988408137 0xf5c39786c51046 0x166c3288c77068a 0x26c46e838b0b42) (w 0x19f448e82f91196 0x304441141d99232 0x26c46e868303b2 0x2464328867d123a)) (q (w 0x7c2f989110b42 0x19ca04dc59b0b3a 0x16742d086170a16 0x26e04d80ba83b3) (w 0x1ba20edc285132d 0x65416d41f58d2a 0xfcc5fc84b283ef 0x7c31880db0a36)))))) (q (q (q (q (q (w 0x16842cd865109ba 0xdac45b83711082 0xdf416b41f998ee 0xd1442084dd01b6) (w 0x16842cd865106e2 0x7e430c88cb056a 0x246463b836b116e 0x22842c6809a83f3)) (q (w 0xaae545809a84d3 0x25fc1c5899b1195 0x277448e86830b7e 0x237415582890986) (w 0x1caa156c26903f2 0x2161ee88cb010a 0x31dc31883450c32 0x7e446e82ab0512))) (q (q (w 0x24644ee891d04d2 0x2f1a134c4c3120a 0x2374341891d0c2e 0x9a2158c2ab03f2) (w 0xab427a82b10b02 0x13bc32842698136 0x2464156c59b0b42 0x11064fd8a788563)) (q (w 0x9a40b382b11081 0x7e641181f911ba 0x247433a83df154d 0x168404d81f90c52) (w 0xc341bd42698b3a 0x7660ec82ad0786 0x8a4112822112f2 0x18a448e86750b36)))) (q (q (q (w 0x16742d0809b03f2 0x31da134c91904d2 0x1a4c48c879909b6 0xc4446582b504d2) (w 0x22dc18d88a1033a 0xac615581f9062e 0xac41e1c5811209 0xab41bd42b18136)) (q (w 0xac411482210632 0x212222c1f918ee 0x21041bd8167061a 0x9a41148221055a) (w 0x7e463b83451046 0x237422288a10512 0x26c1e182ab0562 0x76452640859232))) (q (q (w 0x1a0c48c891d12f2 0x8942ce822111ba 0x7e4314859b0452 0xac415580850136) (w 0xd141b883e4810b 0x17da04dc085122a 0x7c2cd859d0946 0x32407a41d99222)) (q (w 0x67c206853c83f3 0x72420d8742833f 0x8a627d843c844b 0x23d2134c4dd0ca1) (w 0x6e42a5840701ae 0x8845798377116e 0x208c2cf859b0b42 0x21448a88a10af2))))) (q (q (q (w 0xe145cd41b983b2 0x70c247874f0d7a 0x20bc3f785a708da 0x259c22881b9120a) (w 0x27642c885bf1592 0x1f243d887c1128a 0x245433f85790c4e 0x7644508289010a)) (q (w 0x59c420801f00da 0x5ac40084a502b2 0x1a642f5401f9046 0xddc579406d8b4a) (w 0xbfa0dcc59b0b42 0x34c4e84221837e 0x2bcc32b884109ba 0x21448a859b0b42))) (w 0x1cd400f83dd068a 0x15e441186270f9a 0xa2404289150cfe 0x7e48c81d91142)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(3,262470492037476321796196261893),(5,1805979735667294212),(7,544759510679549850211432243333),(9,1053962173398220933),(10,1491011),(11,10940039319),(12,1053962173398220935),(14,1053962173398220947),(15,129203891593281),(25,8560118009301034123397),(26,1044953874766020741),(27,5172640920948884651417298712109218),(29,108313439240333),(39,33249297417062336535273510),(40,1076487868787589316),(42,1914090321752113190),(43,62871780369240584889786503),(53,9150242661430939549736),(54,1032553218662287141958863921200),(57,16711614569),(66,2040043),(71,549700692256037300499918233735),(77,626468691391599228522592616473),(83,51680737902630),(85,13135149190774271000612),(87,4219216619733235869011128433573952),(90,1950086128187113491),(93,16712007864),(94,6752269531134546894999),(95,14631461015),(96,1139529466739392672),(97,7748447747163028619411),(101,1860015785242763283),(111,163423802254450952530827460612),(117,66527433555988),(127,2150128559605231334346751075393563),(128,911162558709727164256689332265),(133,1148536666195222673),(134,140204444623064),(135,9335097462319832539309),(136,4501446939737518915604),(137,170428463505449),(138,38690312209625145355517990),(147,16711614633),(150,8449455562006669271173),(152,62870599741582824055120008),(155,19948161548430509430849540),(163,115457138711703636341669943),(193,19948751844240868136501252),(194,626470203840285489743847989396),(195,1031430430090764457),(196,120960776265888),(197,67102135285160803283681422),(207,13134550210374361489413),(210,10773132750418941878276),(211,10773348923201055662084),(212,10773348927599370608644),(220,139103992979613),(221,1026915284316102788),(222,1026919682631049348),(224,28318010464902690997973752619012672195767316824068),(231,10846928735012546469894),(235,10330361346455935025169),(236,1925232),(237,18777495598732707710884520403124232238),(250,1328598175166021636),(251,1387199398966370324),(252,153933305765896),(254,10330307299411780313096),(257,6789194545579406041221),(267,139104999669917),(269,1806001728584532012),(271,1148550411701575856),(272,9076653869361651925031),(273,864795044384989340),(274,1612355193830449159),(275,631425893227580086235621040293),(276,123315119551120691390152770),(280,500916914047738640329096488782097111679042),(285,126034501461787381667758092),(288,1148557006153883672),(296,170427993694255),(297,1612345847981678639),(306,9076653871010986516646),(307,22952271903),(308,139105000063069),(311,16711606441),(335,9150454357554480742416),(336,8892384591956164354210),(343,4685927888524717457449),(351,14905230450026009223186),(357,4496556052),(362,10957937992465178337321),(379,1396183508611162150),(380,16712007863),(381,75564874335441879613825181),(382,855785096552431766),(386,70124486754712069675851909),(413,140204712624221),(414,69827109068831),(415,207262103035945),(416,120411020066971),(428,32038784983802034472189980),(430,8633945525139679756445),(432,8633927506343123763357),(438,1148555360443285663),(446,20737392660),(459,115457138711704185023717407),(466,8633945526239057166495),(467,9408893426020367302818),(475,9408893424920318804130),(496,71335183677961894102401192),(500,11438129849720591786008),(507,187468410421256),(511,887298196832829572),(512,13826056326),(513,14631461010),(514,124804368744580),(519,1459221259950268420),(522,125358017388676),(526,131957436039342),(542,15053020595190753755202),(544,4722938507100114632774),(560,8744801651410700206278),(561,37887460549781589250162963966414004372),(562,9335137996365947863216),(564,139095536541757),(568,262463237560108839246212947972),(573,1139543211641372845),(581,13134550210374361653293),(595,1139543212446818480),(597,1080994217999302828),(600,186930197921812),(603,631424987086829389200185622687),(605,495453140192837702),(608,1139543212245295261),(617,1878068121399910453),(619,1387141674270367764),(620,846777897162530837),(630,1085489569745600669),(648,9408965514404019552462),(662,1868003),(667,2341883671098708059431216075860283890906135945803072585732),(671,13134824933800324931652),(672,76473745600617077198487733),(673,125359158239381),(689,1062977070777794597),(724,1639371844329504812),(725,32946918338680239438708780),(733,1148524020133961878),(740,13503584177088541343790),(744,1139543212447015088),(745,139654084812974),(746,579414275993158908073238290580),(747,139654017433774),(749,886454532365473789395949920292),(758,1603347995045961795),(759,1697926882869567529),(769,235303676428338),(775,140203706269907),(793,22817562677),(798,980486596373007170792585642030),(799,1819523526945357882),(824,762626981446624902377776545812),(828,140203706269886),(829,869295344739147911),(836,1751936540138848260),(837,27985149972),(838,1769950938648330244),(839,1787965337157812228),(840,74355948497810652570960040),(841,13208440776057900425257),(842,1823994134176776196),(843,1842008532686258180),(844,27985059917),(845,414348759582015496),(846,576530577600528439),(847,170428463505461),(848,3547445),(849,2793769),(852,3252489),(853,3350793),(854,1148557007965921461),(856,3350799),(857,3481873),(858,3547409),(859,1878028534149185555),(860,1932071729677631507),(861,1751958533056086060),(863,10773348927599706152964),(866,3449113),(868,3514649),(869,3547417),(870,3219739),(871,3350811),(872,27807802878564067291856908),(873,3547421),(874,3547423),(875,3350817),(877,3219749),(878,1026920778719633462),(879,3285285),(881,3350821),(882,3252519),(883,3285287),(887,15532901661179784798246),(888,3481897),(890,3547433),(891,14757656497436332810258),(892,14352044320389790793794),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(897,14794766178158820032578),(898,14942340130748496445506),(899,229256362475570),(901,2531609),(904,767554863326405029256667119620),(905,31433842382079912250122248),(909,3547447),(914,311992928795602618697247981598),(915,3350847),(916,824258248953725061),(922,3547457),(923,3187039),(925,3252549),(926,3285317),(928,237502699683890),(929,1612355193830686758),(930,14610298737421724516418),(931,1837537925454839866),(932,3285359),(933,3318097),(937,3318109),(940,316946806270231605804997672980),(941,833265441161150488),(943,3514709),(945,2924887),(947,3137630),(949,468412848314703910),(954,80273342496875),(956,756685010740740136),(959,1026940575633997924),(961,864771401797632064),(963,3416421),(964,3481957),(969,3449191),(970,3481959),(973,11363649242107861958661),(975,170428463505427),(977,30225949706249592599789572),(978,138548264091780),(979,1143994578694602878),(984,3481969),(985,1080983771162443888),(987,227057339220018),(988,819735405523927094),(989,80273342496792),(990,810728206269186100),(991,631425893227580087885358186656),(994,3969686470582679748221268326546125840978395172),(995,120960775880799),(999,881506399244266231986032812052),(1000,38690090808144070703448096),(1001,2398324456702026702877),(1002,107598382910851808959569961),(1003,126034354072493372836585513),(1004,51177427936563469212387987540404125700),(1005,2596462902913799258717260348112944),(1006,51177427936563469212387987541813526534),(1015,1612355194434920486),(1016,1117012568181407864),(1021,238047958835241),(1022,15385071003414905503780),(1031,15053034108739421585474),(1038,1396151622304153631),(1047,1612358493171130438),(1061,77078282130749907755303060),(1066,15975456864322929950752),(1074,66527702065188),(1076,140204712763580),(1078,72846414577303249390682272),(1080,631425893486019173392735183010),(1084,30528771416412520993398789),(1086,631420150387174527681011482786),(1088,5132046386041928847735396098187420),(1089,5132029043999939549621778342191249),(1091,1612349146516611113),(1093,1116968032187777040),(1095,9334921796642577686697),(1101,901327947130241644524191711273),(1112,9335178533160573698252),(1121,11806776465076047544368),(1122,8634058124478226407589),(1131,815249400095998013),(1140,5172593862300327173842513933123734),(1143,38690090808144070837764128),(1144,316949223900316223354356105245),(1146,66527433359380),(1148,1116972980930379896),(1150,1085486270741029000),(1152,484579372508127609298420768501293839138852),(1173,1080963974248079414),(1174,6936804533563372576901),(1175,107901352276055761768742960),(1176,881489781753121847771413585988),(1177,1387141674538803225),(1178,1387141674270367769),(1179,3383639),(1180,3383607),(1181,279253417023766553),(1182,14093884496544566616126),(1183,38485054660628),(1184,51679194193940),(1185,1062970470419120180),(1186,3383679),(1187,6936791021115222950025),(1188,576530575452987423),(1189,1067452075250319412),(1190,138549270151198),(1191,1612349146718314566),(1192,14563606552),(1193,140204712886460),(1194,136903694680233),(1195,8117540284314816872607),(1196,1116981226327506974),(1197,22884892742),(1198,11400664334043095466032),(1199,1540371277072482494),(1200,51681744683028),(1201,14093884495993535733819),(1202,1148557007965823149),(1203,111225898316026438419611696),(1204,1544791853369966630),(1205,136904768413865),(1206,9408668240540568117398),(1207,3416405),(1208,128101158518808),(1209,1049444273005002792),(1210,833201119059836952),(1211,833231906056503320),(1212,140204713017532),(1213,1058473467928977508),(1214,170427993702441),(1215,316951037510537185169835950112),(1216,631425893670432554441829171358),(1217,16712081592),(1218,1112492474403037332),(1219,8633945523490613698722),(1220,8892199941622327484576),(1221,9335178522163913654413),(1222,1387138925356941332),(1223,132506051117216),(1224,1139543212245614780),(1225,9335178530949804883988),(1226,828761849185280148),(1227,262470492037476332793191841836),(1228,77077913407565104177053858),(1230,8892199942722308997289),(1231,1139548159443738805),(1232,139104998891581),(1233,14942340133497141215263),(1234,4722911448664683872276),(1235,1080962875139153972),(1236,5172640921855320734684142732902562),(1237,1396151622304178207),(1238,36574175475913290428973073),(1239,1139548159443640477),(1240,76473192157747075364536482),(1241,1139511872942645421),(1242,3416373),(1243,1139543210634739869),(1244,1139532214645030940),(1245,1535756613347213332),(1246,306273915075067924),(1247,3984965149814424109076),(1248,3837377684774584614932),(1249,9334881264245931221140),(1250,7010591510958125162646),(1251,1044936279962443912),(1252,139102986403949),(1253,4722911454162711871520),(1254,6789217068525546537093),(1255,6789226077374068719749),(1256,576527279736979476),(1257,1144052852475240513),(1258,70376864907284),(1259,1148557009711145167),(1260,3383655),(1261,9150665995397530320961),(1262,140204444418232),(1263,118761215754333),(1264,139104999612573),(1265,8634049118378147750048),(1266,8117436686676624883860),(1267,9335137996364538290345),(1268,9335174025162094248093),(1269,3383390),(1270,279253417023799316),(1271,8892199939422498898056),(1272,1121498015665127448),(1273,11437553318590417354790),(1274,67102393593621030745907350),(1275,999920077515530397),(1276,846777897163571333),(1278,1148557009711120606),(1279,139102919237789),(1280,9335106447525834768546),(1281,262473514794756239832709087236),(1282,1031424932129874068),(1283,1396149973036736553),(1284,9335106447525364908189),(1285,9335174030108285902912),(1286,12544848947193273139292),(1287,3514711),(1288,2547782),(1290,89464680070542517336350758),(1291,5172633493308538258687149508755618),(1292,869299193499615293),(1293,316932297389292598356305248276),(1294,136903694672053),(1295,120960775880849),(1296,1950076232515354632),(1297,631420150387215060626339782813),(1298,98966515687445),(1299,846777347407683748),(1300,1387138925356941337),(1301,108210298332288148834803750),(1302,136905372393641),(1303,1148557008100057247),(1304,96718788228420168440864793),(1305,1387137825643986969),(1306,846776246755033139),(1307,2941249),(1308,10367646665915360477216),(1309,9335097462319832473764),(1310,22818627604),(1311,9408663734191356371094),(1312,37385543032852),(1313,38486598369318),(1314,50579682566164),(1315,1144052859924390009),(1316,38688024574640083901292564),(1317,1396151622304055327),(1318,1148557009711120574),(1319,7748643078349450092307683752714260),(1320,1396185707835744309),(1321,70377267453983),(1322,22818234460),(1323,139102718107808),(1324,89464347812967061796225029),(1325,2398346975800010727444),(1326,16712122600),(1327,846777347407683732),(1328,267426484283635801780595769380),(1329,76471679362599595298521236),(1330,8191196642473344655502),(1331,14093889002893577035807),(1332,579414275993158909172884177041),(1333,945894393560854487196217425982),(1334,579414276066945884368210755729),(1335,819740897712480277),(1336,1139543211641315501),(1337,5172640917321664286063109030035616),(1338,7121271975400449630368),(1339,9408979023553701380196),(1340,14093889002893577429086),(1341,572024230268092478),(1342,10604437637),(1343,6308986900),(1344,869298644079460514),(1345,60480119423014),(1346,614075085788296581294037450872),(1347,316946806270231605805400326182),(1348,579414275845580449135289696413),(1350,596757828217290738655873466527),(1351,139654889455711),(1352,139104060407987),(1353,10846928735012546469897),(1354,8590925918),(1355,15772164277),(1356,70376865202270),(1357,8744747577974843482260),(1358,70124745022643199228035236),(1359,1080994217999343788),(1360,9408708773487305965734),(1361,423374101181308948),(1362,1139548160853319868),(1364,1022420481855627428),(1365,8121024579),(1366,132507124932784),(1367,311992929939422357805041467422),(1368,8892199939423304261792),(1369,125733008115371542095659088),(1370,67102393539577835217404049),(1371,614081130122138649675026276472),(1372,9076874545743393079471),(1373,9408978989464948195503),(1374,9076626847213997645974),(1375,5132071146352543551689834926194838),(1376,1612349146718314534),(1377,67102172214685994126139542),(1378,76771438552926975259410462),(1379,869298644078583836),(1381,576530579479601183),(1382,1080943078694789144),(1383,170427993604115),(1384,8781650092015765151889),(1385,631425893227562073486848860322),(1386,1135039057156775977),(1387,70729281719427358610702495),(1388,8121024606),(1389,9335106449725394895010),(1390,8449437547608159887508),(1391,7121271975399778410646),(1392,1080969466973855761),(1393,118757993996381),(1394,4722911454162846089248),(1395,1540349833776758920),(1396,77078097884006443725979810),(1397,1144046255405473857),(1398,1135039056150732865),(1399,9335115476717939490980),(1400,631423777607526361175199858847),(1401,1139548160517439645),(1402,5132029054578151165235470724776096),(1403,41210692803473677302574517615045353620),(1404,414368551261118484),(1405,1148555360443310239),(1406,76473671863186975331123381),(1407,27984953364),(1408,262463237744544753136515039236),(1409,1148557009710989502),(1410,76472970796818191319736488),(1411,13208364209916231475241),(1412,1032535084037082625523725967380),(1413,36573991008492343938850841),(1414,96718788228420167769726993),(1415,13577380161132121882672),(1416,1396185707164516383),(1417,3023129),(1418,238046415101960),(1419,22818234436),(1420,139100838273117),(1421,153935184920601),(1422,869299739899117598),(1423,153933775577107),(1424,869298094457921700),(1425,76473782543651419803058348),(1426,846776247694557221),(1427,81921737293916),(1428,139102986404027),(1429,1387212592770359321),(1430,1720445434923434075),(1431,981897982156210240),(1432,7464243680949863555151115881676837),(1433,207261633232903),(1434,1144034165945630846),(1435,22818824212),(1436,1148524020469465247),(1437,8449455565305607004329),(1438,22951976991),(1439,58337607596435821894566047),(1440,609124837009795012066576548008),(1441,14647975838707683164185),(1442,314468810017930061361778638892),(1443,111225898343048036049813584),(1444,8892393620597372231855),(1445,869298093987987519),(1446,14093889002893576904751),(1447,22817767491),(1448,74960485212607560323203220),(1449,9335178533160036696237),(1450,33853944744784538091667505),(1452,1396185707433091110),(1453,1639371844329504817),(1454,869298094457921684),(1455,1261043631872221192),(1456,846776245680496677),(1457,1603340298196131876),(1458,1139542110049312935),(1459,14905446628855839596585),(1461,1612345847780728911),(1462,106115557138460),(1463,1139516820879220884),(1464,544992731664162836),(1465,1396220891536703526),(1466,1139516820879220900),(1467,13134550210374026240036),(1468,2576128490155799620174094440783916),(1469,9335043396581295685780),(1470,9335043399330074755220),(1471,990891432280416320),(1472,13134568226422339960883),(1473,107598235323386772811522116),(1474,703169589535524665697258078220),(1475,1842008535035191302),(1476,2941239),(1477,76473671809121789301661864),(1478,89464347758918367367462917),(1479,89464348029139843910148101),(1480,11437229051169969840137),(1481,15680200863405396246536),(1482,257506036793989633953746812936),(1483,106115557138606),(1484,1603340298196131908),(1485,14093889002892771704891),(1486,316932297389292598356305248281),(1487,1387144422915194909),(1488,1148557009375109293),(1489,5132071146352543551684886922543254),(1490,18777556485582550582353904863763816454),(1491,626472620363583494314794393748),(1492,7121289989799294664879),(1493,1148557009912447198),(1494,38688024583653880225800212),(1495,626468995135826796303411855517),(1496,1135012667871666289),(1497,13245230645675735433224),(1498,1612344197237891113),(1499,1117025213370474616),(1500,626472622171531067616874700920),(1501,1139543212245352635),(1502,626473226634512921529914081442),(1503,9335043392731864080532),(1504,14094388903002306756670),(1505,2801671),(1506,103366442524835),(1507,135255702618238),(1508,631425893486019157450353451170),(1509,869295895300300828),(1510,14093889002892771844158),(1511,8560316189677488537798),(1512,227053312335910),(1513,9408965512754818834591),(1514,140204444549336),(1515,1396151622304153647),(1516,69288565126371709874699922422316285972),(1517,51679194226713),(1518,74355948497810652570968233),(1519,1531279404817391621),(1520,153940822007828),(1521,118761148645535),(1522,210564664803378),(1523,76473782453559625508921365),(1524,77078356124919273377595554),(1525,1139548160853319900),(1526,1148557005818273957),(1527,103670111907404559657271376),(1528,122060287508573),(1529,8892375604549595537584),(1530,8634058124478226169896),(1531,14093889002892973293630),(1533,1139543212849692877),(1534,7121267470700773539880),(1535,92370185085062),(1536,262470492037476332790507159556),(1537,8892375604550803300525),(1538,6752265023136403062824),(1540,9335137996365948010660),(1541,1148557009912316094),(1542,3383366),(1543,69825162633236),(1545,132506990739632),(1546,708130115659372115452030607389),(1547,13245338775502938030142),(1548,76473782525640317143990434),(1549,1603343596999450660),(1550,132506051084448),(1551,186923352809492),(1552,8590925894),(1553,8590925891),(1555,70376864899125),(1556,1148557009375502556),(1557,1261037034802487321),(1558,1612349146717904934),(1559,38485054693401),(1560,2801731),(1562,153935990202393),(1563,999920078052122781),(1564,887308094182588581),(1565,306277763567206420),(1566,1148550411030347951),(1567,3088454),(1568,139100369084573),(1569,71335183677961894706487477),(1570,27649843304),(1571,15976740414958695014438),(1572,76473745654669071571681461),(1573,9335178523264364986522),(1574,96718751587136349269319728),(1575,71335183677961894706446504),(1576,22885113960),(1577,1085489570752233617),(1578,120960776274015),(1579,1148557008569901229),(1580,139102718107681),(1581,206716307021865),(1583,9334917296341484306460),(1584,1139540462862344349),(1585,1139548159443738781),(1586,1148557007965921437),(1587,8449478083853298245780),(1588,8121024582),(1589,140204712566941),(1590,136903694672041),(1591,188570405363762),(1592,292764215905869849),(1593,77077913407565106324799621),(1594,13134550210372281212969),(1595,16980467900),(1596,229265019519026),(1597,1148557009911931039),(1598,119860593524760),(1599,128657491894407),(1600,76473782516625421978943650),(1602,1112492474403037317),(1603,544992735690924057),(1604,3514462),(1605,2547806),(1606,51681207705653),(1607,1261024939771830280),(1608,16711983288),(1610,14831829012),(1611,14832279646),(1612,5679671446245890035720299403747348),(1613,238045945298952),(1614,136901547188393),(1615,136901480063145),(1616,16712122552),(1618,16711606453),(1619,14966030356),(1620,38387121262791736162459665),(1621,2801887),(1622,188033603035326),(1623,69827109388319),(1624,14647034586385428398084),(1626,846777897163456563),(1630,1112492474403037348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21040688b370ca1 0x2a5c45b8c7706e2 0x2464155c59b0b42 0x1f0c4b7801f11ba) (w 0x208c45085790c4e 0x21448a81d90cfe 0x21040dc88b6803f 0x1a1414483d48373)) (q (w 0xaac65688dd06fe 0xd1439a896f126e 0x31dc3e687c30f82 0x22840ec85790c4a) (w 0x247404289151046 0x245200fc919003e 0x29fa155c085152a 0x2a5c45b80d704d2))) (q (q (w 0x2464155868511ba 0x21448a859b0b42 0x6e2134c1d91046 0xfca0dcc0d701a6) (w 0x59427142ab861e 0x1c0c354877300ce 0x9c02484530e8a 0x3d44ea89d108e6)) (q (w 0x6e46108c1f01e6 0x7c0ee88ed0b22 0x1f34365891904d2 0x245431387c312de) (w 0x26a0dcc823010a 0x2a5c46588b7056a 0x247446e861b12f2 0x6e433f8685178e)))) (q (q (q (w 0x208c04289150b36 0x246413484f503b2 0x6e602484be8137 0x22dc0ca80d71325) (w 0x15cc482897b0a8e 0x168448c809b0aca 0x21448a859f0b36 0x7e00f81d91046)) (q (w 0x1a5a042c4a50a45 0xcbc081409b8096 0x9a622785ea83b3 0xab61c783850dfd) (w 0x1f72155c3ab0555 0x3182158c2db032e 0x17f42ae432f89de 0x138a1e1c5bf14f2))) (q (q (w 0x1bfa1f2c6f90ede 0x17407a44458332 0x112602581ee888f 0x11b623b846f0bd1) (w 0xab226dc16b1359 0x2d122b9c7d106a2 0x17a42f186990b4e 0x2c3c1c2838f0cca)) (q (w 0x192c1da83428b23 0xd84115801d020a 0x23404880930ef2 0x24600f88670582) (w 0x2dc2049c50b145d 0x46c1ea459b82c2 0x138a2cecae50237 0x8cc3e8459f886e))))) (q (q (q (q (w 0x7bc0f580ef0352 0x203c3d184ae8b43 0x15644b385e308a2 0x1a5434b86e10b42) (w 0x12f425f846d0836 0x1f0c4b787cd0dea 0x32406a87c1126e 0x1f243d886850512)) (q (w 0x2f0c34b46218c4a 0x103c26384ae8c4f 0x3082314c73f087a 0x14c5ff464b8836) (w 0x5d451f83bf02aa 0x19f61568bcc80a7 0xafc196832907a9 0x12bc40785388d33))) (q (q (w 0x11cc26687450812 0x1e1c4b784bd097e 0x18943e089370f86 0x1a3c34c87b70b32) (w 0x1f3439a86270d2a 0x35431287c1126e 0x2aac295864b0192 0x10245c184ae8a73)) (q (w 0x274c02988608d7b 0x20b2029c84711a2 0x13bc41b8849147e 0x148c0f781bf00a6) (w 0xf4c0ac816101de 0xacc15f832d0652 0x14e34086f50e6a 0x13343a284191819)))) (q (q (q (w 0x1edc25180528f1f 0x1f344f584f50f1e 0x1e1c29586bd059a 0x1a3c34a87c312de) (w 0x1f044ec822501aa 0x14e06480d30c4a 0x166410c86f70f6d 0xb3400580530433)) (q (w 0x89429580c901aa 0x14e31287c113b2 0x210c5758c6b15d9 0x243430d8a768def) (w 0x17223c7c8c71216 0x77c560874308ea 0x1e843d48b5b10ca 0xddc32c425384a6))) (q (q (w 0x20ec47d84dd0b46 0x258a23acb4f0bda 0x171c37f843d09ee 0x21940ef8ac10b2a) (w 0x1a543d0825316b6 0x894139827d0c4e 0x276449b847504a7 0x35406987c1128a)) (q (w 0x1e1c29586bd0192 0x17b631287c312de 0x15723a1c4ef177d 0x1cdc3b747af8b92) (w 0x307c23984e30a02 0x24dc34084bd097e 0x12cc229859b0f82 0x18943e1896f096a)))))) (q (q (q (q (q (w 0x138c26487b69003 0x189c34a87770d32 0x78456044c9926e 0x1be4411c59516c6) (w 0x307c23984e30ede 0x13240fc84bd097e 0x1f3436587351002 0xfe416689370f0e)) (q (w 0x12d420684b308a6 0x89429587c312de 0x132631287c113b2 0x2dc2400cb6b0979) (w 0x1326264883b82ce 0x263c4db850917e9 0x7c0ba837713fe 0x216e0b580669083))) (q (q (w 0x12cc26e8841114d 0x213431287c312de 0x2d5443248758b36 0x12fc0f48c1f08e6) (w 0x1b2c12981f9097a 0x25144ec89370f9a 0x12cc22983f90f82 0x1f0c4b784b5081a)) (q (w 0x20043a241e98c4a 0x24dc005868f0432 0x1294215480193b2 0x132414481e89143) (w 0x1326251842a83d3 0x217245bc6850ded 0x2bac57688cd0126 0x1aac03348cb8d0a)))) (q (q (q (w 0x21d441948dd887a 0xf9243ac1e91076 0x20bc2df8419165a 0x23b63e0894513b2) (w 0x22a42858a2f114d 0x228c46588ed120b 0x114c1fc883b10ea 0x166c426889f0966)) (q (w 0x18943e1896f096a 0x14c0f4c1e9112a 0x19e463987a480a7 0x274c07380e9077e) (w 0x7c276874311a2 0x211c517884890eb 0x21d63408875106e 0x21d4416874310c1))) (q (q (w 0x21940ac819500a6 0x84419485a907a6 0x13343db82bf065a 0x1f3439a89eb09ea) (w 0x1e8434a85d9018a 0x200459e84c50c4e 0x324069853908ea 0x7a406a89d9044a)) (q (w 0x1f0c4b787870d7a 0x1f0449b82cd0a56 0x7a42ec85ed0c4a 0xa24479825280a7) (w 0x1af402988b70a72 0x1e1c4b782cd0a56 0x25144ec89370f86 0x35406986250f82))))) (q (q (q (q (w 0x1122029c1e90192 0x84634b84bf00ba 0x140210cc5970431 0x13bc57b42538efa) (w 0xcf4426444986ee 0x11244a981751152 0xf1430e837709de 0x20cc062852f114e)) (q (w 0x14c0f4847581a6 0x7a620484ae80a7 0x221c56785951801 0x10340dc8539838e) (w 0x12d407a8c1f08a6 0x1f34365871b0966 0x30c44ec87c312de 0x24dc25e84bf08e6))) (q (q (w 0x21922f6c6250f82 0x165431e86fb0332 0x1a3c1c083870716 0x2764112833f110e) (w 0x17b406a80c90f82 0x12f425f84731862 0x18f631287c1126e 0x10340b581b911b9)) (q (w 0x3cc07a8c1f08a6 0x11cc61884b3096a 0x1c423a1c4bd097e 0x11d43a14875870e) (w 0x25bc3e08937113e 0x18943e686cb0f86 0x10aa029c0530c7a 0xdac62f44758b1e)))) (q (q (q (w 0x214c04988e48e87 0xcb415f48ed9182 0x24464f08836865b 0x1fe462984a508e9) (w 0x2dd401e80e488eb 0x2143fb403d96de 0x11d42718117007a 0x214403447589ba)) (q (w 0x208c37c876f08ea 0x18c20b847302b2 0x7e425f8b7100b2 0x137420388010162) (w 0x187425984b5183e 0x1b2c029852f059a 0x2b6427a89370f9a 0x67c3e089d9044a))) (q (q (w 0x25bc3c3852b0d7a 0x234a0fcc6250f86 0x23b45ae883718d6 0x25341f744758e86) (w 0x2c74468830916da 0x2cf427b847511c6 0x31406980c91002 0x8940cf86bd03f2)) (q (w 0x25bc02982cd0a56 0x276449b87c30f0e 0x7e656c86250f82 0x30fc3b784730df1) (w 0x12d42298c1f09c6 0x11d63e1896f0966 0x12fc3b7c04b03d9 0x1d0c5a8480180ba))))))) (q (q (q (q (q (q (w 0x20dc62082e89047 0xbaa48acb6f0e86 0x3140698195158e 0x235418484b50a7a) (w 0x25bc00a83f907fa 0x2cf41d043fd8f0e 0x199421e82bb0e42 0x1af4179868d04b2)) (q (w 0x89419f88870c4e 0x1f3438d852b038e 0x27643e1878712de 0x24dc25e84bf08e6) (w 0x32406a86250f82 0xda451a433f8bda 0x236c41f87b7032a 0xcfc2cc859716c6))) (q (q (w 0x7e42f680c501a6 0x1f0c3e0878707fa 0x2c120fcc0530c4a 0x1374453833f86d6) (w 0x1f0c4b7852f0966 0x225c44a83090c4a 0x2ff21fec05303f2 0x225c44a83fd018a)) (q (w 0x1ae21fec1f900a6 0x5940af81d983b2 0x1a5c033879f057a 0x6e421e86cf0d56) (w 0x3d460f8453081a 0x11cc25984b501e6 0x6122f6c4bd097e 0x1c860be84ef131e)))) (q (q (q (w 0x20cc1b488a709ea 0x12f42f680c501a6 0x1b2c4b7893707fa 0x1f0c3e087cb0e36) (w 0x227c44b86250f9a 0x14bc02981f91132 0x1e0c03480ae80a7 0x7e631b8666815f)) (q (w 0x11921fec67f0461 0x130449144658afa 0xc2456f4919921a 0x1ffa48ec8d110c2) (w 0x18c0ac8a03010a 0x3d45b8847300c2 0x13741fc8453097e 0x14c25984b5183e))) (q (q (w 0x1f0c4b787cd0d96 0x13d431287c1126e 0x23c04147ff95b2 0x41408387830456) (w 0x208c09a8039048a 0x238c0ba83770272 0x21cc46088531072 0x13bc4714039803e)) (q (w 0xe641c8039011f 0x84434b86bf1001 0x6dc3c142118dc6 0x238c07380e91046) (w 0xe621e844b0072 0x236446d88c110a6 0x2c0d48800848b 0x24dc10982190dbe))))) (q (q (q (q (w 0x18ec2ac86688427 0x2d9c1e581ed0dbf 0xf524b1c6e10d7e 0x6a43db82330cc6) (w 0x7bc0f886990aae 0x251434a86e112c6 0x24dc25f80f70836 0xca43db41a98426)) (q (w 0x18ec5cd83d70aaa 0x251413e8b67055a 0x198c2ab87b68aab 0x2b942d0869912c7) (w 0x3bc34a86e10aaa 0x6a634081a900ba 0x1cd430e8501048a 0x34c06284f50d96))) (q (q (w 0x2aac10882130f02 0x1f3437a80d50192 0x12fc23982cd00a6 0x2b6426387c1126e) (w 0x2ba122c6250ffe 0x8ac59784a500ae 0xb1408480830f06 0x4e40db81b50586)) (q (w 0x5d441182e5026a 0x214c41c88e306ee 0x15e00f88d910e6 0x34c062844b0bde) (w 0x914176832309ba 0x11cc26385010c3a 0x8443c08ad9097e 0x1ffc06a80c91556)))) (q (q (q (w 0x1f3437a87c1126e 0x138c16680530c4a 0x2aac108877701a6 0x24dc3ff80d50192) (w 0x18943e686f50f82 0x2b6426382cd00a6 0x9161bb8952815f 0x155641c88e311ca)) (q (w 0x2fac1bb86411091 0x5ec4c748239322 0x1e3c4118847100e 0xcac09f48238dee) (w 0x2d9c044838307ae 0x18fc3db408984e6 0x168434c83270aae 0x208c04487d115ca))) (q (q (w 0x1abc34a86e10c42 0x2d7c5a1805d00c6 0x1cd4109855502c2 0x12fc06986d50d96) (w 0x24dc06a80c91556 0x18943e686f50f82 0x155209fc4dd059a 0xe24089427389ba)) (q (w 0x13fc09f82730657 0x13d438d84c7015e 0x2b6425f847301a6 0x1f343e089370ffe) (w 0xe2057c0530c4a 0x236c27a861d09ee 0x18a201cc8c110a6 0x9ce280813f8866)))))) (q (q (q (q (q (w 0x11cc06980c50072 0x8443c08ad9097e 0x1ffc06a80c91556 0x1f3437a87c1126e) (w 0x18943e1896f059a 0xe646d805311b2 0x112c47184ef00ad 0x236c30e84f7087a)) (q (w 0xbb419182731072 0x31430e88db0072 0x2b6425f847301a6 0x32455582110f02) (w 0x1f0449b87ff01aa 0xb3402987cd0dea 0xe631287c312de 0x12fc36587350351))) (q (q (w 0x3245558213126e 0x1f043e686f501aa 0x25bc10982730c4a 0x1e0425f84730f86) (w 0x3540648aab0422 0x1f3437a87c1126e 0x17bc31240578c4a 0x140421d813e8353)) (q (w 0x11cc01c80570352 0x8443c08ad9097e 0x1ffc06a80c91556 0x1f3437a87c1126e) (w 0x1f0c4b782cd00a6 0x106c34440398c4a 0x23c2aa413f8e3a 0x2464424408f9072)))) (q (q (q (w 0x15f426443839252 0x18fe37b878f0aab 0x1bde2ab87470f6d 0x2b942d08699064e) (w 0x1cd431f80890fa2 0x101c20b80d30daa 0x1abc0318059167a 0x103c21a81611686)) (q (w 0x1cfc3e1896f095e 0x1a5437086f50422 0x24dc25f805d0c42 0x2aac06480d50f82) (w 0x1f343658b5f059a 0x13fc047832b0c4a 0x1c6c02980af0072 0x11cc3ff80d30f9a))) (q (q (w 0x18943e08937097e 0x1c84485403995b2 0x31fc3dc4089907a 0x7c09a81050a46) (w 0x27fc0db8173011f 0x214441b88d1122a 0x13d45b6808916ba 0x2002057c4dd078a)) (q (w 0x1f3437a8b3316c2 0x30b22d0c7c1126e 0x71c17a82f30cca 0x276438d80af0c7f) (w 0x12fc23984c70a02 0x24dc55582110f02 0x18943e686f50f82 0x32406980c5059a))))) (q (q (q (q (w 0x6dc04740af81aa 0x24544ff817309de 0x13d44688851106e 0x18fc5b68b5d078a) (w 0x10cc2808b6d0112 0x13d44ec871b081e 0x1e0439f84bf08e6 0x1f0449b8aab0422)) (q (w 0x12bc16687cd0dea 0x2bc31287c312de 0x35406480d3018a 0x165c5838212815f) (w 0x1f3437a82cd0b2a 0x234a109c7c113b2 0x7aa31fc8d10d5a 0x15740ca85c90502))) (q (q (w 0xacc30086ff05d2 0x44c17983990726 0x18fc2d08695038e 0x1c6c1098b6d16ba) (w 0x2aac10887a913b2 0x24dc16687cd0dea 0x31426e86250f82 0x168606480d501a6)) (q (w 0x18fc41b84ef11a1 0x7ba31fcb6d16ba 0x8ea34cc1ed0d7e 0xa045b68355164a) (w 0x180437f855d0b92 0xbcc1cc83930566 0x106c0e381130d2a 0x84c22a84570c7e)))) (q (q (q (w 0x276438d840f027e 0x8443d4873f097e 0x1bd43e089371556 0x12bc1e282cd0f9a) (w 0x168431287c312de 0x34c06280af09fe 0x35406484bf08e6 0x2be31287c1126e)) (q (w 0xe209fc2590741 0x14c56c87ff015e 0x53c09780a88073 0x2440c540af811a) (w 0x6d4083807d0456 0x24617481350272 0x2420a7c0270f45 0x24600f82c110ce))) (q (q (w 0x3d423980271405 0x84e60f818b897e 0x227c44c805315b2 0x1f0449b87cd0d96) (w 0x25bc25984b508a6 0x8ee01c86250f86 0x12d422982130979 0x24404142138966)) (q (w 0xba409c81b7036a 0x112c45384ef06ee 0x13d442681750582 0x96620d87a28123) (w 0x2e9c45342819132 0x18740488c05036e 0x156417a4091909a 0x1a041c58355828e)))))))) (q (q (q (q (q (q (q (w 0x11cc346877b0a02 0x24444a841b08af 0x227444c82810866 0x24dc25f84bd128a) (w 0xa342f54091912e 0x155403388a3116e 0x53c353844d08aa 0x2d7c02c80490d1a)) (q (w 0x227444c84070122 0x1f34365871b00a6 0x35406287c90f62 0x8ec06988330192) (w 0x1f0449b84bf082e 0x24601c88970c4a 0x11cc44f889907c9 0x16862638937097e))) (q (q (w 0x25400c8499090d 0x17843bc822b0b7a 0x42408281070106 0x210409a81391146) (w 0xcf4340884d02ea 0x254c0db81b51152 0x1164453837716a2 0x13742d0844b089e)) (q (w 0x219c30e8091095e 0x1f0c4b78053113a 0x20cc06287c90f62 0x12f427a823b01a6) (w 0x1f0449b84bf082e 0x7c01c88970c4a 0x32406a82808123 0x18943e08937097e)))) (q (q (q (w 0x25601c823b00a6 0x131c140c6270879 0x227c44c8095095e 0x32406a87c312de) (w 0x24dc25e84bf08e6 0xe411d86250f82 0x168633f8b46812b 0x229c27788411146)) (q (w 0x2264346877b0a02 0x229a2e4c84d08e6 0x172427f88a918d6 0x1ec422684550836) (w 0x12fc06480d50f92 0x18943e08937097a 0xe411d80d31066 0x20a2e4c0950866))) (q (q (w 0x2a6c29181b7094a 0x4e4453832f16fa 0x112c2e484af09ba 0x14c44e817d012a) (w 0x13d406287c312de 0x18943e08937097a 0x34c419809106d2 0x285201cc0390476)) (q (w 0x15cc57240539602 0x22f404988be8123 0x1c7a04ac8ab109e 0x62a10dc3570436) (w 0x8ee1fc8937116a 0x16642cb82b90f6d 0x8ec07a8213029e 0xfe460f8447126e))))) (q (q (q (q (w 0x8ee25984b508a6 0x18c0ac80850fe9 0x137427a80f516e2 0x1b2c3e1896f0966) (w 0x2dc21abc6250f9a 0x164c16d8475023e 0x1a841ab8b0b033a 0x8ec25984b507f2)) (q (w 0x1f3436587c312de 0x2b6401c86250f82 0xd5e29586bc8477 0x111e59e84f70129) (w 0x111c45a88af0501 0x25bc25f847306ae 0x1f0449b87c30f0e 0x18f406b80c90c4a))) (q (q (w 0x15ce1b88720888f 0x14bc22388ad117a 0x35c51280c509ea 0x15e06b8057088f) (w 0x190432886211295 0x22bc02b84ff117e 0x111c45e8a2509de 0x22bc139405781ae)) (q (w 0x28c2139c781116a 0xd14139894b0d0a 0x22fc32089530ca2 0x15c25f84730352) (w 0x25bc39a88bd09de 0x111c1088a250f86 0x1f0449b80d7115e 0x32431287cd0dea)))) (q (q (q (w 0xe406b8ad9115a 0x4c04140578476 0x16dc3218491094a 0x195429181390496) (w 0x5f4277832f06e2 0x15c45e8211803e 0x35c51284471166 0x13d401c823b018a)) (q (w 0x18407a405795b2 0x1f34365805701aa 0x15641fe40578c4a 0xb6a11dc1ed07f6) (w 0x216a0d0c34d0342 0x3d45b8824b8092 0x2412139c6ab097e 0x2254139843d09f6))) (q (q (w 0x1c6c3e5840d0bda 0x1f0449b87cd0d96 0x12d4229889f1132 0x25bc56c8c1f0966) (w 0x166c42686250f86 0xe444980d7112e 0x1f34365821300ae 0x227c44c87c1126e)) (q (w 0x25bc02b889301ae 0xff601c86250f86 0x124033816508e9 0x1aac25f80f516e2) (w 0x1f3436584fb087a 0x12cc22987c1126e 0x35c25a840d183e 0x111e31287c312de)))))) (q (q (q (q (q (w 0x186c1d68b03114d 0x17b444a84471152 0x1f34365871b0f96 0x227c44c87c1126e) (w 0x1f0c4b7889301ae 0x13d402b80390c4a 0x1b2c10983fd15b2 0x22643e089370f9a)) (q (w 0x15c44980d7113e 0xe431287c312de 0xff620c84b88073 0x20ac4058c6b1051) (w 0x106421e45c9902a 0x30a445c46218d2e 0x18f645e88bf1166 0x7b231fc55703d9))) (q (q (w 0x53c0e387a3005e 0x8ec145848e8d5f 0xdac1fa423b83e2 0x1a141448b0e8d7f) (w 0x10640e189968dc3 0x30a44d7883c8e3b 0x904415471f8c82 0x2afa120c8151052)) (q (w 0x63c1154721803e 0xc0418183a30752 0x168c29f4301803e 0x300229fc65916f6) (w 0x1cfe06c84df09c2 0x7c23d4c0231719 0x2442015c0230056 0x28c03247ff8c82)))) (q (q (q (w 0x24641bb853e80cb 0x165c3db40a39092 0x2dbc40b453f8b32 0x9d613a86fa9003) (w 0x208e0cb834d05b5 0x16a21cbc63b072d 0x6743e782db046e 0x16a61d583ee846f)) (q (w 0x12bc3ea84690fad 0xad40cb81c088d3 0x1a0447141c1833a 0x7bc12b85e48fab) (w 0x24c42b425784ee 0x243a13bc8c7121a 0x1cf420745e59852 0x1cf622984e30ee6))) (q (q (w 0x1f5e40f8c291055 0x210641b83711181 0x29345f483ad10e5 0xeda42dc01f0c36) (w 0x241600f83ad10e6 0x20f213ac27f04e9 0x15f42a6491189de 0x4dc0f649158b5a)) (q (w 0x1a3c37d8275049e 0x10c42cf424f9036 0x2c0412781ea8b3f 0x15642f049199036) (w 0x12d422987a292f7 0x13bc416499b8966 0xcc43db49ad90c2 0x2dfc45a42ef85de))))) (q (q (q (q (w 0x236461488de8663 0x245446f49fb91c6 0x267c4fd88e49427 0x2dbc46949fb8c7a) (w 0x2c0a51fc929117e 0x23342dc861b076e 0x19045f58651110a 0xadc5b34a79803e)) (q (w 0x231c51788569517 0x7dc5774a9794f2 0x2a9e2d68991068a 0x2662555ca79103d) (w 0x181c57489fd066a 0x24542a2818d0486 0x190455285ad0afa 0x1243b74243803e))) (q (q (w 0x10f45c3876f897e 0x203248ac4fd09f2 0x102448a8817145e 0x24560ce84f51036) (w 0x24543c3896f08d1 0x1f0c3c3819d16c6 0x1f0449b87cd0dea 0xf52234c8290c4a)) (q (w 0x138c1a78b9f1516 0x1c1438182ad0ee6 0xf5c143816c922b 0x65c16982ad07aa) (w 0x13bc0ba898e82db 0xb4e06d880b101a 0x7a621e8b7703d1 0x20a44cccaa7103d)))) (q (q (q (w 0x29e44914a8b880e 0x13745458921120e 0x2a2e27a84b3096a 0x1f5c48882431055) (w 0x20a420380db09ea 0x137455588288faf 0x13d441287d7095e 0x20923ebca8b1056)) (q (w 0x137420388291332 0x207a4ccc4b3096a 0x2092545c80b0422 0x13fc4cc882905a6) (w 0x1e72169c4f50fae 0x103415c82370d1e 0x12cc25a82d916ee 0x11a4415479d833a))) (q (q (w 0x24dc0ce876f0f3a 0x2b643e086f505a6 0x1a843e1896f0f0e 0xe440d86250f9a) (w 0x13dc27d81e888d3 0x1dbc3ce8b8708d2 0x206c169819d16c6 0x1a8437a8ad90072)) (q (w 0x1f0c3c3896f0f9a 0x7a631287c1126e 0x23c4280813d07a9 0x1dec1f28915069e) (w 0x307c41184530dfa 0x11b437084b3096a 0x17aa169c6850512 0x280c234c44d08aa))))))) (q (q (q (q (q (q (w 0x13e406e846d0f3b 0xf9422c82688faf 0x13e43eb84af04d3 0x230a3ebc0db08da) (w 0x254c30d8677068a 0x230e43188510c82 0x230c4158093102d 0x24c41b48c38512)) (q (w 0x230c27789ad1092 0x9a2461c0db09ea 0x20a2134c46d098e 0xa2440d87d71186) (w 0x16ac1a683d49187 0x4042f5866508aa 0x1dba478c28908da 0x1c1436b8b8702da))) (q (q (w 0x13dc478844d087a 0x1f5c13488c3095e 0x1b8423682d301b6 0xe440d82890d0a) (w 0x1a8437a873515b2 0x24dc3e1896f0f9a 0x18943e487b10f82 0xeb4581416d83d2)) (q (w 0x66c50142d38c36 0x254c415446d85b6 0x11b41a288290faf 0x114c26e881b09fa) (w 0xadc580855c88db 0x66c0cb86010572 0xd142de82db05ae 0x2c7441589530cf2)))) (q (q (q (w 0x20a427a881b11da 0x11b626e89d908da 0x11b2167c2cf0f6d 0x208425984b5183e) (w 0x230e277895288db 0x186c478c841106e 0x23b458e882b1606 0x24144dc8b52922b)) (q (w 0x190430d8b03075a 0x23c6225882b11e2 0x245427e84f91406 0x37406d84f51036) (w 0x6440c782fe920b 0x12bc47883e49333 0x245448284fd09f2 0x208423680db1052))) (q (q (w 0x11b62ec84f51036 0x11b2478c05903dd 0x1a843e08ad90072 0x18943e1896f0f9a) (w 0x282236c16d03d2 0x17140138029000e 0x8c450187e9159a 0x5e42918489094a)) (q (w 0x176427a881b101a 0x208427d84f709fe 0xd4c16d40079032 0x114c00340a1832e) (w 0xe425984b509ba 0x1f0c4b787cd0d6a 0x5b431287c90f62 0x7a4236867f15b2))))) (q (q (q (q (w 0x36c5458818800f 0x13d401c8007018a 0xe44148ad902da 0x203c15c8696800f) (w 0x12d43e782d9081a 0x12fa0b6c19d0966 0x206c0b6823188e6 0x169c15b891882db)) (q (w 0x14ac43284cd0f6e 0x102425f8473087a 0x2e1c06780dd16c6 0x1f0c4b7878702da) (w 0x6743b7881b0d42 0x1f3437a87c1126e 0x131c271446d8c4a 0x11b4257890596ee))) (q (q (w 0x5b406d8b870eee 0x7a4003819d0ede 0x1bd456c80391036 0x1e1c4b787cd0d42) (w 0x18943e089370f86 0x18943fd87cc800f 0x284c46c4007800e 0x186c1d6867682db)) (q (w 0x2e1c118843c83d3 0x71c2b0446d9036 0x140436f84be8ac3 0x251449b83d102ba) (w 0x1b7e120881887a3 0x8ec3fdc98f1049 0x12fc40d86fd0e9e 0x4940ac83d10dbe)))) (q (q (q (w 0x137449b84f509c6 0x1c0c3b986fd0ef6 0xca40f6881b03e2 0xa415f832d0666) (w 0x103c001802f004e 0x206c38286f90e72 0x1ec43e686d30dea 0x12d42298c1f0f92)) (q (w 0x18943e1896f0966 0xe44ec860116d6 0x246a11dc00715b2 0x208215fc90f10e2) (w 0x8ec62243298072 0x3f435c423b8652 0x2d9c07f8b848653 0x7b40f881c304fa))) (q (q (w 0x1a5c01780270052 0x1dec280815d0652 0x1c1437e843d07ca 0xa24134402988a6) (w 0x20ac38f8a97116e 0x3fe26e84f51036 0xa640d82310051 0x1a0414381690121)) (q (w 0xcb62298a028123 0xab45cd43339036 0x12fc13e8b670ab2 0xbc01381f103da) (w 0x251434087050666 0x1f3437a87c1126e 0x206c56c84fb0c4a 0xe401484530072)))))) (q (q (q (q (q (w 0x1f3436986f50f96 0x8ec3e0853f126e 0x12cc25a8ad9183e 0xa631287c312de) (w 0x600082311405 0x206c3e0853f0659 0x25bc25a8c1f0966 0x267a199c6250f86)) (q (w 0x206440a87b70c6e 0xbc01384bf0c7e 0x13743e089370666 0x1f0c4b784b50966) (w 0x20a431287cd0dea 0x12cc22980010052 0x1f0c4b784b5183e 0x1f0449b823b0a7e))) (q (q (w 0x206c56c80070c4a 0x1f0449b82310072 0x1672014cad90c4a 0x2c0c134823b86fe) (w 0x18f430d82890d0a 0x13d445f88b51156 0x2f0c39f433389ba 0xe0a1e8c3e5019a)) (q (w 0x20841e843839556 0x13d440d838309c2 0xe0e27e84c709ba 0xf442cec4e104d1) (w 0xe0c37082890d0a 0x131c3e0893709fa 0x1cd43e487b10666 0xe0e40d86250f9a)))) (q (q (q (w 0xf4613b8a791055 0x476090811d0fa1 0x1b84144868501fe 0x206c199838307a2) (w 0x1ec43e6873509ea 0x3fe26e86250f92 0x13e427e80011801 0x21fc15f88c88243)) (q (w 0xb450142bf803e 0x1e3a199c4f909fa 0x20ac1c1c8250486 0xf46203882909ea) (w 0xa2434284690665 0x1ec440d83d10dc2 0x20a407f84af0f92 0xcce31287c312de))) (q (q (w 0x20ac41484070705 0x19dc11d882c8707 0xf46320861b0126 0x20dc066864b0f45) (w 0x206c32089e107a2 0xb431287cd0e6a 0xa24342882b08d2 0x12bc19980950706)) (q (w 0x1f0c4b784f501fe 0x20a431287c90f62 0x22ac16988ac81ff 0x200440c4333917e) (w 0x20a407f83330707 0x1e7207fc0c509ea 0x9a2015c02b1036 0xa2401584af023a))))) (q (q (q (q (w 0xb440d8a028057 0xf463068544823b 0x20942d68beb0afa 0x3062234c407103e) (w 0x17c42a285cf0c1a 0x31f42d6857d0946 0x1394408881f104a 0x474225840708d2)) (q (w 0x7c27b84fb1042 0x11a6066873e823b 0xd143e882870fd1 0x263c4c8815902ee) (w 0x1374406881f104a 0x18943e1896f095e 0x1a0427f811d09ea 0xaa08ec81501fe))) (q (q (w 0x206c340811d0dc2 0x1f0c4b787cd0dea 0x13dc31287c90f62 0x2052015c0ff09f6) (w 0x20a401580c50706 0xa40038ad90072 0xae08f8ae48053 0x3fe09082bd0651)) (q (w 0xcaa08ec6630f6d 0x48631287cd0e36 0xf9407f80030d5d 0x13f409083310002) (w 0x24dc3e686f509fe 0x137460f87cb0f82 0x25bc25984b508a6 0x158207fc6250f86)))) (q (q (q (w 0x1792194c47308ee 0x2b1455789030dc2 0x1f044ec85ef0652 0x2aba195c7c90f62) (w 0xe0e40d83310652 0x47615e811d0f3d 0x1a5c017802703d9 0x18fe0e385e5959e)) (q (w 0x206c00086af887a 0xe0c41084fb126e 0x1f3437a871b0656 0x137460f87c113b2) (w 0x25bc25984b508a6 0x206c07f86250f86 0xe0e1188aae8657 0x1dce48b87c1126e))) (q (q (w 0x43b984fb0d5d 0x114c07f832b122e 0x206c25984b5183e 0x25bc3e686f50e36) (w 0x18943e089370f86 0x13fc09086de8003 0x126024869881ff 0x12425f4121838a)) (q (w 0x12636d868d038a 0x18a437181210c7d 0x206c090c4330876 0x25bc3e686f50e36) (w 0xcae01686250f86 0x16f43008b730cf1 0x15860e385610abe 0x2b6401c832b097d))))))))) (q (q (q (q (q (q (q (q (w 0x18943e08937000e 0x18fe0e38ace8657 0xcac280877b0092 0x1c56c80391036) (w 0x24dc3e686f50e36 0xca401686250f82 0x431287c113b2 0x2b64003802901fe)) (q (w 0x167455740498072 0x131c37082890d0a 0x18041c387ae8653 0xca40e382f305ea) (w 0x11cc280877d0e92 0x1f044ec87cd0e36 0x131c31287c90f62 0x1f0c4b784af097e))) (q (q (w 0x1f0449b881b01fe 0x1c01480490c4a 0xa40d4803915b2 0x2c09082528093) (w 0x206c0e3841b159e 0x276427a8561005a 0x11cc2b0400b9056 0x276427a882b0016)) (q (w 0x48600f83a68017 0x278a0d4c01f0455 0x7c1d2422b803e 0x89e00f822684a7) (w 0xd82194c01f1411 0x7c1ae432b803e 0xd8600f8a7286bb 0x2a321d2c01f1511)))) (q (q (q (w 0x7c43643a7803e 0xede00f83b68b3b 0x2b6a357c01f15ad 0x7c50046df803e) (w 0x1b8e00f8af08dc3 0x29b23a4c01f15a5 0x7c0094773803e 0x1e7600f8af48027)) (q (w 0x220a3d7c01f14d1 0x7c4d8486d803e 0x6600f80189107 0x21c200ec01f0039) (w 0x7c5de4871803e 0xa8600f82a0922b 0x2f2248cc01f1351 0x7c3df49a9803e))) (q (q (w 0x21f600f887c8f7f 0x288a2eac01f0ba9 0x7c64049ad803e 0x278e00f8be89363) (w 0x31fa4c3c01f130d 0x7c5d74a01803e 0x231600f88c49413 0xda509c01f142d)) (q (w 0x7c4744037803e 0x7e00f8ba291d3 0x8c39382570741 0x116422787810576) (w 0x140417a82f301be 0x2f0c239873f155e 0x27ec0e38561159e 0x12bc26e84c70662))))) (q (q (q (q (w 0x206c415800b0c82 0x1f3437a871b09ea 0x276449b87c312de 0x18943e487b10f82) (w 0xa4000804901fe 0x77402b8ad9000e 0x7945ac82748017 0x3fe40d868f026e)) (q (w 0xdac17482b312f9 0x16840f5819502da 0x10f4226845501fe 0x1243e487b11042) (w 0x2c27d84f7018a 0x1b6434c85e5080e 0x1f0449b8bc30d12 0x71c38d8acf1036))) (q (q (w 0x2b640038001005a 0x18943e686f500ae 0x1c40a81dd0052 0x11a2024c1dd00ae) (w 0x12bc3d480df1042 0x71c5678bc30092 0x2b64000800b09f6 0x1c6c02b881b000e)) (q (w 0x1f0c4b787cd0dea 0xa431287c1126e 0xaec177400183ba 0xa618488168017) (w 0x20a2024c1791019 0x406fc1dd00ae 0x4de00987bc8003 0x1a3a0b6c0e905f9)))) (q (q (q (w 0x95e3a281e5844a 0x284a13ac36907dd 0xe4c55742ef9572 0xcca1d0cb79132e) (w 0xcce40c88291002 0x8e4246806503e1 0x66443287c51202 0x2b040e1871d0116)) (q (w 0x5bc38386610c76 0x1ac436b874d0a56 0x1d1421e86f90d52 0x11cc19984ff09ee) (w 0x31406680b3097e 0x1e1c49b89d90966 0x1f0437a86b512de 0x2431287cd0f86))) (q (q (w 0x13d402b881b000e 0x102420681dd15b2 0x200447640098002 0x95a032c829012a) (w 0x206c03284fd09f2 0x13dc27d825680cb 0x1034204800900ca 0x15c40d800715b2)) (q (w 0x1f044ec800103ba 0x1f0c4b784b3018a 0x1f0c4b784af0c4a 0x4fc17a40098c4a) (w 0x14ac44381c70016 0x1f3438d87c113b2 0x13e43a2406598b6 0x206c391806509fa)))))) (q (q (q (q (q (w 0x18fc4ec81e50812 0x25bc257881b081a 0x1f3438d87c10f86 0x2b64004800118b6) (w 0x2d12032c1dd00ae 0xaec17a81990736 0x1a3c59981c50ede 0x19427b84fb0e8a)) (q (w 0x12bc20684090c7e 0x1c6c37a896f126e 0x316c3e687c30f82 0x15c40d8ad90012) (w 0x20a2004c00103ba 0x206440a8029067e 0x77400380570a5e 0xa600484dd0002))) (q (q (w 0x89435e819f0a71 0x15c40d852b176a 0x25bc3e6871b03ba 0x1f044ec87c30f0e) (w 0xa4032c00118b6 0x2656c8009098e 0x2a7a014ca9b0955 0x259428e86510946)) (q (w 0x743dc408b8c82 0x5be500813f8026 0x2c0c14486850475 0x205c438861b104a) (w 0x66640885c91056 0x8965098ab90dc1 0x21f20f2c0cd03c9 0x1c0cc4239831a)))) (q (q (q (w 0x1cd456c84f500ae 0x1f0c4b784b30f9a 0x37c0ee80090c4a 0x77402b8007102a) (w 0x8ee0ba84488333 0x203411d81e51015 0xf14297861d102a 0x13fc20687c113b2)) (q (w 0x12bc20484fb0e8a 0x664414881b09ee 0x1f0c4b784b3018a 0x1c00080090c4a) (w 0x6660ee805715b2 0x19da0f2c4a50a49 0x19044b2861b076e 0x20544158829102e))) (q (q (w 0x11dc4a742579022 0x25bc1ab433388e6 0x1c12b433f8f0e 0x66426e84f500ae) (w 0x8ea224c1dd15b2 0xf944058409162e 0xf52234c52f1036 0x209414485910056)) (q (w 0x2443f4817718a6 0x203423484e10e0a 0x13d402b881b0c3a 0x1f3439a83c50002) (w 0x1f243d887c312de 0x66426384dd0c4a 0x77456c84fb09fe 0x37c00484490d02))))) (q (q (q (q (w 0x77402b8007102a 0x1e92048c0650057 0x28040098199803a 0x221a224c49b0922) (w 0x2d42234c6790b7a 0xee437081a917da 0x13e440684690782 0x204440a882b0122)) (q (w 0x13d400380570c3a 0x27641e2800115b2 0x31406f802b0f82 0x18943e1896f0966) (w 0x1112000c1dd0012 0x124459a40078d2a 0x131c03240918936 0x17bc0158ad90002))) (q (q (w 0x208400486250056 0x204a000c1dd00ae 0xa02004c0010072 0x12bc5a780c90812) (w 0x2a02015cbdf0966 0xecc13a40398b9a 0xaaa02bc175062a 0xd6c4c34065854a)) (q (w 0x1241d983f307de 0x204440c882b101a 0x15c42340df8eb6 0x12cc06988e310c2) (w 0x24a431287c312de 0x15e004800101be 0x21f40d583671641 0x16f42fc40df8582)))) (q (q (q (w 0x262213ac4a30b16 0x37a140c36902fa 0x111618a85bb002e 0x1f044b789370055) (w 0x20a4234c6250f86 0x15e02b84f909fa 0x12cc2b0c0d71179 0x20a431287c312de)) (q (w 0x206202bc0570b23 0x20aa2d0c8ad190e 0x2cca2ddc8bf190e 0x18fe5c385ef856a) (w 0x19861528ab10d5d 0x48201cc03907d9 0x1a661f983f506ce 0xa64540812107dd))) (q (q (w 0x12fa34cc699051e 0x34c5b646a9882e 0x314485882918ce 0x5f40bc882c8d63) (w 0x2402b86b08d6b 0x1584414405781d6 0x7400c81368ac3 0xfd414c8120826f)) (q (w 0x15c2b046b187de 0x634173405781d6 0x16c42a646d78322 0x1a7a0d6c57f035a) (w 0xebc1f9471d8e36 0x61c6338a81130e 0x10c421985008e47 0x15e02b88e28863))))))) (q (q (q (q (q (q (w 0x213a393cbcb14c5 0x1c9c4358a25135a 0x1c9e06980c50d6a 0x2892234c4f908d1) (w 0x11a239fc0c50ae6 0x1cfc18a872709fa 0x14bc00484f50482 0x36c2b9880a8e4f)) (q (w 0x13d4062872701ae 0x1c9e02b80eb0a5e 0x1ea6129898707d5 0x31406985731091) (w 0x5e41f748019056 0x3aa432c863163a 0x13d429787271002 0x1ec42f1472780ae))) (q (q (w 0x2a2c06d824091db 0x8445124241818a 0x26b606b80c51166 0x26b41b58c670111) (w 0x3ac062824101a6 0x1c9c004805709ea 0x89c16189868113 0xdac5e282eb05ca)) (q (w 0x9061af8986844f 0x1de2393c9a91339 0xfca3bcc013003a 0xdbc1af8121130e) (w 0x2f1439343f38d62 0x191459146b186d6 0x26cc4c38883030e 0xdac35f8989051e)))) (q (q (q (w 0xfbc1d189868d7f 0x261c53a472787ea 0x2676393835f0dbe 0x278441c80d301d5) (w 0x239432088190b42 0x1b8a02bc0570112 0xf0461e408997a6 0x182c17280eb8dc2)) (q (w 0x16863208ba10112 0x205a371c52b0a75 0x2f24d4c8ab01ae 0xb1c1a182ff028a) (w 0x2f630d88e90352 0x51640680d7109d 0x224d6c1b90d2d 0x26b45af49b38616))) (q (q (w 0x10f441489fb8192 0x1bfa500c015155e 0xa341c387d10916 0x162c15d892109b6) (w 0x14ac033842b0f6e 0x1a540a786a50892 0x3dc02c81b90d12 0x1f0c3c387cd0d96)) (q (w 0x24dc25f8417080e 0x1bea0a7c61f0f82 0x169c2f5438790ea 0x123c15d8387050a) (w 0x192c3aa87b70d1e 0x162c49086270a56 0x1c6c22480710856 0x101c3e487b10f9a))))) (q (q (q (q (w 0x1f0449b84bf082e 0x3240a7816b100e 0x25bc25789d1005a 0x1a96000861f0f86) (w 0x12fa43ac5850a91 0xe24525879f0136 0x10aa04dcaaf087a 0x201c2c2844900e2)) (q (w 0x53c352816b1216 0x15c50084c5099a 0x101c3e686cb002a 0x1f0c4b784af005a) (w 0x11cc20b89d10192 0x44538829097e 0x187c3e0893711a2 0x106c5188456829f))) (q (q (w 0x152430982e9068a 0x102448581b10b0a 0x32425f814f0866 0xb445388d11052) (w 0x24dc4a284af080e 0x31439a871b12de 0x27443e687c30f82 0x5402b80010c3e)) (q (w 0x4c00c8198829f 0x1e9403784c88333 0x5340a580c30b16 0x121c33c860f012e) (w 0x13b40cc85cb092e 0x131427c886102ea 0x211c20b84730136 0x13d441480d3097e)))) (q (q (q (w 0x22443040c3818a 0x181c306819316be 0x6b42aa854900b2 0x105c48581b10afe) (w 0x20a406184bf0812 0x12cc2578407005a 0x1c6c365896f126e 0x18943e687c30f82)) (q (w 0x274c57688a711a2 0x15c27a8001029e 0x8c404d40c3802a 0xad440e8431126e) (w 0x155c179414b8f02 0xd1c1a686fe829b 0x1c1c0a684be829f 0x18fc15a814b099a))) (q (q (w 0x1c6c00a88d1117a 0xb43e089370f9a 0x1f0c4b784b3095e 0x30e02b80c30c4a) (w 0x52e55789fb0879 0x7443d2832b1259 0x266417f80e901ce 0xb0430d83bf12da)) (q (w 0x13f427c814a829b 0x1024423814d10c2 0x12cc2578bdf01a6 0x1f04365896f126e) (w 0x15c31287cd0f86 0x24a447d8001114e 0x10c641480c31366 0x10c44858b271409)))))) (q (q (q (q (q (w 0x164400088a70186 0x14ec2d386fa8187 0xb9c3708195049a 0x1a3c15982bb05ca) (w 0x1e1c295864b0e0e 0x168441286250f86 0x26c27c84cd101a 0x276440884f50666)) (q (w 0x334415802d018a 0x24dc25784090b92 0x30c3e6871b0f82 0x1f0c4b784b3059a) (w 0x1b82218c0570c4a 0x169c4bc86ff049a 0x5a424744498b46 0x8cc11781290bd6))) (q (q (w 0x112429d81a5046a 0x1a5415d87510db2 0x192c383868f0d12 0x1b4c16680010a56) (w 0x1f243d887870f9a 0x3342578409005a 0x18943e1896f0966 0x6962e686e08253)) (q (w 0x8d610089470bf2 0xacc2c584a30992 0x14ac0948707104a 0x3144088009082e) (w 0x25bc25984af080e 0x1f044ec83330f86 0x133426784bf0c4a 0x172421883330136)))) (q (q (q (w 0x1c6c41580c3059a 0x1f044ec89370f9a 0x12bc20484b3005a 0x15c31287c312de) (w 0x8d435484c88253 0x20342d080890c16 0x128c199809b09f2 0x1a144128ba10b16)) (q (w 0xb420384090252 0x276425984af018a 0x1f0438d896f126e 0x190431287cd0f86) (w 0x13d440b882b1022 0x5400480c300ae 0x2c3424785ea8253 0xe1c24585a7050a))) (q (q (w 0x1d54383868f0576 0x1cd4313852b0c96 0x1f0c3c387cd0e36 0x1f243d887c1126e) (w 0x2c343f542358c4a 0x13241c380710916 0x1a3c42182bb0b16 0x14ac32582350e0e)) (q (w 0x11cc04d84cd13c2 0x19043ff84bf082e 0x1cd400a80090186 0x24dc3c387cd0e36) (w 0x3240698bdf0f82 0x12bc20484070966 0x4a431287c312de 0x5d4291423580ae))))) (q (q (q (q (w 0x131443180910667 0x13bc239809b08d2 0x8d44698849097e 0x1c6c00a80c309ea) (w 0x2f7c3e089370f9a 0x12bc20484b301a6 0x4a431287c312de 0x5ac3f5423580ae)) (q (w 0x10ac02c807101ee 0x105c4f0858b0946 0x1b2c0048641097e 0x34c3e089370f9a) (w 0x25bc25784070966 0x251a1c3c6250f86 0x278420b842b0c22 0x12fc2c584a306ee))) (q (q (w 0x8d445b83871092 0x12bc06280d3080e 0x1f044b789370966 0x15c09486250f86) (w 0x1532094c0090186 0x115a11ac57f0b5a 0x178420d85591496 0x1c6c04d844d08aa)) (q (w 0x1f044a289370f9a 0x12cc01687c90f62 0x18943e1896f095e 0x9621c3c0570d0a) (w 0x12cc01683870866 0x18943e1896f095e 0x1f0449b8015097e 0x8d441285c9019a)))) (q (q (q (w 0x207c0d884af080e 0xb3406180090252 0x18943e1896f0966 0x1f0449b8231102e) (w 0x181c4fe40cd8c4a 0x6c42f085490b7a 0x278441e88430b0a 0x13d404d844d08aa)) (q (w 0x24dc3e6871b00ae 0xb43e487b10f82 0x25bc25784070966 0x30c32086250f86) (w 0x10cc313862884b3 0x90c488438792de 0x22dc12c44318e3e 0x13d43ff83870862))) (q (q (w 0x1f0449b80150186 0x12cc06480d3005a 0x1f0c4b784af080e 0x21d212cc0570c4a) (w 0x6c41bb82e90c26 0x9621c3c90d1092 0x34c20383870462 0x24dc25984af018a)) (q (w 0x18943e187c112de 0x240618129019a 0x297c4ca8224819b 0x209434289d1018a) (w 0x2044320861b10e2 0x26cc16080091056 0x265411c88488253 0x31406989c305ce)))))))) (q (q (q (q (w 0x18943e1896f0966 0x33416089b30252 0x336061805709ea 0x4a627e84f90135) (w 0x2c0a112cc51095d 0x74c10442398782 0xe1e1e0867884b3 0xbbe320861b05dd)) (q (w 0xf0641280d71171 0x289440580db1029 0xf5c1c481448863 0x1174291815902ea) (w 0x254c32888b1068a 0x263c21884ef0c82 0x1024094814502ea 0x13bc01684f50a5e))) (q (q (w 0x35c40f44338862 0xe1c19444499166 0x10942f089c70b7a 0x148429184890846) (w 0x20521c3c4ef02ea 0x108e1c48a310d3e 0x30a40a283870781 0x19441a285a30846)) (q (w 0x13d4219844912a6 0x1f3438d8735002a 0x1f243d887c1126e 0xc7c4d48009095e) (w 0x13bc32083c50c3a 0x25bc25985bb0862 0x15c06686250f86 0x1024094431f8186)))) (q (q (q (w 0x30a40ba8449028a 0xc7c34283c1131e 0x26a42dd843109de 0x1c6c00a80c309ea) (w 0xb43e089370f9a 0x1f0c4b784b3095e 0xc7e02b80cd0c4a 0x1ec1c3c07d0955)) (q (w 0x1ee2211c1390cae 0x1ee2008c01b0022 0x41c08281a900fe 0x460088139026a) (w 0x10c427783290cb1 0xedc0b085b516e2 0x21ac04a88151172 0x11ea00dc3bd05da))) (q (q (w 0x13bc40883b70652 0x12cc21883c101ae 0x6c31287c312de 0x6e30d8b03077a) (w 0x21ac212c32912a5 0x2044212443389de 0x2c0c1de843301ae 0x1a144e8843109de)) (w 0x15c27a861b0036 0x16ec18f80cd0186 0x1b819a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024553),(2,3456759802112509794809503356645026060241616900),(3,17614319630945720442027993338986151940),(4,11275280488),(5,15238406774648604123174),(7,544759510679549850211432243333),(8,36557583427753441495600314922736599094),(9,119860593524869),(10,1491011),(11,10940039319),(12,119860593524871),(13,4649124500410815209564),(14,119860593524883),(15,626473526762809309505936179350),(20,594282856124500900420682752148),(21,846853749477032009283215671321),(25,8560118009301034123397),(26,1044953874766020741),(27,631425893670518123384773517474),(28,5172611208270550532370691949723810),(29,108313439240333),(30,9334921796642577547410),(36,106113676853272),(39,33249297417062336535273510),(40,1076487868787589316),(41,3300664114626700120080608254662740416550551556),(42,1914090321752113190),(50,8892199938872743035039),(53,9150242661430939549736),(54,1032553218662287141958863921200),(57,16711614569),(66,122060555944081),(68,631424986976153428354602909855),(69,77078356079876682517512373),(71,302207300017708254804845428225307585839158),(72,139652608172158),(73,140204712583327),(74,810717205783543838),(77,3813849400021209625163525657633951564037545988),(80,11363433064927097757716),(81,484604298616276921101322462759532886523932),(83,51680737902630),(85,13135149190774271000612),(87,36890296020417848186133457440714326151),(90,1950086128187113491),(93,16712007864),(94,347129556488348857119599021409201389060257),(95,14631461015),(96,1139529466739392672),(101,1860015785242763283),(111,631416522539804527518534672546),(117,631425893485965112055130505375),(127,421971238626468386436319349310660911611908),(128,911162558709727164256689332265),(133,1148536666195222673),(134,140204444623064),(135,9335097462319832539309),(136,4501446939737518915604),(137,170428463505449),(138,38690312209625145355517990),(141,792320313167227023218662678549),(142,124833028428547197332021267),(144,1148524020670759074),(147,16711614633),(148,465557788088526565571202877745837029711876),(150,8449455562006669271173),(152,62870599741582824055120008),(155,981897982156111924),(159,8043708269823003770934),(162,98966649946133),(163,115457138711703636341669943),(165,31242719773795771289992479151563241487170973900804),(166,631425589151405739210628653213),(167,14905446628856040955950),(182,7010591510957521100935),(183,8043721781722874298422),(193,19948751844240868136501252),(194,626470203840285489743847989396),(195,1031430430090764457),(196,120960776265888),(197,465552803077879324783691209299377065762836),(204,138553096519884),(207,13134550210374361489413),(208,11363649248705133256724),(210,77078356138432821441503394),(211,10773348923201055662084),(212,102266259734690),(214,1085493417432424617),(220,22951305223),(221,1026915284316102788),(222,1026919682631049348),(224,3456788386828252150479121295447848218536230916),(231,10846928735012546469894),(235,10330361346455935025169),(236,8701851945351879022627333664309267),(237,18777495598732707710884520403124232238),(242,122060287508625),(244,1148555358832697527),(250,1328598175166021636),(251,1387199398966370324),(252,14094442946197835333726),(254,10330307299411780313096),(257,6789194545579406041221),(264,9335083947670444941460),(265,846853755896521469328711950356),(267,139104999669917),(268,15238812103562534223890),(269,32038895677780574146494492),(271,1148550411701575856),(272,9076653869361651925031),(273,864795044384989340),(274,66527433556036),(275,77078355922229802220986516),(276,123315119551120691390152770),(277,972891882077593760),(280,22952009807),(282,9335137994714465509540),(283,60487095108637490171915278097915912212),(284,9408979023552425877663),(285,5132063716899214248877074169438356),(288,9334921799940844101794),(289,9408979020804116955332),(290,1148557007965823133),(293,653653801574235836525544808452),(295,3300654586387247149148136466597773983977881604),(296,170427993694255),(297,869299742987010207),(299,8191345229917919281176),(300,70124486727690471777304711),(306,9076653871010986516646),(307,22952271903),(308,61147084234341886817455780249299451932),(311,16711606441),(313,67963718561871268716563945692093120516),(314,132502963691631),(315,9335079391288017469470),(320,1085473625216458909),(335,9150454357554480742416),(336,1085473625552068770),(341,7121267467952061677727),(342,14905541226988472623148),(343,4685927888524717457449),(344,6247244621162532862840330308976646),(351,76472749260214831644762166),(357,4496556052),(359,15237560097918792671269),(361,1148557008100139191),(362,10957937992465178337321),(375,5172640913693226575213292435112098),(379,1396183508611162150),(380,16712007863),(381,75564874335441879613825181),(382,855785096552431766),(384,74356059178275094828253334),(386,70124486754712069675851909),(404,1139514621251829917),(405,851279847053607069),(406,262473514905490748570006470660),(407,139104060186781),(408,990861194435231796),(409,999920077515251869),(413,140204712624221),(414,69827109068831),(415,229255154540621),(416,120411020066971),(426,945879886487989170331510620215),(427,1603468391300767821),(428,32038784983802034472189980),(430,869298643609600157),(432,631425893043112647148128452768),(438,1148555360443285663),(446,20737392660),(449,846789071945655603924153417758),(451,72544293960483972387577997),(459,14093889002891697938463),(464,17614197995915266153719024705901805612),(466,58337460022480482499559581),(467,72844901921771755551326367),(475,1148522920622260386),(480,131953475846165),(481,945894393597824541485775437862),(488,1130533264413204676),(496,71335183677961894102401192),(498,32039965719552235623956508),(500,11438129849720591786008),(505,77078355922229801415622816),(507,187468410421256),(510,22952001615),(511,887298196832829572),(512,13826056326),(513,14631461010),(514,124804368744580),(519,1459221259950268420),(522,125358017388676),(526,131957436039342),(529,42041906563379013144303608042341171345),(530,9408979009255553384605),(536,12080873493),(542,15053020595190753755202),(544,4722938507100114632774),(546,77077212224096682472972446),(547,21103948867122305460950014477883211801),(548,125356405981205),(555,34896808371493531416476747373600770535860763410436),(560,8744801651410700206278),(561,37887460549781589250162963966414004372),(562,1139543212245516464),(566,6936846556452508757691659521794054),(568,262463237560108839246212947972),(570,13909322465368734924820),(595,1139543212446818480),(597,1080994217999302828),(600,186930197921812),(603,631424987086829389200185622687),(605,495453140192837702),(608,1139543212245295261),(612,1085495066834272392),(617,1878068121399910453),(619,1387141674270367764),(620,846777897162530837),(621,36574175475913290428915729),(648,9408965514404019552462),(662,1868003),(667,2341883671098708059431216075860283890906135945803072585732),(668,487335859064366767922375226486319650750468),(671,27716837426),(672,76473745600617077198487733),(673,125359158239381),(688,16912908309),(689,1062977070777794597),(697,9335079444070817570964),(717,4464580475935166504980),(718,8892199938873548357792),(719,191321265004572),(720,5172640919437026175437630963179668),(724,7121289990349184565407),(725,32946918338680239438708780),(740,69272722440216),(744,1139543212447015088),(745,139654084812974),(746,58337607600939420448153748),(747,139654017433774),(749,886454532365473789395949920292),(754,67963069564372893894241612690201296902),(758,4783975407861244568791948342761576232388861972),(759,207261633257479),(769,235303676428338),(784,262470491963666838497532100612),(787,1842160268512215044),(793,22817562677),(798,8117378109641878962228),(799,15091134545641507037205),(805,8590925831),(816,596745436395566761936331997343),(824,762626981446624902377776545812),(828,140203706269886),(829,869295344739147911),(830,8195039304755601077921806696325164),(836,1751936540138848260),(837,27985149972),(838,1769950938648330244),(839,1787965337157812228),(840,74355948497810652570960040),(841,13208440776057900425257),(842,1823994134176776196),(843,1842008532686258180),(844,77076142272406910355652768),(845,414348759582015496),(846,576530577600528439),(847,170428463505461),(848,3547445),(849,2793769),(853,3350793),(854,1148557007965921461),(855,7121271971551890391199),(856,77078356138407532338520233),(857,3481873),(858,106113676853276),(859,1878028534149185555),(860,1932071729677631507),(861,1751958533056086060),(862,13135613061535890161741),(863,76471679362599595768299680),(866,3449113),(868,3514649),(869,3547417),(870,3219739),(871,3350811),(872,27807802878564067291856908),(873,3547421),(874,3547423),(875,101167217795220),(877,3219749),(878,1026920778719633462),(879,1139516821281816738),(880,1139514621721690274),(881,1603340847951945764),(882,3252519),(883,3285287),(887,15532901661179784798246),(888,3481897),(890,3547433),(891,1022661787532309668820322500647),(892,14352044320389790793794),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(897,14794766178158820032578),(898,14942340130748496445506),(899,229256362475570),(901,2531609),(904,767554863326405029256667119620),(905,31433842382079912250122248),(909,3547447),(910,238048428613685),(911,77078356138422375543504924),(912,626473526762809314453939830934),(913,4645149699708662868695064706801812),(914,311992928795602618697247981598),(915,58337607600940520563818656),(916,824258248953725061),(922,3547457),(923,3187039),(925,3252549),(926,3689767698989909770244),(927,76472970805828139083833365),(928,237502699683890),(929,1139514621720789020),(930,14610298737421724516418),(931,1837537925454839866),(932,77078355904215403845820578),(933,3318097),(937,3318109),(940,316946806270231605804997672980),(941,833265441161150488),(943,3514709),(945,2924887),(947,3137630),(949,468412848314703910),(951,12618906069084391374855),(953,58337681387915715420618897),(954,80273342496875),(956,8043708269822064246824),(959,1026940575633997924),(961,864771401797632064),(963,3416421),(964,3481957),(967,1085492862978392118),(969,3449191),(970,3481959),(973,11363649242107861958661),(974,626466575771392427262316134560),(975,170428463505427),(977,30225949706249592599789572),(978,138548264091780),(979,1143994578694602878),(980,3914970575181383483416618820960415),(983,58337607600940520094040209),(984,3481969),(985,1080983771162443888),(987,227057339220018),(988,819735405523927094),(989,80273342496792),(990,810728206269186100),(991,77078355922229802355146912),(994,3969686470582679748221268326546125840978395172),(995,120960775880799),(999,881506399244266231986032812052),(1000,38690090808144070703448096),(1001,2398324456702026702877),(1002,1135012667871715449),(1003,1139531664621289496),(1004,51177427936563469212387987540404125700),(1005,2596462902913799258717260348112944),(1006,51177427936563469212387987541813526534),(1015,1612355194434920486),(1016,1117012568181407864),(1021,999920074293641240),(1022,15385071003414905503780),(1023,9408978988365301334044),(1024,76776124624973023411159061),(1031,15053034108739421585474),(1038,1396151622304153631),(1041,11363487112520941248532),(1047,1612358493171130438),(1053,4464580475935032287252),(1056,9334903781686459678748),(1061,77078282130749907755303060),(1066,15975456864322929950752),(1069,9408979019151762096192),(1074,76773910835519297952333854),(1076,140204712763580),(1078,626455997559776813569933549713),(1084,30528771416412520993398789),(1086,77077212183564285625335970),(1088,5132046386041928847735396098187420),(1089,9335043396581027332258),(1091,1612349146516611113),(1093,1116968032187777040),(1095,9334921796642577686697),(1101,901327947130241644524191711273),(1104,1044943978355630216),(1112,9335178533160573698252),(1115,8855252377839759532060),(1121,140204712624285),(1122,981897982156251301),(1125,8855018186257331568670),(1131,815249400095998013),(1134,17614096554156082120555970151365787652),(1140,631406850801201707510618407062),(1142,128453091209504457738747952),(1143,38690090808144070837764128),(1144,10921089541962830520358),(1146,66527433359380),(1148,1116972980930379896),(1150,1085486270741029000),(1152,484579372508127609298420768501293839138852),(1154,881518488354874911593370779676),(1160,1139536064882180124),(1162,76473782548131927001776290),(1164,631425893781140035533712720034),(1166,76169447894176891979350046),(1173,1080963974248079414),(1174,6936804533563372576901),(1175,107901352276055761768742960),(1176,881489781753121847771413585988),(1177,1387141674538803225),(1178,1387141674270367769),(1179,3383639),(1180,3383607),(1181,279253417023766553),(1182,14093884496544566616126),(1183,38485054660628),(1184,51679194193940),(1185,1062970470419120180),(1186,3383679),(1187,6936791021115222950025),(1188,576530575452987423),(1189,1067452075250319412),(1190,138549270151198),(1191,1612349146718314566),(1192,14563606552),(1193,140204712886460),(1194,136903694680233),(1195,8117540284314816872607),(1196,1116981226327506974),(1197,22884892742),(1198,11400664334043095466032),(1199,1540371277072482494),(1200,51681744683028),(1201,124826276776086186005774375),(1202,1148557007965823149),(1203,111225898316026438419611696),(1204,1544791853369966630),(1205,136904768413865),(1207,3416405),(1208,128101158518808),(1209,1049444273005002792),(1210,833201119059836952),(1211,833231906056503320),(1212,140204713017532),(1213,911162558709718157057434640423),(1214,170427993702441),(1215,316951037510537185169835950112),(1216,631425893670432554441829171358),(1217,16712081592),(1218,1112492474403037332),(1219,869296994543542434),(1220,8892199941622327484576),(1221,9335178522163913654413),(1222,1387138925356941332),(1223,132506051117216),(1224,1139543212245614780),(1225,9335178530949804883988),(1226,828761849185280148),(1227,262470492037476332793191841836),(1228,1107989974287311011),(1229,102762384313306793491087364),(1230,76471679362600695279927456),(1231,1139548159443738805),(1232,139104998891581),(1233,14942340133497141215263),(1234,4722911448664683872276),(1235,1080962875139153972),(1236,100067638165525),(1237,1396151622304178207),(1238,15090976919652065681412),(1239,1139548159443640477),(1240,9335178522162974015650),(1241,833266548525178984),(1242,3416373),(1243,1139543210634739869),(1244,1139532214645030940),(1245,1535756613347213332),(1246,306273915075067924),(1247,3984965149814424109076),(1248,3837377684774584614932),(1249,9334881264245931221140),(1250,7010591510958125162646),(1251,1044936279962443912),(1252,139102986403949),(1253,4722911454162711871520),(1254,6789217068525546537093),(1255,6789226077374068719749),(1256,576527279736979476),(1257,1144052852475240513),(1258,70376864907284),(1259,1148557009711145167),(1260,3383655),(1261,9150665995397530320961),(1262,140204444418232),(1263,118761215754333),(1264,139104999612573),(1265,9408979019151762096290),(1266,8117436686676624883860),(1267,9335137996364538290345),(1268,9335174025162094248093),(1269,3383390),(1270,279253417023799316),(1271,8892199939422498898056),(1272,1121498015665127448),(1273,11437553318590417354790),(1274,67102393593621030745907350),(1275,999920077515530397),(1276,846777897163571333),(1277,8296352363507647039495248554401796),(1278,1148557009711120606),(1279,139102919237789),(1281,262473514794756239832709087236),(1282,1031424932129874068),(1283,1396149973036736553),(1284,76473265944715673285705885),(1285,9335174030108285902912),(1286,12544848947193273139292),(1287,3514711),(1288,2547782),(1290,89464680070542517336350758),(1292,869299193499615293),(1293,316932297389292598356305248276),(1294,136903694672053),(1295,120960775880849),(1296,1950076232515354632),(1298,98966515687445),(1299,846777347407683748),(1300,1387138925356941337),(1301,108210298332288148834803750),(1302,136905372393641),(1303,1148557008100057247),(1304,96718788228420168440864793),(1305,1387137825643986969),(1306,846776246755033139),(1307,2941249),(1308,10367646665915360477216),(1309,9335097462319832473764),(1310,22818627604),(1311,9371815265544851341364),(1312,37385543032852),(1313,38486598369318),(1314,50579682566164),(1315,1144052859924390009),(1316,38688024574640083901292564),(1317,1396151622304055327),(1318,1148557009711120574),(1319,7748643078349450092307683752714260),(1320,1396185707835744309),(1321,70377267453983),(1322,22818234460),(1323,139102718107808),(1324,89464347812967061796225029),(1325,2398346975800010727444),(1326,16712122600),(1327,846777347407683732),(1328,267426484283635801780595769380),(1329,76471679362599595298521236),(1330,8191196642473344655502),(1331,14093889002893577035807),(1333,945894393560854487196217425982),(1335,819740897712480277),(1336,1139543211641315501),(1339,9408979023553701380196),(1340,77078356084380282144030774),(1341,572024230268092478),(1342,10604437637),(1343,6308986900),(1344,869298644079460514),(1345,60480119423014),(1346,614075085788296581294037450872),(1347,316946806270231605805400326182),(1351,139654889455711),(1352,139104060407987),(1353,10846928735012546469897),(1354,8590925918),(1356,70376865202270),(1358,70124745022643199228035236),(1360,9408708773487305965734),(1361,423374101181308948),(1362,1139548160853319868),(1364,1022420481855627428),(1366,132507124932784),(1367,311992929939422357805041467422),(1368,8892199939423304261792),(1369,125733008115371542095659088),(1370,67102393539577835217404049),(1371,614081130122138649675026276472),(1373,9408978989464948195503),(1374,9076626847213997645974),(1377,67102172214685994126139542),(1381,576530579479601183),(1383,170427993604115),(1384,8781650092015765151889),(1386,1135039057156775977),(1388,8121024606),(1390,8449437547608159887508),(1392,1080969466973855761),(1393,118757993996381),(1395,1540349833776758920),(1396,77078097884006443725979810),(1397,1144046255405473857),(1401,1139548160517439645),(1404,414368551261118484),(1405,1148555360443310239),(1406,76473671863186975331123381),(1407,27984953364),(1408,262463237744544753136515039236),(1409,1148557009710989502),(1410,76472970796818191319736488),(1412,1032535084037082625523725967380),(1415,13577380161132121882672),(1416,1396185707164516383),(1417,3023129),(1418,238046415101960),(1420,139100838273117),(1421,153935184920601),(1423,153933775577107),(1428,139102986404027),(1429,1387212592770359321),(1430,1720445434923434075),(1431,981897982156210240),(1432,7464243680949863555151115881676837),(1435,22818824212),(1436,1148524020469465247),(1437,8449455565305607004329),(1438,22951976991),(1439,58337607596435821894566047),(1440,609124837009795012066576548008),(1441,14647975838707683164185),(1442,314468810017930061361778638892),(1443,111225898343048036049813584),(1444,8892393620597372231855),(1445,869298093987987519),(1446,14093889002893576904751),(1449,9335178533160036696237),(1457,1603340298196131876),(1458,1139542110049312935),(1459,14905446628855839596585),(1462,106115557138460),(1463,1139516820879220884),(1464,544992731664162836),(1466,1139516820879220900),(1467,13134550210374026240036),(1468,2576128490155799620174094440783916),(1469,9335043396581295685780),(1472,13134568226422339960883),(1475,1842008535035191302),(1476,2941239),(1477,76473671809121789301661864),(1479,89464348029139843910148101),(1480,11437229051169969840137),(1481,15680200863405396246536),(1482,257506036793989633953746812936),(1483,106115557138606),(1484,1603340298196131908),(1485,14093889002892771704891),(1486,316932297389292598356305248281),(1487,1387144422915194909),(1488,1148557009375109293),(1490,18777556485582550582353904863763816454),(1492,7121289989799294664879),(1493,1148557009912447198),(1494,38688024583653880225800212),(1496,1135012667871666289),(1497,13245230645675735433224),(1499,1117025213370474616),(1500,626472622171531067616874700920),(1501,1139543212245352635),(1504,14094388903002306756670),(1505,2801671),(1506,103366442524835),(1511,8560316189677488537798),(1512,227053312335910),(1514,140204444549336),(1515,1396151622304153647),(1516,69288565126371709874699922422316285972),(1517,51679194226713),(1518,74355948497810652570968233),(1520,153940822007828),(1521,118761148645535),(1522,210564664803378),(1523,76473782453559625508921365),(1525,1139548160853319900),(1527,103670111907404559657271376),(1528,122060287508573),(1529,8892375604549595537584),(1531,14093889002892973293630),(1533,1139543212849692877),(1536,262470492037476332790507159556),(1537,8892375604550803300525),(1540,9335137996365948010660),(1541,1148557009912316094),(1542,3383366),(1543,69825162633236),(1545,132506990739632),(1546,708130115659372115452030607389),(1547,13245338775502938030142),(1549,1603343596999450660),(1550,132506051084448),(1551,186923352809492),(1552,8590925894),(1553,8590925891),(1555,70376864899125),(1556,1148557009375502556),(1557,1261037034802487321),(1559,38485054693401),(1562,153935990202393),(1563,999920078052122781),(1564,887308094182588581),(1565,306277763567206420),(1567,3088454),(1568,139100369084573),(1569,71335183677961894706487477),(1571,15976740414958695014438),(1572,76473745654669071571681461),(1573,9335178523264364986522),(1574,96718751587136349269319728),(1575,71335183677961894706446504),(1577,1085489570752233617),(1578,120960776274015),(1579,1148557008569901229),(1580,139102718107681),(1585,1139548159443738781),(1586,1148557007965921437),(1587,8449478083853298245780),(1588,8121024582),(1589,140204712566941),(1590,136903694672041),(1591,188570405363762),(1592,292764215905869849),(1594,13134550210372281212969),(1596,229265019519026),(1597,1148557009911931039),(1598,119860593524760),(1602,1112492474403037317),(1603,544992735690924057),(1604,3514462),(1605,2547806),(1606,51681207705653),(1607,1261024939771830280),(1608,16711983288),(1610,14831829012),(1611,14832279646),(1612,5679671446245890035720299403747348),(1613,238045945298952),(1614,136901547188393),(1615,136901480063145),(1616,16712122552),(1618,16711606453),(1619,14966030356),(1620,38387121262791736162459665),(1621,2801887),(1623,69827109388319),(1624,14647034586385428398084),(1626,846777897163456563),(1630,1112492474403037348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a02bc0eb12a5 0x1b82061c861029a 0x297c36b899505de 0x20409f40cd8582) (w 0x24dc0a540eb8f72 0x1f343e080d50d96 0x6c26386250b36 0x26b20a5c4fd002a)) (q (w 0x3cc07b8b1f01aa 0xc7e2f6821285df 0xbd4025868f01aa 0x24dc177813d0f3e) (w 0x1f2c38d86cb12de 0x18943e687c30f82 0x1e02177c00118d2 0x10ce26385010c4e))) (q (q (w 0x242c1e981b111ad 0x180438886bd0506 0x6e41c4881d0566 0x5ec07b88e3100e) (w 0x1c6c39a815902fa 0x1e1c4b787cd0d96 0x18943e089370f86 0x2db42ea89e48507)) (q (w 0x25ec5254469862a 0x248423488e31762 0x3242198283131e 0x1ec425a80c501aa) (w 0x114c38d896f126e 0x1f043e48459089e 0x18941f287cd0f86 0x20a44238c6908e6)))) (q (q (q (w 0x131c26e84f511a2 0xa0e00480150036 0x2dc4239815b155d 0x138441480d318d2) (w 0x5400d84c70506 0x10ce06486268507 0x25bc49b84b501aa 0x1f0c3e084530f02)) (q (w 0x11cc31283e50a02 0x6c26385c918d2 0x2abc2398c6888d3 0x6c263846909c2) (w 0x13840a54469802a 0x1ab440b87ff1182 0x52e00d84dd0506 0x180445b86bd0e3d))) (q (q (w 0xe2440e834511de 0x12d45f3865502c2 0x1f0c38d896f0f0e 0xf9422986250f9a) (w 0x1ab432084c70b92 0x11ee27e801b09ba 0x36440f840d0969 0x24dc41281291852)) (q (w 0x1f04342871b12de 0x189447787cd0f86 0x254c1c4815d068a 0x1d1421e82ef1032) (w 0x13f40a5847b09c2 0x137414186ad08d2 0x36600a801b098e 0x4a6356888d0d31))))) (q (q (q (q (w 0xdcc19583b717b9 0x186c160814b94be 0x63c00b83028507 0x166c0628282802f) (w 0x30c00b844511c6 0xb0408b8245029a 0x1d244a940c38c36 0x9164238831029b)) (q (w 0x2594049801710f9 0x2dc200bc61b0582 0x20ec471428382b2 0x34c00b82830252) (w 0xbb412b80c3048a 0x13d406c80091366 0x18f200bc01b09ba 0x207426d86010d7a))) (q (q (w 0x213c3fa88ad0712 0xf940ba817b02fa 0x56407980d30862 0x31a423984c709ba) (w 0x25bc3e686cb0e36 0x205431287c30f0e 0x9a2061c01b115e 0x5ac14680f301a6)) (q (w 0x1ec43e686cb0d0a 0x319206cc6250f92 0x289418f412989ba 0x1fd406c88ad0252) (w 0x263c29188b9094a 0x25bc49b88bd0186 0x1f043e5871b0d96 0x205431287cd0f86)))) (q (q (q (w 0x6c26e84f50002 0x27ea061c017115e 0x10f4557859b01aa 0x26c2094c01b098e) (w 0x1904122c677077a 0x30c455861b117a 0x137427a801710d6 0xa740d440178036)) (q (w 0x162c10380c38526 0x1a3c0ec879e84af 0x18fc16c84b5005e 0x1c6c3e585ef056a) (w 0x1f0c4b787cd0d42 0xca400841d98d9e 0xd1c5ec401190de 0x14ac34782b905ae))) (q (q (w 0xa0e4b784b5081a 0x2184471867b0f49 0xe344cb42ef914e 0x1f4447782b7045e) (w 0x1f343508b9f05b6 0x5741a780db0c3e 0x1e045c384b4845f 0x131c557850108a6)) (q (w 0x1ddc0ec877086e7 0x17bc26383730b3e 0x214a0ecc7c312de 0x11d21b9c17502fa) (w 0x18943e1896f0c66 0x10921c6c01701ae 0x186c4148b03077a 0xe34408880b102e)))))) (q (q (q (q (q (w 0xe3600d84dd09ea 0x156a222c17910a1 0xe0a234cb9f0c02 0x1f044b789370c66) (w 0x5c26386250f86 0xe0e00d838d09c2 0x205c41482d31031 0x122e0ad8b7088f7)) (q (w 0x207c141841b129d 0x1f0453c86a113b2 0x189434287cd0f86 0x186c4fe822f0b7a) (w 0x205c414847b0e8a 0xe0c27e848b1036 0x13d41c680db09c2 0x5c00d84c709ba))) (q (q (w 0x2254049884c845f 0xb4c44b4283914e 0x1bda1c1c8a7112a 0xe4c22984b50c7e) (w 0x1a7c1f282f3097e 0x6c26381d909fa 0x1c6c1768015056a 0x24dc3e1896f0f9a)) (q (w 0x5c11786250f82 0x1edc29981a683b3 0x1a5c34487470db2 0xd2c08c83530d72) (w 0x263416b84b5005e 0x1a844b781d901b6 0x1f343e187c10f96 0x18942f782b5002a)))) (q (q (q (w 0x400b822f05da 0x289a00bc01b098e 0x6ac18041d98362 0x6a2117c2eb130a) (w 0xf21a5c3bb076a 0x1afc00f817d016e 0x22fc51f888f133e 0xc3c494889109ba)) (q (w 0x1c9a00fc8d311ca 0xe36187817d06e2 0x5e4120c2410555 0x2124245886310ca) (w 0xc3c00f80d7071a 0x4454801b11ca 0x20ac46989291122 0x114c25a401f802e))) (q (q (w 0x270c11880c507ca 0x23fc00d84c7022e 0x8c64d980171252 0x8c442480d31075) (w 0x24dc3e1896f11a6 0x20ac00f86250f82 0x23fc23a4231802e 0x11a431280d7002e)) (q (w 0x114c094847308ee 0x8c445f80d7096a 0x1a844b7893713b2 0x1f343e187c10d96) (w 0x6c415801f0c4a 0x200200fc01711fe 0x34c42480c50422 0x6c421141299056))))) (q (q (q (q (w 0xddc17282eb0c22 0x1e9c021868c8463 0x218c28081050ef6 0xaec1ac42ab91fe) (w 0x1e4155881d1462 0x9440bd8139026a 0x3642f58809050a 0x28c09488e50d0a)) (q (w 0x22fc1bb8459089e 0x34c06b884907ca 0x31425680d50192 0x1e1c49b87b1063e) (w 0x1cd438d86cb12de 0x1f0c3e087cb0f92 0x31a423986250f9a 0x137427a80011056))) (q (q (w 0x24a447f801b098e 0x230200bc01f002e 0x22b200dc9b3062a 0x6e00d88ab061e) (w 0xfb414782990179 0xedc474401f875a 0x28e13086e080f3 0x12745fd86530bf6)) (q (w 0x17342fb40bd8b66 0x116c1b186e10186 0x19042d986510ca6 0x4a6537881681b3) (w 0x2b62128c1950a75 0x162c2fc4017802e 0x6fc2ae42ab8946 0x146420e89fc86b3)))) (q (q (q (w 0x1de21dac4290922 0x6409f44238032 0xe8e1d181a8827f 0xdac15283ed1752) (w 0x1034600445b911e 0x20c308898a88d3 0x4e417282310356 0x1ea2118c92d05d6)) (q (w 0x6ac65e4475820e 0x122e23a813488f7 0xfac23382a30105 0x11d4129848b0266) (w 0x4cc2b98a8e8267 0x298c423413389ea 0x6340d581af0266 0x2db435a8c6705d6))) (q (q (w 0x20a40248a628267 0x31409980d31022 0xfae62082e48267 0x238c06987431072) (w 0x4ce06281331032 0x119e0ac8b710091 0x11d640886bf1051 0xb0418080e705dd)) (q (w 0x6bc531886111a2 0xbac4c2818d0356 0x39c4e682ee8917 0x23440e882c1123a) (w 0x122c1b58b9710c2 0x25bc49b831e8917 0x1f043e5871b0d96 0x1894266c7cd0f86))))))) (q (q (q (q (q (q (w 0x136e1768015099f 0x423384750916 0x21bc35f88d08917 0x1fbc642822089db) (w 0x1a5c05885bf01ca 0x45c0b280f100b6 0x1b4134840d087a 0x25bc4ec87b1096a)) (q (w 0x1f043e488070d96 0x9c415187cd0f86 0xeac59f861f13a2 0x21844858921148e) (w 0x196c35f859d11f6 0x5c27d84f709fe 0x1b60ec82c108ea 0x8860c68b751119))) (q (q (w 0x247410180b705dd 0xd6c5cb898703a2 0x13b411086bf00da 0x4cc24584670002) (w 0x2400b84ff0cb6 0x4233847509b6 0x196c00484ff0266 0x39c3c1406d802e)) (q (w 0x7441dd82fd01d2 0x21cc3948a5f0dc2 0xbbe00084ce8443 0x1a5c3b6805b1441) (w 0x1024206843d0c4e 0x394058852b1382 0x289c4fc88d9032a 0x5c27d84f703b2)))) (q (q (q (w 0x206417788c10582 0x2a4c3f7446791aa 0x1c1407889730dd2 0x1f0427086cb13b2) (w 0x16fc30f89d10f9a 0xc1414988df0cfe 0xbf405b80e50406 0x1b8412681d10776)) (q (w 0x5dc41c87f908ce 0x13dc000815902ea 0x2304110887309f6 0x214c46a881905de) (w 0x5b2233c01709fe 0x2e40a8416d83aa 0xd2c0b68783016e 0x21cc51389f90356))) (q (q (w 0x27c4b344758582 0x1b4c3d880f1024a 0x187c3e687c90d96 0x19fc2df816501f6) (w 0x97c46f87f902a6 0x80c13882930522 0x74417e80b701ca 0xddc1ba86e10696)) (q (w 0x119c23a83450e86 0x214c17788c10442 0x2354439881911c6 0x2432d813300da) (w 0x1b600b84ff09ea 0x31421882110e7d 0x1c9a07dc815013f 0xbbc45581258482))))) (q (q (q (q (w 0x22f4427817901f6 0x22bc43588ad102a 0x13fc27a800900da 0x1264056406d802e) (w 0x20e0d581fb0106 0x2b6178896305e5 0xacc17489470105 0x112c00c8097015a)) (q (w 0x1e0c0218697087a 0x20e18a82ed002a 0x264178837f02a9 0xba400981a90566) (w 0x6bc040807f01da 0x4240828083001a 0xdcc09c8135020e 0x35441c87431372))) (q (q (w 0x214c06280d30192 0x31a4177887311c6 0x13d4000875b062a 0x5c27d84f709fe) (w 0x1c6c17680150f82 0xbba03fc6250f9a 0x22b440a88bd01f6 0x6c176801500fe)) (q (w 0x2b6400484f500da 0x1b61a181a88037 0x1fe370834b1389 0x5e4092408386ea) (w 0x3ee14c8252812f 0xdbc1af89870d5d 0x4ce1d483a2824b 0x251449b8355097d)))) (q (q (q (w 0x1f3438d838b0f82 0x88600b86810c3e 0x4256840d04e5 0x32406a86968483) (w 0x62e120818a84bf 0x4d4084800d011d 0x552047c17509de 0x264248848704d6)) (q (w 0x23c00880eb01da 0x4d409c8109020a 0x4a40ba84ef06ee 0x13fc428841709ea) (w 0x90421e4011802e 0x274425a821308a6 0x25bc3e686cb0022 0xfec27d84f70f86))) (q (q (w 0x187c3e08937097e 0x234440b80170d02 0x271407387ba8023 0x2654370834b02da) (w 0x2044414872914be 0x270c41e408f8582 0xd5c21e40eb9216 0x34c07580d50866)) (q (w 0x1f0c3c3896f011e 0x13ec27b87c1126e 0x28144d983fb002e 0x34c4e1882c81db) (w 0x13fc076880d10c2 0x62a076c9b3002e 0x114c21e87cd0d96 0x1f0c4b784b513a2)))))) (q (q (q (q (q (w 0x12fc1fd84fb09ee 0x1a0430f87c1126e 0x23c406418b802e 0x1a04076861e811f) (w 0x62c00d8009002e 0x12fc00889b3011e 0x1a0430f87c1126e 0x5c27f80090036)) (q (w 0x11ea008c01b0442 0x2b0c1a583030656 0x1fbc2df8824811f 0x9340e881cf04ae) (w 0xc44fc83630dc2 0x1a5c05880e5035e 0x280c40b82c11022 0xfe438286e9087a))) (q (q (w 0x2dc04181d88063 0x8420680e5103e 0x106c01840219022 0x24dc25f84fb09ee) (w 0x203440b802113b2 0x205c41489b309fe 0x45c41d80170002 0x274422987c107ca)) (q (w 0x12d41fc84fb09ee 0x187c3e1896f018a 0x4411080170d02 0x1a0454c80090036) (w 0xfaa008c0170036 0x263c45c402186ee 0x3b64d385e08063 0x116422780310bb2)))) (q (q (q (w 0x10c4069817507ca 0x12d425784dd102a 0x1f243d887c312de 0x22bc00d86810c3e) (w 0x213c27d84f709ea 0x886008801709fe 0x3b2015c02b1029 0xac501844d08aa)) (q (w 0x1f243d887c312de 0x4427b84fb115e 0x1a0430f87c1126e 0xc42ec80170036) (w 0x12b421884ef02ea 0x13fc42784f5005a 0x4445e8221002e 0x4400d88150316))) (q (q (w 0x141428481368023 0x1a040088a988057 0x1fea008c0170036 0x35c218814502ea) (w 0x19fc47a801b859a 0x113c5a3801a8063 0x12d406d83e508b2 0x1f0c3e4896f0f62)) (q (w 0x13d4008861f184e 0x5c27d84f709fe 0x25c40c40ed89ba 0xc4076418b9052) (w 0x5c27f84f50022 0x148a018c22509ba 0x27d40d440ed892e 0x2d341ea42218696))))) (q (q (q (q (w 0x6841568b45044b 0x9ce2e285e28483 0xadc0178241081d 0x25145cf82db0bfe) (w 0x1f343e087350d42 0x44340834f0c3e 0x1be439c8705095a 0x5c27b84fb08a6)) (q (w 0x20440c5424187f2 0x422382128317 0xfe400b84ad0022 0x1f0c4b787cd0d96) (w 0xa6631287c1126e 0xa6440689750315 0x422983e50482 0x5c27d84f709fe))) (q (q (w 0x11b2120c03107f2 0x1f0449b84f70c96 0xbbe34089d10c3e 0x904643880d0316) (w 0xd56008801709fe 0xd5e2268455168d 0x1ec4277801b06aa 0x187c4e887c90862)) (q (w 0x13d4166818b0d02 0x5c27f880d0062 0x441208c871052 0x62c17789748317) (w 0x5c1208c870002 0x13bc00d83570022 0x1f244e887b10862 0x62c4ba86250d02)))) (q (q (q (w 0x41208c871052 0x13fc27a8011059a 0xf9200dc031002e 0xa64643418b88a6) (w 0xc4008801b102e 0xf42004cad90012 0x6e5f5857f0b5a 0xca4253826117f5)) (q (w 0x21844a680648063 0x6f410240659242 0x8cc0d341bd8066 0x1c6c05684be8483) (w 0x24dc00b82b50f9a 0x2400886250f82 0x8442b9400995b2 0x5e2828c7c8023))) (q (q (w 0x236c48b845b121d 0x245a056c6810cfe 0x236c18a81790d7e 0x99c33488590716) (w 0x187c3e08937128a 0x8462ca859910fe 0x1afc0bc8caf10b1 0x1a0446d8917062a)) (q (w 0x2444f887f0422 0x73c2ae42118002 0x85410c81cf8dce 0x99e4ec85970b2a) (w 0x59c41f80e3139d 0x2c4064877501e6 0x24dc5e182668533 0x25c14c88da84cf)))))))) (q (q (q (q (q (q (q (w 0x5b44108267122e 0x19a427f837f10b2 0x1f0436589450cce 0x166443f861f0f9a) (w 0x26cc000889f0b2a 0x2445a82111192 0x84446489b3015a 0x22d4000889f10fe)) (q (w 0x16541ac40ad8012 0x166c41042118b2e 0x73c10c80b304cf 0xbfc46d83bf10b2) (w 0x1c1c4ec82111542 0x166430f87c30f82 0x42cb8595042a 0xb04056891b0c36))) (q (q (w 0x2445a88c91366 0x1a1415f89168167 0x246c43f80df11b6 0x24dc5e140df9192) (w 0x37c30f80b30f82 0x2b4000889f09ea 0x2445a88c91366 0x245c5d0890e8167)) (q (w 0xbfc46d83b70d0a 0xb0430d887f1542 0x844644879681bf 0x26cc0598a9901be) (w 0x2b448d88b51192 0x31456e40b38012 0x37e5cc84b51206 0xb417382510f45)))) (q (q (q (w 0x1cdc3a6402d818a 0x1784146848f0a02 0x216402b890f161e 0x10d421c887f0b26) (w 0x13d448d85950876 0xb44e8826709ba 0x23ac21a8593122e 0xaf43e487b1015a)) (q (w 0x1c1c15980df0166 0x25bc3c385970b32 0x187c000889f0f86 0x24dc5e18009116a) (w 0x89a0e7c61f0f82 0xcc448b84dd14aa 0x1f0c4b781cf11b6 0x22d4000889f0c3e))) (q (q (w 0x73e00480ad1236 0xb42648be11041 0x105c20d84070b16 0xacc15e855b01be) (w 0x25bc3c3870713b2 0x1f343e187c10d96 0x164c3428625121e 0x165c2ca84350b32)) (q (w 0x2cc000889f11d6 0x2082016c009116a 0x89c0ac80c516e2 0x245c01688db0d32) (w 0x444f887f039e 0x24056891b116a 0x6e40138456805b 0x2b625a80f50b36))))) (q (q (q (q (w 0x6540d88b631205 0xba41bb883e81bf 0x245c05680c501a6 0x251415982bd01be) (w 0x25bc3c38707126e 0x1f04634871b0d96 0x208446d87cd0f86 0x166401683150c4a)) (q (w 0x227c47585970876 0x2cc00488b50002 0x35c410402d95b2 0x2ce004802d015b) (w 0x3d4549802703e9 0x20842ad855d0836 0x23ac2cb8595042a 0x1f044ec87cd0d96))) (q (q (w 0xae405984b50c3e 0x166438382b50002 0x187c3e1896f0b2e 0xd72059c009005a) (w 0x37e39383a5051e 0xad4312853f0f81 0x28bc1338858839f 0x2cc340891b122e)) (q (w 0x2401681cf1192 0x216404b891683eb 0x245a108c87f09fe 0x236c108891b05a6) (w 0x227c27a80ad03ea 0xb40e788c90002 0x246a056cad90012 0x1a040fa88590a16)))) (q (q (q (w 0x208446d80d70b36 0x73c46480ad061e 0x2444f802d0166 0x39c47c40018002) (w 0x34c413400981d2 0x327445d402d908a 0x249c30d814a815b 0x302c45e40b38582)) (q (w 0x2124069882a8297 0x7d64e18924839f 0x40168001018a 0x2b600080ad193a) (w 0x4108c1271175 0x20b4069880c842b 0x9465b789248433 0x7d206fc17d01bd))) (q (q (w 0x23c0b641f58002 0x13fc42f81750012 0x75444482c109ea 0x11e4265818a811f) (w 0x50c0a084b50cda 0x58436a896f0fc6 0x1db43b28a0f0722 0x2453f84bd10be)) (q (w 0x2784492426791ee 0x23c13383030c0a 0x75408b80010582 0x384071882711f2) (w 0x23e00080ad03ea 0x2494172899500fd 0x1ca444482c10012 0x11e42fe890080ff)))))) (q (q (q (q (q (w 0x50c53383970cda 0x1b543c387e307b2 0xd140ca824d0e6a 0x137c3b68765141e) (w 0x12f417282e70dc2 0x13fc1c8892514fe 0x209c0b3807f10be 0x23dc1608a051212)) (q (w 0x1fe00088451112 0x1b142ae8a9301e1 0x7d6395872f13b2 0x2a1c3da8a931441) (w 0xf6415685a70bc6 0x1b942df852b03ea 0x1b420fac7450e0a 0x1de270840900ee))) (q (q (w 0xa6627b84fb03e9 0x12ec26f841903e9 0x14ac03b829914fe 0x20142df85851212) (w 0x9c40618291123e 0x9340e883050406 0x27e41a286e106c6 0xb0417681dd0012)) (q (w 0x209c0b3888911ee 0x1b20fac001124a 0x2e41a58721138a 0x27e451380e50356) (w 0x222416081f50106 0x1b60008845124a 0x3f423c80451801 0x50c25a866d004e)))) (q (q (q (w 0x25bc3f180f10282 0x1d9450786cb0daa 0x12f427084df0eda 0x217c27f839114fe) (w 0x1fc413816700da 0x23dc056808f108a 0x6ac17140458002 0xbfc1de83b70656)) (q (w 0x38407188f903aa 0x186c44482c10166 0x1b60008045124e 0x2fa03fc99500f1) (w 0x249430a80cd09aa 0x281430d82c10a5a 0x1b84492408f8002 0xb04047807e815b))) (q (q (w 0xf1442580011112 0x444480ac80ff 0xbfc0e889f9011f 0x2dc0728a7d077e) (w 0xb8a056c61b0582 0x1e455e81ab011e 0x186c036807f015a 0x44448045124e)) (q (w 0x2e92022cc9d0582 0x2fdc1e18c1b073e 0x27bc48f82e3032a 0x1e1c3ca87e3072e) (w 0x12f43b28769141e 0x134550892709fe 0x38447c804303aa 0x774004885f04a2))))) (q (q (q (q (w 0x242449682c105da 0x1b6000836903b2 0x4ca03cc2c1045d 0xc0c17e8cbd0356) (w 0x1e407088f903aa 0x23841b4892d00da 0x327416080011112 0xf4492406d808a)) (q (w 0x44708251016e 0x2a0409989c4807b 0x2e447c407986ce 0xbf40d481d50686) (w 0xc040998605138a 0x1e44fc8a270356 0x22244708251007a 0x1b464f82c10002))) (q (q (w 0x1f8c1e1403d808a 0x1163b48a0f0f2a 0xf4000826f1175 0x1ac05b82fc807b) (w 0xc14102820904ba 0x6c450281dd0b0a 0x24240ec86e103a2 0x22ea036c889124a)) (q (w 0x401e83130616 0x1e61fb84b4807b 0x12fa03fc765097d 0x11cc237847717de) (w 0xa6c55b408f955e 0x25a425f40ad894a 0xa9401c86788167 0x2fe25485268073)))) (q (q (q (w 0x33632185091771 0x24941bb89e118a6 0x2a41c38a0883ab 0x2b455b808d0522) (w 0x75411880e111f2 0x5ac402888b094a 0x7741bb892d104e 0x4492852f1112)) (q (w 0x59c41340ad82b2 0x137400080ad108a 0x7d628487f083ab 0xddc4f080cd131d) (w 0xf92066c175124a 0x13dc27d822f8812 0x8c406289411482 0x254c4138927019a))) (q (q (w 0x249408b837702ea 0x1424076425189ba 0x194422e852281db 0x976320850b1162) (w 0xe2c3cf8cb105e9 0x1b0455787451272 0x29040798473081a 0xb44138c2f17b6)) (q (w 0x94442284e109be 0x5409d800103aa 0x17da0eac001119e 0x1b8432782930b9e) (w 0xa660b38a4484a3 0xa6e4138845005a 0x8c415fc0c51489 0xddc0ba80ad019a))))))) (q (q (q (q (q (q (w 0x754413829b09de 0x1fc2056c001124a 0xb45d641d58a1a 0x8c6413834506ee) (w 0x2784177c4dd0535 0x2524493864112a6 0x441381610462 0x2b442f89250712)) (q (w 0xaaa056c001119e 0x12f450787e31782 0xa94493839d09fe 0x1d9c33542fd8d62) (w 0x18dc493839d09fe 0xed2180c99f0d5a 0x2c0c20b85430762 0x24dc49384bf044e))) (q (q (w 0x1a6c3ab84ff00b2 0x146c28a84b314fe 0xbf457e830109ba 0x5f44ac802d104e) (w 0x14bc44486bf02b2 0x249405688e106d6 0x2b601e8001119e 0x25bc3648a0f0425)) (q (w 0xbc417ec7150e32 0x209c4cf88e10716 0x3141598611124e 0xddc17582e312a6) (w 0x15fc2a3430189de 0x32d417843038b5a 0xe2428043058462 0x1c0c3be83050716)))) (q (q (q (w 0x2f6c23984e109be 0x59c617829b05fa 0xc160168827108a 0x16e410182630351) (w 0x1844162865301ca 0x261c17582e307da 0xc14470836b030e 0x222446780150602)) (q (w 0x449289090362 0x80e2dc81a8830f 0x61a131ca3b0351 0x98a056c03d015a) (w 0x96c3708b3b1552 0x2eb20c3c209041a 0x211401681670716 0xd141b5837711c2))) (q (q (w 0x182c11c4209904e 0x83617582e70dc2 0x96211cc26d02ad 0xfc1ff81a900d6) (w 0xb8c2a48a3b058a 0x77459d82eb1552 0xfe2c281b11112 0xdac36b820d1301)) (q (w 0xb9c30582eb06c6 0x96639a87b4841b 0x61e0d889c7030d 0xbc212dcb8105e1) (w 0x92c25f42638e2a 0x1b2450780f301ea 0x9b664d876c8497 0x290205ac1030169))))) (q (q (q (q (w 0x26a081c0d302ce 0x106426f8939126e 0x250449f8a450d82 0x3ca171c16701e6) (w 0x7343b542e79472 0x2f945cd43018836 0xbc42ff8668860b 0xd5638d8331928a)) (q (w 0x1e7a056c1270159 0xd5e34b824b0e32 0xd662048459137d 0x72e2e081cb0ab9) (w 0xa342f5825907b5 0x122425287f502d6 0x4056821084b3 0x84649884ae815b))) (q (q (w 0x6a43f885cf0555 0x191432185b30186 0x279c44486550cb2 0x8241aec58b0946) (w 0xc6446784dd124a 0xd9e01e80ad0002 0x24941b4c4ef0199 0x252442f83670536)) (q (w 0x233c18a88e10716 0x2b418c8001007a 0x18440148af286cf 0x1c6417a402985d2) (w 0x30bc12583570096 0x10f41f286ab02ce 0x12e204840d095a 0xcfc22c844f1565)))) (q (q (q (w 0x12c08183e50b7e 0x1a7427b84fb002a 0x233c18a88e10716 0x247c0ee8827007a) (w 0xc64000890906ce 0x204014424b815a 0x10c08288f9035e 0x31412f8139026a)) (q (w 0x3d2014c4ef02ea 0x1b2c49b80438372 0x12cc1ab87610eae 0x103421e86ab0052) (w 0xa648481dd0812 0x1d843ab85bf06a9 0x24941048029095e 0xd9c48f824b0536))) (q (q (w 0x1a7442f84fb09ee 0x238400a838b1292 0xf44678827062a 0xa600080ad0632) (w 0x60a040c1090fe1 0x3d417a879f008e 0x1db4360816b0e36 0x11e25e89eb1282)) (q (w 0x2abc1a287331461 0x3cc23989530d92 0x138461784dd17b6 0xb414d816709be) (w 0x249432089e1108a 0x238400a8029124e 0xf44678827062a 0xa605683190002)))))) (q (q (q (q (q (w 0x5ac138888b040d 0x60e0ee83d707aa 0x3d4013c0270969 0xd1417480c5008e) (w 0xbc40df82b30306 0x1c6c39a81dd05ea 0x1d944b7876d0d96 0xa4401d4047897a)) (q (w 0x5d40e982070272 0x104c42f88f900d6 0x28ec2a489490352 0x184c16182c5124e) (w 0xddc27782e912a6 0x22240ee80c5005a 0x9a201dc5850362 0x1cd43d88183079e))) (q (q (w 0xbd43b0875d037e 0x417e84b51482 0x249c27d83e508a6 0xddc4c88953123e) (w 0x24940d8852f022e 0x131c26e85850002 0x247c13d83da8307 0xd444c887330e02)) (q (w 0x11cc21e86c90692 0x13840798bad0462 0x60c4228167185e 0x249401d8827098e) (w 0x24f20c1c4dd0002 0xbc43ab85ff128a 0x247c49382fd0966 0xddc277899112a6)))) (q (q (q (w 0x60c14d81af8a5e 0x6c4413803b008e 0x11e0008585124a 0x2be426384e1011d) (w 0x247c20385a317b6 0xc0c2a4854702ce 0x27843038845005a 0x217c320850b0cee)) (q (w 0xdfc1c58389124e 0x6c44138585008e 0x233c0148001124a 0x5418a831911c2) (w 0xa600080ad007a 0x1e1438d85a304b5 0x1a744f5876d1286 0x126c4584047897a))) (q (q (w 0x18b428e86050946 0x11c27a858d0986 0x22cc01e88ab095a 0x401488bb117a) (w 0x12c4df404789ba 0x1a7427d84f70a56 0x185c32888bf0b46 0x1634261862d0c0a)) (q (w 0x205400a84dd008e 0x22b401e88ab03ba 0x22f445980ad0636 0x11e00080291176) (w 0x1a7442784f5186d 0x18b430b88bf1292 0x10c4277858d0986 0x22fa047c0011176))))) (q (q (q (q (w 0x22e412e85ff127a 0x25142778c5305e2 0x20d43fa884f0e36 0x58427a87610eae) (w 0x12cc0ac816702d6 0x11c0478a4514fe 0xf44558815117a 0x445d831b115a)) (q (w 0x52a023c029015a 0xe2445f884f0a16 0x11c047c37f0716 0xc6c456803d1156) (w 0xa405680011176 0x52e13589b0808f 0x22e42d182590a39 0x1a745f5865109ea))) (q (q (w 0x2f5431688bf0c0a 0x160c45e84dd0986 0x205418d88ad008e 0x22ec01e80ad1156) (w 0xdb20c1c0010052 0x22fc42786170c82 0x60c1bf838b0712 0x22b401e88ab117a)) (q (w 0xa445d80ad0636 0x13bc61b41838002 0x20d451282988373 0x213c27a88bd0372) (w 0x2f5445f89490d3a 0xf445588150986 0x160c056831b115a 0x401488bb008e)))) (q (q (q (w 0xf4455808f0306 0x445d831b115a 0x2a0a014c029015a 0x1f8c535403d8836) (w 0x12e43b48a0f0f2a 0x11e20c84fb0b8e 0x49a047c001104d 0x60e04780ad8632)) (q (w 0x1c820e9c37706b9 0x27e432a80e5016e 0x92e18582c114be 0x3c429587fd0d85) (w 0x304c0ca80590b46 0x1b42c582050416 0xd8c37080c303a2 0x211401681670496))) (q (q (w 0x1a0c48f8a7103a6 0x4492830b1112 0x223c1c6824a83a7 0x534493424b86d6) (w 0x222412588e103a6 0x53600089250616 0x194c3c4852b0155 0x2dc25987210eba)) (q (w 0x24240ca81ab01ca 0x76452f8a2713f2 0xb418582c11112 0x74e24b82508157) (w 0xdac48f868311c1 0x2ac3a4892703a6 0x13bc27284eb0fe2 0xc2c492814d09ba))))))))) (q (q (q (q (q (q (q (q (w 0x2b400088cf1112 0x12a055c0290306 0x2f6c08184df09f6 0x1374066884502ce) (w 0xe2c41382ed002a 0x3341b4829a819b 0x13bc1ae40cd924a 0x26a0a6c92506ee)) (q (w 0x1384206804b0cbe 0x5414d810309be 0x2f6c617847305da 0x3cc36089371272) (w 0x209c4228167005a 0xd8c0618c128137 0x26c484803f0b5a 0x22240ee858b029a))) (q (q (w 0x217a0c1c001124a 0xdfc1c486790472 0xa3405b80b907a6 0x1b84445806f00d6) (w 0x161401f8187068a 0x26c48481b1041a 0x3cc27a86c90e66 0x209c016816717b6)) (q (w 0x211444482ed03ba 0x1a0c493864113c2 0x44928183123e 0x249c26e8c0e80d7) (w 0x5f401686b106ba 0x2de1b588890d7e 0x16c07e80871801 0x3c40a0814300be)))) (q (q (q (w 0x137c27086cb0daa 0x13fc25e8a7f0eda 0x16e1768015073a 0xec402c84810769) (w 0x150c34d87f10ce6 0x13ac28d85150cee 0x190411384dd09ca 0x2bf402d89270d5a)) (q (w 0xb4402803f016e 0x25640be817f108a 0x1afc1b5882702b2 0xa4492806b11c2) (w 0x17e00088890156 0x1ae2e682931559 0x21e2d784110a99 0x6c411a84070205))) (q (q (w 0x534422809b1212 0x209c0ee8683123e 0x1b8455240b7924a 0x76a078c64100d6) (w 0x207412683d30576 0x2abc1a286e10712 0x137426f84e112a6 0x1ccc078891f0536)) (q (w 0x11cc36086c91272 0x250449f80f31212 0x2114016809b02ce 0x2dc493864113c2) (w 0xc5441388e1124a 0x5401481dd00be 0x444480ab05da 0x26e28781d480bf))))) (q (q (q (q (w 0x12a055c3b90185 0x40c4a08a4509ee 0x102417140fd82ce 0x17e056805e8283) (w 0x9d425d4143917a 0x118427a80c3082e 0x85c328851d06ca 0x18b430284a309de)) (q (w 0x3f20c1c5890986 0x14ac0c18835144a 0x205443588af1166 0x22ac1c581dd008e) (w 0x445d8143145a 0x7ec60940fd80be 0x181c07e85ad0606 0x22ec2c484c30c5a))) (q (q (w 0x17c0a182150002 0x50e2618bd481fb 0x22ec2c480fd117e 0x85207ec00100be) (w 0x22ec07e88ad0636 0x50a07ec05f0002 0x1a0c45f81838b1a 0x61e45c80011176)) (q (w 0x22ec0eac31b024d 0x61e0c388ad0002 0x4de27284eb026d 0x194c1f785b904a5) (w 0x17c07e818683b7 0xb4429e40298052 0x25bc3c38707096a 0x1f641c7822480bf)))) (q (q (q (w 0x1a8416d81a10346 0x2bfc39687df0ec2 0x449240fd896a 0x12f43138228830f) (w 0x27041678756841b 0x104c2a64215896a 0x84a0d9c5850366 0x1c3c49b86c90ebe)) (q (w 0x8a649a82258e12 0x1e6017802500f1 0x3ca11cc6070a91 0x96616d82518e16) (w 0x201212dc29d0be9 0x7a4467425d82be 0xc3c06f41e989ea 0x1d8409e871c81bf))) (q (q (w 0x35c2598a7f148a 0x9d62618c1c84bf 0xf4a148c16101e5 0x1c2c49a429986fe) (w 0x16420b842a858b 0x3d425f84a9080e 0x1b245078807096a 0x1c5438c816b12de)) (q (w 0x23441c5869f1276 0x35c2c48929145a 0xb3e01481871052 0xb4638a84dd0d15) (w 0x211c36189b5173d 0x9d40ac817501e6 0x142c51688d1056a 0x2342171c82901ae)))))) (q (q (q (q (q (w 0x1b0449c8a2d1356 0xb8c430816101e6 0x238c41480d7059e 0x30da167c1870052) (w 0x35c11442e38a16 0x5d428584b68453 0x79440343558986 0x1a740ac816b09ea)) (q (w 0xd5e341838b1276 0x130c1ab8bd51251 0x248413788d10b1a 0xa4167882911c6) (w 0x63c10242cf830e 0x7541674357831a 0x8cc3924187830e 0x18820eac2f304aa))) (q (q (w 0xbc25a42cf8836 0x26d44b782d91336 0x12d411784b286bb 0x8be4da896f173e) (w 0x98a1b3c40908d1 0xbc39e4263845e 0x2e7c16c84b50966 0xbc438a89b512de)) (q (w 0x31bc25e402f856a 0x1b3405a868c86e7 0x1a843cd80670d4e 0x12d461d8761068e) (w 0x102420688dc816b 0x3d40b3816b016a 0x35c11786c301e6 0x17fc10a80fc816b)))) (q (q (q (w 0x85615c83670c02 0xa406b81dd016a 0x1b0c3b28042816b 0x69c36d86a68087) (w 0x3d40b5802500ce 0xc39e402581e6 0x25bc1ae84b50966 0x28cc1a680250d86)) (q (w 0x9606b822505ae 0x2b44004808102a1 0x174c208841306fe 0x1294098842b127a) (w 0x5ac02c8417100a 0x251407980f5097e 0x1d843ab86cb126e 0x16140ba891f124e))) (q (q (w 0x12d40c584b280cf 0x170c3a9867c8103 0x2cc2098c18b09c6 0xf2c3a582db091e) (w 0x18e433582ad078e 0x12d42048131086e 0x25bc3d887e30342 0x283c0b3816b0d42)) (q (w 0x25043b687650ed2 0xa406b84bd14fe 0x170c1a68a4e834f 0x12d4229818b0262) (w 0x283c0b3896f0fc6 0x29fc4a082250eca 0x98a098c0d7097a 0xad427d84f70716))))) (q (q (q (q (w 0x98e5f884b2845f 0x7360e6841b1485 0xba1a6c4ef0849 0xc0a017c4f70716) (w 0x2e7a1b3cbeb0c1a 0x211406d838786fa 0x220a1cbc4dd09de 0x47c60a428f851e)) (q (w 0x29145898268873f 0x20140b5828d01e6 0x148c48f84a50d06 0x35c47b84f5131e) (w 0x13bc08b8029011e 0xe8e0008175030e 0x162c3f88031136d 0x2224076898f0a0a))) (q (q (w 0x69a018c17509de 0xc448f80ed8d06 0x61c04989270746 0x69e000808f11ee) (w 0x62a1d1c4ff1545 0x2a8c1d2c4f909fa 0x2914361896f096a 0xea642f816101e6)) (q (w 0x35c47b8117034e 0x69e0008029011e 0xab4380827907a5 0x26d439981a11266) (w 0xd3c06b86c30d92 0x10f438280f302ce 0x59c1a780d700ee 0x21203bc4f709f6)))) (q (q (q (w 0x1dc402817705de 0x9e642288f709ea 0x2741d8c2ad07a5 0x1b4c07c81a10256) (w 0x1a5439a86cb0d42 0x35c25988790ec2 0x250204ec167069e 0x24c493812b84f2)) (q (w 0x59c01480d7030e 0x23c00081a7108a 0x12f427a824484f3 0x1374320861b126e) (w 0x30ac14d89270d82 0x211413c885f0746 0x44448187034e 0x233c014808f01ae))) (q (q (w 0x21543da41a78002 0x16fc32a85e9068a 0x5ac14687f10c86 0x201424484910936) (w 0x5d427780850a46 0x249c018891f0d06 0x6cc13342458126 0x18141a581d1060e)) (q (w 0x2a4432883790652 0x14143f885b70cb2 0x1a0c12284f50a12 0x24c0188927123e) (w 0xa404780d71112 0x45c0d38909119e 0xea4000818709de 0x23c06b88f7022e))))))) (q (q (q (q (q (q (w 0x103a122c0010052 0x1d1457f80790e76 0x89427086c305b6 0x35c47b829b01e6) (w 0x1e64228167069e 0x190c24b84a11189 0x2fac1b388810036 0x13ec27b80788037)) (q (w 0x23c1228029034e 0x233c0c38093124e 0xf4432841a78002 0x250213cc5b70822) (w 0x59c01480d7034e 0x23c0008245108a 0x88c4d8895e834f 0x190430d8953126e))) (q (q (w 0x3cc49384dd0d82 0x69c42f83a30536 0xb34122884502ce 0x23c1e280d71112) (w 0x61c00088cf0052 0x916239818a834f 0x290449f8a45098a 0x126c248816b0fe2)) (q (w 0x13d40428523100a 0xea60ba811711ee 0xf1c3b686a11269 0x35c4a084bd06e6) (w 0x1c2c58d43b5856a 0xee615a8167173e 0xad406b83970751 0x21141da8c7110be)))) (q (q (q (w 0x61c0d383978772 0x69e014808f0002 0x13d427f82d3124d 0x267442f81591282) (w 0x22240c3830f012e 0x2384014808f01ae 0x318a1d4c001034e 0xd4c49a43bf8c86)) (q (w 0x26d45578b7906a7 0x2914361845308e6 0x2c6c520893f1276 0x13141df884502ca) (w 0x201424d84910fe2 0x35c47b80850a46 0xf0e0bc813b09ea 0x24d4151837f1431))) (q (q (w 0x1c6c35088050d3e 0x12cc422876102ca 0xf0c26e84ef148a 0x2902151c0d702f2) (w 0x5f41d2808504ba 0x137427a88f7022e 0x26d41a986fe84bb 0x1b0c4d183930732)) (q (w 0x56c61584e11276 0x217c12f825d108a 0x97606b88f70546 0x47c19382330435) (w 0xbcc49a8a2904aa 0xdcc3b6871b0d42 0x9744a084bd14fe 0x61c1d488cf056a))))) (q (q (q (q (w 0x2384014808f01ae 0xfb2047c001034e 0xc3c15285b50266 0x2674320801e823f) (w 0x62c57f401f861e 0x62e0798a450d86 0xe3c14284e11689 0xbe117802e8437)) (q (w 0x2032117ca2d1049 0x13fc4a8880b0372 0x35c0c3800109ea 0xdca12ac02901b6) (w 0x31b440b82b50716 0x35c047800112a2 0xa212ac2550052 0x23ca151c255005e))) (q (q (w 0x202a1a9c015145a 0x20340ba84dd070e 0x13d427f82750a3a 0x129c20a43878946) (w 0x109c0ff82010606 0xd625188fd006a 0xad41c5838706e5 0x8bc4128951102e)) (q (w 0x23c12a80290002 0x1a840fb830283ff 0x12cc03b8761118e 0x20dc26e87f7069e) (w 0x9d40dc851d02ee 0x128c1d1885109ea 0x1624261862d0c0e 0x14410085f880ef)))) (q (q (q (w 0x25bc25a8407085e 0x105c03b84b90eca 0x130c3168607006a 0x233409385890946) (w 0xed203bc26f06a6 0xa40ff8077005e 0x61c047835304aa 0x2544636881683ef)) (q (w 0x806137808e83ff 0x86a117c41b127d 0x2eb45248a451266 0x59c1a78683044a) (w 0x59c11780b50437 0x214426181b9106e 0x13ec27b8201002a 0x9541d1868309ea))) (q (q (w 0x61c014800103fe 0x2cb205ac1f7011e 0x12f40988a0f0fc6 0x5407682558d06) (w 0x7fc2df80b50402 0x7dc04780290002 0xbb400a82a2816b 0xa415a8373016a)) (q (w 0x84205ac0b50716 0x25bc3c3805f0c6e 0x1394275813e80bf 0x9bc0c188d281db) (w 0x7de05a808f0307 0x7fe4a8858d0c59 0x23c000882b0c2e 0x130c0dc4201816a)))))) (q (q (q (q (q (w 0xee442483b509ea 0x12fa108cc7110c6 0x12d42598c1f048a 0x1c5438c896f141e) (w 0x185c581837f0d3e 0xed41dc84f50422 0xbb400a820101ae 0x61c01480b503ee)) (q (w 0xc0c44240b5811e 0x94c1f74187831a 0x25dc4a8895483ef 0xfba100c61d03ba) (w 0x1a8459540fb81f6 0x12f426e876d0caa 0x832122c0d714fe 0x103449c8937023a))) (q (q (w 0x5e407d83f4823b 0x1c24204811c81f7 0xad406b89351876 0x5645f1411d89ee) (w 0x13ac2728a45165e 0xb14079426f89ba 0x148432a8159068a 0x13d427f885304de)) (q (w 0x130c3168605048a 0x804151c0d70b1a 0x49c18d83131182 0xb444d842c58052) (w 0x19dc1bf826b0d3e 0x185c12284f50ce6 0x230416288e50c82 0x49c18d831310e6)))) (q (q (q (w 0x806014820101ae 0xb6438489d90bb5 0xb1615a819d05aa 0x3fa0e0c19b0381) (w 0xb540f685db1712 0x71c15a819d055e 0x12d4001832c855f 0x13dc4b7835d0966)) (q (w 0x290c05387150832 0x206c16281cd05e6 0x25c2001c1c7056a 0x37406781cd055e) (w 0x254431a88130006 0xe15a82010c3a 0x1d7c25e8ae30965 0xb46384870f126e))) (q (q (w 0x12ca16ac371042d 0x25444f4432d9376 0x10c4157837112e2 0xb3430e80dd019e) (w 0x9a157c2b5039a 0x7b438780ff0ebe 0xe540e082d903d6 0xd7438a86ed140e)) (q (w 0xb140e382b51036 0x25440248262804f 0x1c5427a84ff12de 0xabc0138acf014e) (w 0x71c15a81cd0c3a 0x206430e800312ee 0xae416784408007 0x254431840278bfe))))) (q (q (q (q (w 0x205c30c83110093 0x210410b40ff8c3a 0x7063028619106e 0x3fa0e6c581118d) (w 0x10c2001c8190006 0x3fe32082cd05aa 0x14552824d0839 0x65c0cd83450906)) (q (w 0x19d45818327103e 0x2b3c33882d905ae 0x1c6c35083e9140e 0x71c15a86411036) (w 0x160452b84aa83db 0xf7c1b783e7006e 0x25444a9865117aa 0x7b43b084b309ba))) (q (q (w 0x204430e8311102e 0x277201bc6170c82 0x3fc30e803712a2 0xc10088131056) (w 0xde2d187ce8007 0x2c0a005c9390015 0x3fe32086750906 0x122001c0031031)) (q (w 0x1502024c3170c3a 0xdac0248b8b12a2 0x80430e8815062e 0x146c58240038006) (w 0x2062024c36b0f3a 0x7e432a40038006 0x29fc50784dd0fc6 0x14cc44e41ed897a)))) (q (q (q (w 0x3d451484b503c2 0x180c36586a112de 0x18dc3b68765141e 0xad412284bd014e) (w 0x1543b441e181ae 0x71c05384bd0c02 0x270202ac8ab134e 0x67451441f98c02)) (q (w 0x98e38a82fd136a 0x12f2157c0d70d3e 0xbf44be426d84da 0xd4e06b82b5064f) (w 0x105c21484a50fed 0x9b425d805900c6 0x14ac2df89c1080e 0x7840e688cd033a))) (q (q (w 0x16042c384c301ae 0xe4e06b82c4871f 0x14945f184e502dd 0x11144288a570a42) (w 0x5bc162835282df 0x18b41c784f509fe 0xb1600a80d70986 0x14841c7c4e50845)) (q (w 0xd140bc8be30182 0x13fc295811d109a 0x16040f0889d09ea 0xb1444a84c30c5a) (w 0xc4465042c5802a 0xea627f826c8733 0xb3a162c3990589 0x1e1c19f8acf033e)))))))) (q (q (q (q (w 0x14ac3cc87910e36 0x71c4438a8309ee 0x22ac4d380551166 0x18b418b85870b02) (w 0x5416284c30c62 0xf0e024863080ab 0xf1e18b836b178a 0x224c1e5c3171941)) (q (w 0x8041cc82c500aa 0xdbc61c40558006 0xb1655285450a8e 0xe4c1a943cf8b5a) (w 0xb6c4d084b28727 0x1e343c586a10ebe 0x14ac4c985a30a76 0x541c988c7033a))) (q (q (w 0x2f8c428439381ae 0x141409f43d9888a 0x21441ec816f07d3 0xf660ad894082df) (w 0x295c0b743eb89fe 0x7041f584450986 0x18141c9852f06a6 0x35c02a8619002a)) (q (w 0xe3c32a416f8006 0xd142618a5717c6 0x13fc426852b023a 0x2f8c211411d848a) (w 0x76c27584e50c56 0x227411483450caa 0x13fc4268179023a 0x5bc4338895048a)))) (w 0x5430280030402 0x8ec0550c32 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,9335173955885344489496),(2,3456759802112509794809503356645026060241616900),(3,17614319630945720442027993338986151940),(4,9150409306713055330424),(5,1860040526133649446),(7,544759510679549850211432243333),(8,1139532764468715668),(9,119860593524869),(10,1491011),(11,1004415980292792344),(12,119860593524871),(13,626470506108633883748926300316),(14,119860593524883),(15,77078355922232001378459810),(16,1139511872942481556),(18,144296340750005512017718288302373307883526),(19,174245675650128335746774922653377730338820),(20,92915846938676),(21,1004414879170551860),(22,136349911810069),(23,314468810017885024815547850772),(24,76473708761146284838199416),(25,8560118009301034123397),(26,626470506219341382984295456937),(27,881506404003526203003097128980),(28,5172611203132615799008517957165218),(29,42041865971310918216465788714629914645),(30,60480119160839),(31,626472621728674089763926777976),(33,228700096462855),(34,103670111970456603439382566),(35,69825968332862),(36,626466576656876676847160852642),(37,1182076985052460146644110478807338954067869721),(39,33249297417062336535273510),(40,1076487868787589316),(41,3300664114626700120080608254662740416550551556),(42,626472924587340778584366972992),(43,631425893485965129097560735903),(45,2576128479576001395408981136146449),(47,126039851215756281657196597),(50,76169447903185737951477790),(51,2090514005761955791851848693334339216977728979890897887252),(53,1148550411499987113),(54,74960190042184382900273252),(57,16711614569),(59,344407130973400224172423973669519967330324),(60,41209232222368211373069389882500489241),(63,3407942),(64,102762605782353958121209876),(65,5131917626676062516850938336239766),(66,122060555944081),(67,1085495068914720932),(68,631424986976153428354602909855),(69,77078356079876682517512373),(71,136350784110696),(72,139652608172158),(73,140204712583327),(74,810717205783543838),(75,76471679362600695279927455),(77,9408956492908697215096),(78,1416241616613638639291857615960713266792112134),(79,9335052406529261248533),(80,11363433064927097757716),(81,9335128965523971645602),(83,51680737902630),(85,77077913191360984840945823),(86,16711590057),(87,36890296020417848186133457440714326151),(89,57181181886502),(90,92915846938689),(91,5030485767081711283510661985345591),(93,16712007864),(94,76473782548157217379885218),(95,1085488470972170385),(96,1139529466739392672),(97,1085469776657326242),(101,1860015785242763283),(102,337600154650453817927606404201132205727784),(108,77078356138414129206861986),(111,869295344739172509),(117,68915560944111235617292316),(118,1139532215585521718),(120,77078356138427323346395298),(125,7121289990348245057695),(126,1427420576421232839020121612441315472484499462),(127,1148557009710866622),(128,911162558709727164256689332265),(129,37387757658137),(133,1148536666195222673),(134,140204444623064),(135,9335097462319832539309),(136,4501446939737518915604),(137,170428463505449),(138,38690312209625145355517990),(141,792320313167227023218662678549),(142,626472922631688657650741411893),(143,626470506403660189539518193826),(144,1148524020670759074),(146,76471679385119243172593823),(147,16711614633),(148,100066027552789),(149,2765508850125681067376364745072922060937961492),(150,8449455562006669271173),(152,174245675650128337560311289078306757320729),(153,869299743725289634),(155,1139532215585505332),(159,981897982156128310),(160,171519927247791361364771220970656078397444),(161,17114800360),(162,98966649946133),(163,115457138711703636341669943),(165,9335178532610280775842),(166,9150670527587278889080),(167,14905446628856040955950),(182,7010591510957722427527),(193,136900540088374),(194,626470203840285489743847989396),(195,9335083949867857633392),(196,120960776265888),(197,262470492037431278103207026708),(204,138553096519884),(207,13134550210374361489413),(208,11363649248705133256724),(210,77078356138432821441503394),(211,1116985623434821697),(212,102266259734690),(214,1085493417432424617),(215,189339731922356185161605353661539028857801309241417748),(217,129757741392005),(220,1139532766012235933),(221,1026915284316102788),(222,574473093789347045242760929446),(229,13208377720715113586735),(230,1121524412534521910),(231,139648446742549),(233,626470505813427430125217325218),(234,51510140682738183651674896389533638686),(235,10330361346455935025169),(236,1031427681043259561),(240,76472970562579324991873049),(242,122060287508625),(244,77078245489468283177132086),(246,76471494642927588766105620),(250,9150589483137300160632),(251,58337607600934472780087455),(252,3837377668280769347604),(254,10330307299411780313096),(255,1121531558487851032),(256,9335173990520095309888),(257,9335119980315284979874),(260,626472620252903007879821197367),(262,846789374177087981886057365508),(264,628950013702109842942279983129),(265,846853755896521469328711950356),(266,11693429340264335627368301347037987105325506002950),(267,139104999669917),(268,86871887822869),(269,172882219891460236085456686671740516114452),(271,1148550411701575856),(272,4503148070659668846165739286274198),(273,864795044384989340),(274,11400565274093014949908),(275,77078355922229802220986516),(276,32040223865872979486744601),(277,972891882077593760),(279,17593863929863),(280,5132063705111781440547643267203104),(282,9335137994714465509540),(283,60487095108637490171915278097915912212),(284,1112516666678870180),(285,5132063716899214248877074169438356),(288,10773348932546904498180),(289,9408979020804116955332),(290,9335178452884613668889),(293,76472675527313073047412898),(295,3300654586387247149148136466597773983977881604),(296,169876694179860),(297,869299742987010207),(298,21103786617749600987881480667412209689),(299,72844643581776435227148424),(300,2213847999418753818644),(301,72846562344937562890936489),(302,42041865882175606802579552874665517081),(303,414361405844873241),(305,770030743404944263509360975892),(306,9076653871010986516646),(307,22655316102367145262814750778183532246702565302292),(308,61147084234341886817455780249299451932),(310,51678724390920),(311,626464460999794345747310387220),(313,911162559226249511320072618031),(314,136905372713120),(315,9335079391288017469470),(316,1139538264443289805),(320,1085473625216458909),(321,1148510267580416030),(327,76472675527315821558046882),(328,1261043631872221204),(332,11806776430441095626784),(333,1116978477548666945),(335,9150454357554480742416),(336,1085473625552068770),(337,5132066181898111649627009293131801),(341,132507124498601),(342,14905541226988472623148),(343,32038969469258819814367257),(344,6247244621162532862840330308976646),(351,81919790546969),(354,42041906565857311517420139490540159144),(357,4496556052),(359,32039854976033549621280772),(360,169889043316756),(361,1148557008100139191),(362,139104999710877),(369,1148538865755349149),(371,38688024583647283156033556),(375,1117014214092718145),(379,1396183508611162150),(380,16712007863),(381,75564874335441879613825181),(382,11474352250387853156372),(384,57178765844487),(385,9335137994716478775460),(386,316951037953331118674845065266),(399,583981373029937081151360724052727445004308),(403,262473513909208927207690543124),(404,1139514621251829917),(405,851279847053607069),(406,414360306131959828),(407,139104060186781),(408,124833028433066740884684855),(409,999920077515251869),(413,140204712624221),(414,69827109068831),(415,229255154540621),(416,120411020066971),(421,860288145685758111),(422,1148557004878659741),(426,9408965514404019036317),(427,1044936280432255139),(428,3837377684776262672404),(430,1032472218344706450994281725958),(432,631425893043112647148128452768),(435,9335137994716076122276),(436,76473708761152881907966072),(438,1148555360443285663),(441,51681207705650),(446,20737392660),(449,9408839369072419717160),(451,41377109964348470467934346392511905812),(454,9334921796641772290205),(459,626472617706914521096401625113),(460,136905708019895),(463,86441664509200697687007261),(464,17614197995915266153719024705901805612),(465,571992888884535316),(466,32040039520034380870574108),(467,72844901921771755551326367),(468,571974196784168968),(472,8194885799887723269925692030418976),(474,423374102792151065),(475,1148522920622260386),(476,292764215905853465),(479,1139531666702213277),(480,131953475846165),(481,5132066198220787227528755439534242),(483,76473745677184868269072552),(485,136905708019893),(487,5132068672589856259876285580738728),(488,1130533264413204676),(492,423355409349419028),(496,71335183677961894102401192),(498,32039965719552235623956508),(500,8228175710560099491894),(501,571974197052645396),(505,77078355922229801415622816),(510,22952001615),(512,13826056326),(513,14631461010),(514,124804368744580),(522,125358017388676),(526,131957436039342),(529,981897982156013608),(536,12080873493),(542,15053020595190753755202),(548,125356405981205),(555,34896808371493531416476747373600770535860763410436),(561,37887460549781589250162963966414004372),(562,1139543212245516464),(568,262463237560108839246212947972),(600,186930197921812),(608,1139543212245295261),(612,1085495066834272392),(614,113945169505690240801775636),(617,1878068121399910453),(619,1387141674270367764),(620,846777897162530837),(648,9408965514404019552462),(662,1868003),(667,2341883671098708059431216075860283890906135945803072585732),(668,487335859064366767922375226486319650750468),(671,27716837426),(672,76473745600617077198487733),(688,16912908309),(689,1062977070777794597),(720,5172640919437026175437630963179668),(724,7121289990349184565407),(725,32946918338680239438708780),(740,69272722440216),(744,1139543212447015088),(745,139654084812974),(747,139654017433774),(749,886454532365473789395949920292),(754,67963069564372893894241612690201296902),(759,207261633257479),(787,1842160268512215044),(816,596745436395566761936331997343),(828,140203706269886),(840,74355948497810652570960040),(841,13208440776057900425257),(842,1823994134176776196),(846,576530577600528439),(847,170428463505461),(848,3547445),(849,2793769),(854,1148557007965921461),(855,7121271971551890391199),(856,77078356138407532338520233),(857,3481873),(859,1878028534149185555),(860,1932071729677631507),(861,1751958533056086060),(863,76471679362599595768299680),(868,3514649),(869,3547417),(874,3547423),(878,1026920778719633462),(879,1139516821281816738),(880,1139514621721690274),(881,1603340847951945764),(887,15532901661179784798246),(888,3481897),(890,3547433),(894,14499618272979467206722),(895,1819512527466643500),(898,14942340130748496445506),(899,229256362475570),(901,2531609),(905,31433842382079912250122248),(909,3547447),(912,626473526762809314453939830934),(913,4645149699708662868695064706801812),(922,3547457),(928,237502699683890),(929,1139514621720789020),(930,14610298737421724516418),(940,316946806270231605804997672980),(943,3514709),(945,2924887),(949,468412848314703910),(951,12618906069084391374855),(953,58337681387915715420618897),(959,1026940575633997924),(963,3416421),(964,3481957),(967,1085492862978392118),(969,3449191),(970,3481959),(973,11363649242107861958661),(975,170428463505427),(978,138548264091780),(979,1143994578694602878),(983,58337607600940520094040209),(984,3481969),(985,1080983771162443888),(987,227057339220018),(990,810728206269186100),(991,77078355922229802355146912),(994,3969686470582679748221268326546125840978395172),(995,120960775880799),(999,881506399244266231986032812052),(1001,2398324456702026702877),(1002,1135012667871715449),(1003,1139531664621289496),(1004,51177427936563469212387987540404125700),(1005,2596462902913799258717260348112944),(1006,51177427936563469212387987541813526534),(1016,1117012568181407864),(1023,9408978988365301334044),(1031,15053034108739421585474),(1038,1396151622304153631),(1041,11363487112520941248532),(1047,1612358493171130438),(1056,9334903781686459678748),(1066,15975456864322929950752),(1069,9408979019151762096192),(1076,140204712763580),(1078,626455997559776813569933549713),(1089,9335043396581027332258),(1091,1612349146516611113),(1095,9334921796642577686697),(1101,901327947130241644524191711273),(1104,1044943978355630216),(1112,9335178533160573698252),(1115,8855252377839759532060),(1121,140204712624285),(1122,981897982156251301),(1125,8855018186257331568670),(1142,128453091209504457738747952),(1144,10921089541962830520358),(1148,1116972980930379896),(1154,881518488354874911593370779676),(1160,1139536064882180124),(1162,76473782548131927001776290),(1164,631425893781140035533712720034),(1173,1080963974248079414),(1175,107901352276055761768742960),(1178,1387141674270367769),(1179,3383639),(1180,3383607),(1183,38485054660628),(1184,51679194193940),(1186,3383679),(1189,1067452075250319412),(1190,138549270151198),(1192,14563606552),(1193,140204712886460),(1195,8117540284314816872607),(1196,1116981226327506974),(1197,22884892742),(1198,11400664334043095466032),(1200,51681744683028),(1205,136904768413865),(1207,3416405),(1208,128101158518808),(1211,833231906056503320),(1212,140204713017532),(1214,170427993702441),(1215,316951037510537185169835950112),(1217,16712081592),(1219,869296994543542434),(1220,8892199941622327484576),(1223,132506051117216),(1224,1139543212245614780),(1225,9335178530949804883988),(1228,1107989974287311011),(1229,102762384313306793491087364),(1230,76471679362600695279927456),(1234,4722911448664683872276),(1235,1080962875139153972),(1236,100067638165525),(1237,1396151622304178207),(1239,1139548159443640477),(1240,9335178522162974015650),(1242,3416373),(1244,1139532214645030940),(1246,306273915075067924),(1248,3837377684774584614932),(1250,7010591510958125162646),(1252,139102986403949),(1253,4722911454162711871520),(1257,1144052852475240513),(1258,70376864907284),(1259,1148557009711145167),(1260,3383655),(1261,9150665995397530320961),(1262,140204444418232),(1263,118761215754333),(1264,139104999612573),(1265,9408979019151762096290),(1267,9335137996364538290345),(1269,3383390),(1270,279253417023799316),(1272,1121498015665127448),(1273,11437553318590417354790),(1275,999920077515530397),(1276,846777897163571333),(1278,1148557009711120606),(1279,139102919237789),(1282,1031424932129874068),(1283,1396149973036736553),(1285,9335174030108285902912),(1286,12544848947193273139292),(1287,3514711),(1288,2547782),(1290,89464680070542517336350758),(1293,316932297389292598356305248276),(1294,136903694672053),(1295,120960775880849),(1298,98966515687445),(1300,1387138925356941337),(1301,108210298332288148834803750),(1305,1387137825643986969),(1306,846776246755033139),(1307,2941249),(1310,22818627604),(1312,37385543032852),(1313,38486598369318),(1314,50579682566164),(1316,38688024574640083901292564),(1317,1396151622304055327),(1318,1148557009711120574),(1320,1396185707835744309),(1321,70377267453983),(1323,139102718107808),(1324,89464347812967061796225029),(1325,2398346975800010727444),(1326,16712122600),(1327,846777347407683732),(1328,267426484283635801780595769380),(1329,76471679362599595298521236),(1330,8191196642473344655502),(1336,1139543211641315501),(1339,9408979023553701380196),(1340,77078356084380282144030774),(1341,572024230268092478),(1343,6308986900),(1345,60480119423014),(1346,614075085788296581294037450872),(1347,316946806270231605805400326182),(1354,8590925918),(1358,70124745022643199228035236),(1360,9408708773487305965734),(1361,423374101181308948),(1362,1139548160853319868),(1366,132507124932784),(1367,311992929939422357805041467422),(1368,8892199939423304261792),(1370,67102393539577835217404049),(1371,614081130122138649675026276472),(1373,9408978989464948195503),(1381,576530579479601183),(1383,170427993604115),(1384,8781650092015765151889),(1386,1135039057156775977),(1392,1080969466973855761),(1395,1540349833776758920),(1396,77078097884006443725979810),(1397,1144046255405473857),(1401,1139548160517439645),(1405,1148555360443310239),(1408,262463237744544753136515039236),(1409,1148557009710989502),(1410,76472970796818191319736488),(1412,1032535084037082625523725967380),(1416,1396185707164516383),(1418,238046415101960),(1420,139100838273117),(1428,139102986404027),(1430,1720445434923434075),(1431,981897982156210240),(1435,22818824212),(1436,1148524020469465247),(1438,22951976991),(1440,609124837009795012066576548008),(1441,14647975838707683164185),(1442,314468810017930061361778638892),(1444,8892393620597372231855),(1445,869298093987987519),(1449,9335178533160036696237),(1457,1603340298196131876),(1458,1139542110049312935),(1459,14905446628855839596585),(1463,1139516820879220884),(1466,1139516820879220900),(1467,13134550210374026240036),(1469,9335043396581295685780),(1477,76473671809121789301661864),(1479,89464348029139843910148101),(1480,11437229051169969840137),(1481,15680200863405396246536),(1482,257506036793989633953746812936),(1486,316932297389292598356305248281),(1488,1148557009375109293),(1493,1148557009912447198),(1497,13245230645675735433224),(1499,1117025213370474616),(1501,1139543212245352635),(1505,2801671),(1506,103366442524835),(1511,8560316189677488537798),(1512,227053312335910),(1514,140204444549336),(1515,1396151622304153647),(1517,51679194226713),(1521,118761148645535),(1525,1139548160853319900),(1529,8892375604549595537584),(1537,8892375604550803300525),(1540,9335137996365948010660),(1541,1148557009912316094),(1542,3383366),(1545,132506990739632),(1547,13245338775502938030142),(1549,1603343596999450660),(1551,186923352809492),(1552,8590925894),(1553,8590925891),(1555,70376864899125),(1556,1148557009375502556),(1557,1261037034802487321),(1559,38485054693401),(1562,153935990202393),(1567,3088454),(1569,71335183677961894706487477),(1571,15976740414958695014438),(1572,76473745654669071571681461),(1573,9335178523264364986522),(1574,96718751587136349269319728),(1575,71335183677961894706446504),(1578,120960776274015),(1579,1148557008569901229),(1580,139102718107681),(1589,140204712566941),(1592,292764215905869849),(1594,13134550210372281212969),(1596,229265019519026),(1597,1148557009911931039),(1598,119860593524760),(1605,2547806),(1606,51681207705653),(1607,1261024939771830280),(1608,16711983288),(1610,14831829012),(1611,14832279646),(1612,5679671446245890035720299403747348),(1616,16712122552),(1618,16711606453),(1619,14966030356),(1620,38387121262791736162459665),(1621,2801887),(1630,1112492474403037348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5be18b836b1715 0x124427a81590a49 0x4dc5128a7f148a 0x130c32a821709ba) (w 0x2f8c09b85208383 0x130c0edca570056 0x20d41f5884f02f2 0x7060e08371144a)) (q (w 0xdca1a9c60502de 0x7021c7c4ff073a 0x18141a98c91062e 0x47402a80030402) (w 0x1a843c487ce80ab 0x1f7208ec7610eba 0x24e44be40a18142 0x24340ce8a290e12))) (q (q (w 0xad40f084f51606 0x70429783268383 0xad400a82af06fe 0xc06b805505da) (w 0xe6446941c18402 0x9dc615891083c3 0x12cc3b0811d0d96 0x25e44a985a309ba)) (q (w 0x130c168432781ae 0xf9c463819d05b6 0xb461a280d70622 0xeb44cc85170f7d) (w 0xb44650435385a6 0x32420f0c1e1064e 0x4fa168c8d30622 0x21bc09084e501fe)))) (q (q (q (w 0xb4c2898630864f 0x21a44a983270622 0x13d41ec8850864f 0xf7c4208b0315f6) (w 0x7321c9c6410622 0xe4c318862f06a6 0x14bc1688c57064e 0xc06b81c103c2)) (q (w 0xc5c1e141c180aa 0x14e20e6c891117e 0x103449c89d90836 0x1b0423984f90812) (w 0x3cc49f89411482 0xb5441a8a2502b6 0x544598afb109e 0x7341e3864105da))) (q (q (w 0x22fc18b8c90839b 0x56c27a8bda83c3 0x48442788351606 0x19044358afb05aa) (w 0x150428d83608243 0xc5c1b58bc50d5a 0x7340f08c570242 0x70402a80030402)) (q (w 0xc5c18888aa8243 0x4860e081211942 0x70615a826305e5 0x22fc18b8c9102dd) (w 0xb5442480d30382 0x186447f88d3038e 0x80409086050c2e 0x2aea090c0550006))))) (q (q (q (q (w 0xb5c44a83930566 0x254c1a286df126a 0x26d443384b309ba 0x56c07986c312de) (w 0x213416a883301a6 0x5be320861715f6 0x18c428d83610091 0x5bc44983170d5a)) (q (w 0x48445488670c2e 0x126001820100aa 0x19643508787006d 0x12f426e876d0eca) (w 0x174158403794fe 0x15606b826d044a 0x1f8c25a85370f9d 0x174350896f0f0e))) (q (q (w 0x1db43b28a0f00c2 0x48606b84bd04da 0x1db40b7c6a105b5 0x67401b84bd068a) (w 0x22c43218b2e839b 0x9bc28e84910936 0x73427a84ff10a6 0x18b42c380d70a5e)) (q (w 0x80400188970986 0x130c29341e18092 0x18c0ac87f9094a 0x29fc136894109ba) (w 0x1264261852484c7 0x2cbc0ac81650ff2 0x13ac4dc84e5148a 0x160452e426f89ba)))) (q (q (q (w 0x784168c8d90563 0x1d8c29d41e18092 0x264c2d1852b097a 0xc06b8897033a) (w 0x78447286410402 0xb4602482d10092 0x2c0c4fe826f0295 0x35c43982d109ea)) (q (w 0x78447286410006 0x5d4007414b8092 0x196412381850376 0x27845bd86450562) (w 0x31450582011372 0x34c41c89ff0e86 0x1240a588ad0006 0x1fe45708ca8801f))) (q (q (w 0x148418681771182 0xac446c84c30c62 0x13d427f826f10a6 0xc0078a0b04c6) (w 0x52c4568201112e 0x329c137400f8092 0x5644a0418589ba 0x295c0f0c4f50377)) (q (w 0x130c0c288b10116 0x278441c80d31416 0x22b400182b10c82 0x12400788e50296) (w 0x52e06b81c0801f 0x1b1c0318ae11725 0x5640bb80f30ff2 0x14141a08c4a830b)))))) (q (q (q (q (q (w 0x6145f18a57165e 0x34c1f588530986 0x22b450589e11072 0x239446081c70296) (w 0x181430486170c32 0x12444b88d5001e 0x28a2001c2010006 0x1c2438a80f51722)) (q (w 0xad429f87070d82 0xc6c188889f1192 0x3e06b85970b32 0xf2c45a88211942) (w 0x12f2024c00311b6 0x5e429041858eca 0x12cc42c84dd0986 0x6143ab84f509fe))) (q (q (w 0xad426980db0a7e 0x7da0c2c5970b32 0xe7453d41c182f2 0x91c0e0885909fe) (w 0xc5c1b58cbd0ca6 0xb5441f8185116a 0x185c30c891b1192 0x165446d80490c0a)) (q (w 0xe001887f0b32 0x25bc51485350969 0x12f43b687650d42 0x159452e404981ae) (w 0x28a20e0c003030b 0x35c0a5822503c6 0x25444bb863483c7 0xc2b2861d0ad6)))) (q (q (q (w 0x15bc1e7882483ef 0xc5c18d8977103e 0x181c30285650c3a 0x8044a886348403) (w 0xc2b2861d03ee 0x5e442641f78382 0x12427a84ff04ea 0x22a444a88931146)) (q (w 0x186430b83170636 0x15942b585670176 0x2ee0fb81c10006 0x181446383cf1199) (w 0xc6c18b86190c0e 0x22e44a582c48403 0x15bc10081e31166 0x5430386050aca))) (q (q (w 0x78e18d83170c32 0x154c2a784d300fd 0xbf434f82f30cc6 0x224c06b82b5048a) (w 0xc6c0f188a9112a 0x5430b8605062e 0x24fa03fc0730c32 0xdfc2a983ef02b2)) (q (w 0xb5c34f82f3068a 0x35c15a82fd044a 0x7dc05d807e83c7 0xa03fc0030382) (w 0x313c552407380e6 0x7de03f88188177 0x237a100c2a31159 0x7742b7831d1416))))) (q (q (q (q (w 0x225c18c820084c7 0x185c472800304c6 0x186403f88c103ee 0x282c45642018382) (w 0x15bc0e388df0296 0x1fc46080150006 0xe0fb81c10c32 0xc44b8201024d)) (q (w 0x3c45a400380fe 0x236c4108073062e 0xdf43cd40038006 0x13443f8400f81ba) (w 0x1fe15a838e80e7 0x37420681f9001d 0x94c2da8c12801f 0x124c2fd41c190ae))) (q (q (w 0x190c1508411118a 0x21ea0fbc5470a8a 0x64c43385771812 0x7da100c565031a) (w 0x16b45528bbb0c1a 0xb5c08c86b883ef 0xad406d84b306ba 0x1e542ed411992de)) (q (w 0xad40ce87170de2 0x9be15a82f304c7 0x15ac48f81f71211 0xa8e2b288890ade) (w 0x207a162c003104d 0xb46408882503ee 0x219c45181f71139 0xc360fb885685ab)))) (q (q (q (w 0x15a4000856505a1 0xb4616280010ada 0x209440f89870ba1 0x42b288111026) (w 0xd062e8889c864f 0x15c4168835f064d 0xb1400085690ada 0x13743068a0c858b)) (q (w 0xb462d68991154a 0x41c36481fd1089 0xea40f8885f0de6 0xb1c402834300c6) (w 0xf8c15082a90c8a 0x2562083c88904e2 0x7f60be884507d6 0x1e1c2598b190f9d))) (q (q (w 0x7f2163c9b512de 0x18c1d441fd81ae 0x1ebc1d5880510be 0xfbc1bf82af119e) (w 0x222447b891303fa 0x244c12e42af81ae 0x250427f8958864f 0x12443f8435382b2)) (q (w 0x217a1b0c64306bb 0x233c0b982b3071e 0xb45b78a6305ca 0x2c120b9c889018a) (w 0x31ac016437d992a 0xc9c02482288727 0x23c47b830f119e 0x125455b43999226))))))) (q (q (q (q (q (q (w 0x424082807d0fe2 0x2422082c1350272 0xa840838bbb033a 0xc8445d80d71112) (w 0xa7c1f8410783ba 0x19542dc86450266 0x242403184dd0cb2 0x222401b826d14fe)) (q (w 0xc840fe88bb01ae 0xb140ee88bb055e 0x228440240378006 0x12fc02c8063082e) (w 0x1b0c3b2840701ea 0x14ac0ce82c71382 0x35c0ee858f1212 0x16dc1ae40f59176))) (q (q (w 0x13bc19783bf0a46 0xa542e98ad0826b 0x5946068805082e 0x12cc52287f10eae) (w 0x4e626e84e509d6 0x195429185b706c1 0x4d442281390cb2 0x22ec06b82a301ea)) (q (w 0x217c1d583f1020e 0xc8401b84f509fe 0x77432d81fd055e 0xb1400188bb0546) (w 0x13d419d8a7e806f 0x52a07ac0d705a6 0x3d44678107838e 0xb1445d8037124e)))) (q (q (q (w 0xde00188f71226 0x1bfc402827f03d5 0xba434a886d032a 0x244c06280d5005a) (w 0x220a07ac88911ee 0x29fc1f884dd052e 0x16fc48f80f506a6 0x106c42f837f0736)) (q (w 0x157c58882f50aba 0xaec15e871b0f2a 0x1da437582b30c02 0x12f44f580a70eda) (w 0x71c16280031112 0x314008802c81eb 0xbd4332855c8023 0x1d843ab871b13b2))) (q (q (w 0x247c1458ca88297 0x1374042898f100a 0x71c295814b0966 0x15f40fb408589ea) (w 0x4e44e48a868297 0x197c30083f104e2 0xbf417a82f306fe 0x21140a5891f0b7e)) (q (w 0x440428909026a 0x13d427f895910be 0x244c16281c701ea 0xc151888911ee) (w 0xfba042c65b006e 0xdf40da81330376 0x5cc5ba81dd1112 0x3d61848003058a))))) (q (q (q (q (w 0x13fc42f89590b51 0x214467830901ea 0x2d02042c0370006 0xb0430d83ad1576) (w 0xe4c53f40f58612 0x4209ac6ad09ba 0x311c3ab401189ea 0x3ca09cc4b30ec2)) (q (w 0x217c38c815b0d92 0x19e41bf83b305ea 0x31ac42281390b7a 0xa8c09a84f50022) (w 0x233c0e386ad09ba 0x21449381dd01ea 0x461628003006e 0x1d942a78c790ca9))) (q (q (w 0x29fc25e80a709ba 0x267201bc0d7056a 0x233c042c30f0376 0x23c4448037014f) (w 0xb1406b80031226 0x25e1878096806f 0x13fc193885f119e 0xc44482c5006e)) (q (w 0x3d64478132806f 0x26241a9814d0059 0xfc4848567123e 0xb1401b88bb062a) (w 0x244c00888a5011e 0x97412240378006 0x159c48f41359226 0xc5401f86b11212)))) (q (q (q (w 0x7c46781351176 0x23c01b89270c82 0x244c1628011114a 0x152008c0031112) (w 0x128c2324037839a 0x1b7c1268036807f 0x23dc1a288bb1112 0xdac1b88a251226)) (q (w 0x2424150803e806f 0x22242b7856b123e 0x193c0ce899280ab 0xfc4c789090c9a) (w 0x22ec1af88890542 0x18ec088414d86d6 0x1e2410687c50572 0x1024384870d126e))) (q (q (w 0x6744e082db081a 0x72401e415b8a56 0x16fc0ad82250142 0x13ec27b814d123e) (w 0x1540fe803709ea 0x22ec44486df049a 0xdac1b88a25108a 0xb1448988f7068a)) (q (w 0xde001801106be 0x24c27a83d910bd 0x233c01b892705a6 0x289447b8913020e) (w 0x22ec1b88845058a 0xde001801106d6 0xfac1cc812510bd 0x21141628a25068a)))))) (q (q (q (q (q (w 0x22241b588bb06e2 0x914053403d8006 0x4d40f440559112 0xf4493864100aa) (w 0x22ec1628371144a 0xdc452800306d6 0x231a008c0030022 0xde43788cd0296)) (q (w 0xf61fd83f912c1 0x15e40ee82011109 0x2862b8800080ab 0x29e2b2856905a9) (w 0xfc2083c0a10002 0x1fc4a081c102b2 0x52c609811f006e 0xa9406b80010aca))) (q (q (w 0x47e00081070ad2 0x25c42183eb10b9 0xa3c1f84125871a 0xdcc0ac84dd06fe) (w 0x233415a894114fe 0x35c08f88a3024a 0x15a4459411f8142 0x47c45c814b024b)) (q (w 0x9ac155411f8002 0xb940d582c30352 0xa941f680c505d6 0x26240ac8941062a) (w 0x2332083c11f020e 0x29fc02d84dd0496 0x2174401884301a6 0x3ec0bf817d02b2)))) (q (q (q (w 0x243c45183150d7e 0x16e050811f020e 0x16443580d704d9 0xa941ab8207062a) (w 0x6340c78867110a 0x284000856500b6 0x202dc0010ada 0x52c48641078ad2)) (q (w 0xdcc0ac8b4a823f 0x22cc22482b51282 0x190400f8aa5006e 0x4d61528107023e) (w 0x234c4a084d906e5 0xfb40ac837f01ea 0x4d418a89890d62 0x12443d40f5854a))) (q (q (w 0xc3c552886b10de 0x22441ab8641062a 0x159405382a501ea 0x325c11340498002) (w 0x91445c83150d5a 0x248c320801f119a 0x12602488a3110a 0x29e51482411269)) (q (w 0x402d856d0091 0x14c438340498142 0x197434f89ed0e2a 0x275202dc2b50cbe) (w 0x402d89a50a6a 0x125c2eb85f280b7 0x94c1d789e70b6a 0xc34152817907e2))))) (q (q (q (q (w 0x42b2856905aa 0x12427f865b0142 0x102c36c80a681eb 0x197c1d086bb13aa) (w 0x1a7c119839b072a 0x8a411282fd1452 0xc541e088b900b6 0x217404b80fb119a)) (q (w 0x3d448788a311e6 0x13dc27d84ff0142 0x134c45a405b8092 0x24dc18f85990b2e) (w 0x1f2c38d86cb12de 0x188c3e687c30f82 0x1b2c07940a79846 0x16a07ac6230f9a))) (q (q (w 0x275202dc0010ada 0x15240c384070cfe 0x159404f810710f6 0x64c0c684f50002) (w 0x4d618a8bc481f7 0x28402d886701f6 0xc840f1405b8092 0x224c1c182d30ad2)) (q (w 0x444f88991152 0x16c02484f50142 0x3ee00182c50022 0x29020a5c1070021) (w 0x1bf434f8453027a 0x13f427c825f05fa 0x2a9418689031166 0x1a1c3208b390fce)))) (q (q (q (w 0x15942ec811f054a 0x52c07d805b0002 0x27c05382ed002a 0x44050804909ea) (w 0x75434f413d858a 0x89417e82291452 0x53615a82ed002a 0x5360a6833b04bd)) (q (w 0x15b448789231172 0x13d4000809f027a 0xb14008805b0092 0x47c491409f8296) (w 0x27c2b68037003e 0x4402d80010296 0x53200fc0fb058a 0xb4c06b886f0ad2))) (q (q (w 0x7c43f889110d6 0x16c02484f50002 0xb5200fc2c50022 0x47a01bc5650ada) (w 0x248a024c3150d62 0x56415f409f8ada 0x1ab41f9822709ba 0xdc18a8049013e)) (q (w 0x219a01bc001020e 0x16c00f8037026a 0x7e16280110142 0xde18781d10379) (w 0x228a024c2a10681 0x42b280490ada 0xde01b88c68093 0x8a4459405b807e)))))))) (q (q (q (q (q (q (q (w 0x27e17680151206 0x42b2805b007e 0x22e4487822880b7 0x47e54a80fb8cfe) (w 0x21409ac92b0001 0x3ea01ec03d023e 0x29e17680a7002a 0x96207dc70b05b5)) (q (w 0x26741028159032a 0x159409a830f03a2 0x25c427411f8002 0x13fc053811f1156) (w 0x1244c3805b007a 0xdbc1a286df020e 0xdac1b88a2506be 0x21ec2b68186807b))) (q (q (w 0xf40c98867020e 0xc7a01ec0a10002 0x24dc29f86c90ebe 0x24d4384870f1272) (w 0x1ac45c4049856a 0x12444988bf0ada 0x41768015013e 0xdc451286df020e)) (q (w 0x228a02dc34506d6 0x22542b6885b0b9a 0x246c11240979152 0x13d416982db0596) (w 0xc3c4ce8159010a 0x22fc1648aba810b 0x65402680850f7a 0x81410589c50066)))) (q (q (q (w 0x24ac187813303a2 0x25c4c38037007e 0x159436f810700b6 0xdbc1a280a10002) (w 0xdac1b88a2506be 0xb14008801f007a 0x21bc1878aa0806f 0x2244433886b0092)) (q (w 0xdc0c8818f10ee 0xdc41b58a25007a 0xb14050801f068a 0x15b448340118022) (w 0xbb400a8048803f 0x15b446f403781ae 0x2eec061803e807b 0x21cc46f810711b2))) (q (q (w 0x23840008571112e 0x42b680110006 0x126008800311c2 0x44001810711c1) (w 0x16e0088818809b 0x20e426e81651489 0x1fe4322836517d6 0x21cc01f82a70186)) (q (w 0x16c06b803d0022 0x225c456804d11b2 0xc47080010ae2 0x95a024c0490022) (w 0x17cc2fd8b65083e 0x2a9437083630526 0x6c411a85470c1a 0x23642d68571112e))))) (q (q (q (q (w 0x42b28873009a 0x124001801111c2 0x444708001007a 0xbec0d440038006) (w 0xf1418e89828023 0xf6001858705f2 0x1e2431387a1046d 0x1d843ae82b90d42)) (q (w 0x102420684b3065a 0x35c0ce852b1382 0x17344f140498ad6 0x1b8a026c32906f2) (w 0x168c3c4805b8ad6 0x67416d89930e1a 0x25e2e785f0810b 0xdec08b89050399))) (q (q (w 0x1ddc3d0889b045a 0x1e2415c80490c4e 0xfe42068111126e 0x18dc32287090e1a) (w 0x14ac04282db1382 0xd141e2819d0ad6 0x2c42050c0d70006 0x19da053c4ff1916)) (q (w 0x278c1db85cb00e6 0x25e432a85b50b66 0x1ce30d86411112 0x35c14882c70d85) (w 0x2d9c530411f8006 0xd1c15c86951602 0x1a8416d88231466 0x19642d1805b0f1a)))) (q (q (q (w 0x2704206804909ba 0x6743b2876f0a56 0x15ac00182c70dda 0x244c2ec88270093) (w 0x35c413413391ee 0x263a099c133026b 0x12f407984f502b2 0x1d7c25984dd104e)) (q (w 0x1c2438789370d92 0x4cc1a2819d05b6 0x4d401e88bb1212 0x17ea099c03d1176) (w 0x181c05d413d847a 0xac42bd85ad0c0a 0x52e0b380f28177 0x1205dc0bb0265))) (q (q (w 0x281c5eb8acf0702 0x1d840cb819b0e36 0x71c15a84b3065a 0xf8409e8546800b) (w 0x194c274860d176e 0x4f62be85ad0cb2 0x5361f0823d0a8d 0xdec19a83250d21)) (q (w 0x2fac55284ef047e 0x534303860d0c26 0xfc25185f104c2 0xc1e2857d0b5a) (w 0x1fc20adc1330176 0x13c42748bb7012e 0xca41f0860d17d6 0x22242d6813d06f2)))))) (q (q (q (q (q (w 0xee4413413d8afa 0x56c467813d108a 0x2ec45d81330006 0x4ce30c831c8177) (w 0xf605d803d1149 0x20ac408804d0861 0x2ee30b8a76809b 0x14a09ec8230fb9)) (q (w 0x14e49188ff1236 0x14c4bc85a300b5 0x1bd40ce82db068e 0x1a84411875d0f12) (w 0x3a0adc4b30ec2 0xcb415c815b0ad6 0xd140b7415b833a 0x674259815b0ec2))) (q (q (w 0x5963d685e282b7 0x19542d186370fb5 0x168c08e416f8cb2 0x210c424857512f2) (w 0x67416d8345069e 0x2120b9c7610d42 0x5f63208953068a 0x5d4293417f9246)) (q (w 0x190c08f809110c6 0x130c27786550fae 0x16c2d38b00823f 0x1e2415c82b7142a) (w 0x1c3431b87b70de2 0xd1416d80850e12 0x14ac4e0840d023e 0x15d40ce88ff1236)))) (q (q (q (w 0x5f400184ef02fe 0x2a8c40f405b89de 0x10fc28884f5023f 0x190417188b110ae) (w 0xc02d890d0986 0x284024405b89de 0x12648788f3104a 0x196416385a302c9)) (q (w 0x2d8c16740a18aea 0x1e2415c882f165a 0x1c3408889d9128a 0x21416d86370e12) (w 0x103420480a1068a 0x14ac2df89c107f2 0x1a0c2ba8289033a 0x13bc02480a18006))) (q (q (w 0x14143bf416580b6 0x5d40dc8be314ae 0x215c1d1881e82fb 0x16c0b284c302fa) (w 0x293202dc003007a 0x315425e4165883a 0x130c3b2809102fb 0x19544a982c70c86)) (q (w 0x8b4029418d89ba 0xdec37882b9056e 0x1904322870d0222 0xd1404282db0c6e) (w 0x6741e2852b031a 0x15d40b984b5081a 0xc0ad84dd02fe 0x1b2c148881e80a7))))) (q (q (q (q (w 0x12cc002876104ee 0x1647389030006 0x88c21f89b102c9 0x1426e89531162) (w 0x21ec48686410c2e 0x1600183c500a6 0x169c50a8c751601 0xadc37a87890b26)) (q (w 0x1d843ae811d0572 0x674259832d001e 0x1374050400f8aea 0x3e0018049001e) (w 0x1261a781671491 0x20f41448683103e 0x16c002800f120e 0x1e12002c003007a))) (q (q (w 0x6744128c1b13d6 0x13d432885a301ae 0x1904458843f0a22 0xf44158bd512e2) (w 0x13bc00280d712a2 0x14e4978c1a801f 0xab431b82b70609 0x168c2d386511602)) (q (w 0x72434a80530b26 0x1a0c29585bf009e 0x67441282890aea 0x13bc00784491036) (w 0x33c06e8003007a 0x14218800501ae 0x13d45518812800b 0x22c4426845d0a3a)))) (q (q (q (w 0xc32082e30ca2 0x108a007c4ef0986 0x6e452b81890a0a 0x204a02dc4ef02ea) (w 0x22a402d884d0746 0x3e2618003001e 0x24dc21e840d0c4d 0x13f4065833f00be)) (q (w 0x2a8c36186c109f2 0xc1dc82830522 0x204c2958899113e 0x291202fc8a30ace) (w 0x6fc54340a189ba 0x1fcc183828d0197 0x14740bb8149066e 0x117452b89b106f6))) (q (q (w 0x22c411185a30492 0x219c1e286550ca2 0x228c44e85670a56 0x1244284851c819f) (w 0x9c26f809c81bb 0x14740bb84f50fe6 0x374211849b14ae 0x3f415c840d0812)) (q (w 0x33c31b86430222 0x8bc42686190142 0xee40b383eb112a 0x14ac2618899113e) (w 0x16fc0018683069e 0x3c419805f1152 0x3e40988a3113a 0x1400780d71025))))))) (q (q (q (q (q (q (w 0x5ac5ca4005807a 0x1a8c25a400f80c6 0x852013c40d171e 0x12cc196896f0086) (w 0x2dda02fc4f709f6 0x9a41f287ad0f0e 0xc27d84f700be 0x117c2b1899280bf)) (q (w 0x80a04ec2790b6e 0xd2c00840cf8c8a 0x1942008c6570b72 0x9b207ec5b709e2) (w 0x1adc3b2411180ba 0x29fc09884bd0996 0x4cc648411d8572 0xc1e281318562))) (q (q (w 0x106c02284b88267 0x12022c56f0392 0x47400140058266 0x32e0658306823b) (w 0x4042f184510b55 0x25455189f08203 0x1c0f541338006 0x1e5e181cb033e)) (q (w 0xf1409982ed0639 0x22fc26189dd0006 0x25414889f08267 0x1d5c36589d9110e) (w 0x26c426e84b30ec2 0x27f460585bd04d6 0x2774459813309ea 0x190443584c30562)))) (q (q (q (w 0x1444988bf0c2e 0x18c58a40958006 0x5ec25e87f50eda 0x22c44278a5702c2) (w 0x205421884ef06aa 0xac426186410006 0xd3421841338c2e 0x13d44fe8c0b04d6)) (q (w 0x22fc30b80950266 0x14449886b007a 0x1a0c1a281ec812b 0x59c42a41338006) (w 0x13bc25988350ec2 0x169c476414989ba 0x25fc1ee82ad0e62 0x295c015415b8d06))) (q (q (w 0x564524402b8a42 0x213c09981490056 0x130c14488150746 0x4ce44980030d06) (w 0x2d143d885a304e5 0x13741ac86c70cb2 0xd441a48a4501e6 0x59c3418289068a)) (q (w 0x2924295856f0006 0x4c40b388b30293 0x22bc45a83c5102a 0x224c00186830512) (w 0x13fc42781b9106a 0x4ce09984f50986 0x5640b0802b109d 0x1a540b7834502b6))))) (q (q (q (q (w 0x32406a84ef1166 0xf1440a84310262 0x1a0c14488af116a 0x114449856f0986) (w 0xae44980030d06 0x13fc42781b90861 0x269c099802b09ea 0xf445c80950986)) (q (w 0x33c32c4005800a 0x23c2015c3290caa 0x13d455140458dea 0x33e07f8164812b) (w 0x1a843d888230201 0x20414487610eba 0x53a080c4fb09ee 0x13bc015413184f6))) (q (q (w 0x56e03e846a8267 0x16dc20884f1093e 0x24c1cb88ce82cb 0x5be4898003104e) (w 0xc55183a51489 0x23dc4898117104e 0x21141a78084822f 0x217c3208003022e)) (q (w 0x15bc29589c102de 0x287a042c19d123e 0x2544422880509de 0x5640b0815d02c6) (w 0x106c2de8a8282bb 0x233c09e89e30392 0xd143b08a5b0d42 0x19545a984b5049a)))) (q (q (q (w 0x13bc07e81170056 0x190444488f71226 0x217c0ae891f0ade 0xa6207ec00302de) (w 0x1fc43b080ff0e6a 0x137427284eb0966 0x88c4d880ce822f 0x233c30d81170caa)) (q (w 0x3f4422834f0fa6 0x217c0ae80851212 0x22ec44483c502de 0xc01e891f0512) (w 0x144938641114a 0x21600288bb026a 0x33e2b786830241 0xd3c0b383851739))) (q (q (w 0x13dc02f8b45042a 0x23dc41380cf09f6 0x13c0e181c91226 0x67402985a50b4e) (w 0xc14485bf0d06 0x247c452856f1176 0x14e042803d000a 0x17e00186830201)) (q (w 0x1d5c4cd806114b1 0x47408889eb0dd6 0x244c413804900be 0xc341828911ee) (w 0x16fc452856f1176 0x21401e8005123e 0x168c065403d80a6 0x14a40088af30776)))))) (q (q (q (q (q (w 0x13bc303860d0c26 0x22ec09a803c8023 0x257416b403d800a 0x21a024c2b50716) (w 0x64c0c340538afa 0xe618a803880bf 0x1b2032c3c500c9 0xc54330406d8616)) (q (w 0x21e30e81fe810b 0x13a065c3fb059d 0xc54391404f8ad6 0x3f60b88104819f) (w 0x212080c3fb08ad 0x34c1f5408582f2 0xd62c58034820b 0x109a088cca50009))) (q (q (w 0x40c49f8407082e 0x18144f0884902ce 0x248c2c384a30c5a 0x78428e41178006) (w 0x13bc4ff80910a4e 0x21240a081028123 0x45c14480270122 0x15ac001891b0986)) (q (w 0x194a013c90d1056 0x128c30285f10146 0x248c2d682b1007e 0x266a051c5811122) (w 0x1bc456781ef00c2 0x1b1c20d896f1272 0x3cc49f86c30d82 0x130c048884902ce)))) (q (q (q (w 0x71c051856f0512 0x20ac013852f0006 0x9e00a88a911a6 0x13d42858aa310a1) (w 0x59c52284dd0116 0x27c43ff84c30562 0x18630b82cd0006 0x24627a85bd1755)) (q (w 0x28e0e38a7f0272 0x15bc2b580bb120d 0x22c462c89408177 0x2f54045858709ea) (w 0x137408bc6410986 0x185c15880bb0146 0x2b3c00340a380c2 0x24dc4ec800b0f12))) (q (q (w 0x1d5c3ae871b0dea 0x1e29581c70ec2 0xe2405880cb0ed5 0x142c30a880d0806) (w 0x254c04582dd0a06 0x137426f84e1081a 0xa2400384b3096a 0x207c05d8587104a)) (q (w 0x17241588bd50a5a 0x28c41081c712a2 0x54166800300c2 0x3282005c6410c2e) (w 0x282005c00b0c2e 0x20cc08b806182ce 0x2c40989e10562 0x9c32086170006))))) (q (q (q (q (w 0x4fa005c0050222 0x5d44ff80dd0182 0x1952013c37709de 0xfa428e408b8142) (w 0x25c09f40a381ba 0x1b8405184e50c9e 0x18b430280bd0116 0x59c43785870946)) (q (w 0xe8c4288027106e 0x59c4a0408b8006 0x233414486830292 0x232400a88c70116) (w 0x2144013883702ce 0x2a92045c0030746 0x1fda04bc5ad1886 0x1ed40bb86cb03ae))) (q (q (w 0x168c09f85e317c6 0x195432984e509d6 0x1cc42d188ec8147 0xb7c1ee80b18a8e) (w 0x1a0c2df80a3068a 0x25c466856f0512 0xac464886050c0e 0x20dc0b3808b0b02)) (q (w 0xc1d18851004e 0x1f1a013c4c3102e 0x283c07984bd02b2 0x71c17a87190d92) (w 0x22e001838b09de 0x59c27a81e50fd5 0x3cc25e815902d6 0xbd438c86c9141e)))) (q (q (q (w 0xe2c261808b038e 0xbf417a408b8006 0x22c01340a3838e 0x1b0449c81128117) (w 0x1414272851c8177 0x25bc51e84268183 0xbd43b58715082e 0x207c2b589510946)) (q (w 0x161c0e380030716 0x2c08880270116 0x25446244117800a 0x4440458587022e) (w 0x203a08bc0050016 0x12d438d86f50bca 0x1c3cc8a870966 0x16fc08a80470602))) (q (q (w 0x15ac14486830d26 0x207c41281c70a56 0x11e001838b1042 0x19542d184dd0eb1) (w 0x2c41ea41158ca6 0x454058c34505be 0x18b431a86050c0e 0xa2434185bf12a2)) (q (w 0xc1c588250ade 0x22c08b80470b02 0x2c0888015004e 0x105c5e74027800a) (w 0x59c61780bd012e 0x18b441986050c0e 0x130c4c184a300b6 0xcc2023c8670b0e))))))))) (q (q (q (q (q (q (q (q (w 0x3cc360805b9272 0x6e441985bf02ce 0xe2c34e84f50986 0x228c3418ca5112a) (w 0xc1d1884d008e 0x2c00280271026 0x22fa013c1830017 0x16340a180030422)) (q (w 0x20ac30b8086808f 0x9e013800b008e 0x13bc0dc80dd07d1 0x10b4115842e810f) (w 0x1fdc03884a502ee 0x59c1a78a49051a 0x231c04e8087106e 0x1dc30286830ace))) (q (q (w 0x2d442884c30c5a 0x205c45588c90746 0x49c001858d0626 0x1d0203bc0270016) (w 0xbc38d85990b2e 0xe2c15a83b50d3e 0x2f42017c2ed002a 0x3cc49f86c10aa6)) (q (w 0x130c01481db02b2 0xe8c01788b5109e 0x1fa2043c0030716 0x286c146815903ca) (w 0x202c341834f0092 0x13d41c381b9104a 0xe3c1c5880d191a 0x21c4a88003056a)))) (q (q (q (w 0x2054005802700ee 0x2c0138077010e 0x30a2005c00b015a 0x5a013c9d701da) (w 0x5d40dc818914ae 0x193c2f8401789de 0x30463e80dd0b9e 0x244c09540498946)) (q (w 0x217c018884502ce 0x209c001803d0746 0x55a03bc00b1176 0x12142418bbb0672) (w 0x17c406187f10012 0xfc27284eb0366 0x1dc484801b0b5a 0xe8c42f80310696))) (q (q (w 0x128c4f383c51112 0xe5c46781a70aca 0x209c01e89130006 0x217a018c00b1176) (w 0x5bc1db8ae9012a 0x222401889270c36 0x69c2b284a313ce 0x244c0018397119e)) (q (w 0x2c45d8827007a 0x1de28281f48063 0x69c2b388f704a9 0x2c00185bf1226) (w 0x10c2ff8024810f 0x2114040896f00ce 0x244c0ee88f7069e 0x217c01788cf1212))))) (q (q (q (q (w 0x2c00189270746 0x2042ff8066804b 0x89403c821b05ae 0x13d427b84fb004a) (w 0xe8c467885f010e 0x242447b8927005e 0x244c00181a70ace 0xaa012c00b123e)) (q (w 0x13745818079077a 0x291427a84f909fa 0x233c0ae8aa30c36 0x940b7839710be) (w 0x69c44485671212 0x209c01e89130006 0x2c018891f1176 0x87c0558678804b))) (q (q (w 0xf4432b402f8b96 0x209a018c4dd080e 0x2112021c00b1282 0x5840b3885f06d2) (w 0x1d41d84067904e 0x1acc39980a50246 0xa1c07c86c70d92 0x1d3c402848d00c6)) (q (w 0x148c37e870502ee 0x23dc48984dd09c2 0x176452288a500eb 0x13ec27a88270946) (w 0x217c1b4884509ee 0xc033804309fe 0x1e60058025124e 0x74414980330011)))) (q (q (q (w 0xc2c44486e10106 0x2e41a189148067 0x2a140728721138a 0x5b40198a5f13f2) (w 0xc2c2c589e70696 0x13fc42f836900f2 0xc44480670086 0x2c46782c1124e)) (q (w 0x43a019c4a3004a 0x2eec55281a90c1a 0x1e62f882610dc2 0xd2c03b826702ad) (w 0x2a403d807d025e 0x38c47c8069011a 0x201411d80e1094a 0x5640b3816b108a))) (q (q (w 0xf1444489131282 0x247c34188cf004a 0xe8c42f852f0066 0x2c41389270006) (w 0x1c1415683da80f7 0x1b2427083510e66 0x62c0798a451492 0x2ba03ec2890d06)) (q (w 0x38c47c800900d2 0x201411d80e1094a 0x5640b3816b108a 0x13d427d84f700fa) (w 0x22941d1885f00f6 0xc1e288f71226 0x247c4678927004a 0x14bc00588270066)))))) (q (q (q (q (q (w 0x1ee2b381a680d3 0x247c001891300d2 0x882034c00b0066 0x152a041c34b156a) (w 0x6d42dc810f0842 0x16fc2b780110106 0x1dc28f83771112 0x4627784a502ca)) (q (w 0xddc008812d0011 0x59c0b58845100a 0xa2434182c102b2 0x13dc27d807c8023) (w 0xe8c42f80110086 0x23dc489806d114a 0x233c49380250006 0x24244138033123e))) (q (q (w 0x276a008c00b00d2 0x944a0869d00ce 0xc41389270716 0x2912019c00b0022) (w 0x19c066818b00ea 0x23dc489891f0946 0x209c1d1885f004a 0x13ec27a80110006)) (q (w 0x2c493803309ee 0x59c00380808087 0x1a6144857505ce 0x1a0c034807b1149) (w 0xe2c47b89130086 0x13ec0088003104e 0x2c493803309ee 0x25bc37082d08087)))) (q (q (q (w 0x3cc2f886c304c2 0xfc2be80670b5a 0x209c01288890946 0x2c02189090006) (w 0x244c05188a480cf 0xc021838b11ee 0x440058827124e 0x1b042ee805a80d3)) (q (w 0x1a0c1c580f305ce 0x25bc49b821280b7 0x1ed43d687ab0d96 0x3f40708ab680eb) (w 0x16fc03a85e704e2 0x12941f2844f08b2 0x211440284ef035e 0x69c02d816702d6))) (q (q (w 0x247c341820900d2 0x13dc021890900ce 0xe8c42f803309f6 0x9447b8913104e) (w 0x249c00180110716 0x6944f140118016 0xce5d0888900e6 0x25c2a382e10b41)) (q (w 0x15ac48485ad154a 0x2e8404d80890c0e 0x19044448565017a 0xe7c0f383d28087) (w 0x278453f82f5108a 0x1db439a871b0daa 0xe2432084bd02ba 0x233c021885f0006))))) (q (q (q (q (w 0x2c01280110066 0x25bc26e84b080b7 0x242438a8c290486 0x13d40e3856b1496) (w 0xc021885f00b6 0x940088033119e 0x142c02b40438016 0x9f40ef824e80b7)) (q (w 0xf4c3cf81c50576 0xe240ae8a4b103a 0x103402d885f1546 0x254c5f583451212) (w 0x244c53f84b509ba 0x10c32080031112 0x1db437a871b0e6a 0x233c25e876512de))) (q (q (w 0x2c01280110066 0x15a021c00b123e 0x2114444882700c2 0x147202dc64113c2) (w 0x1b240798951166e 0x292c38a871912de 0x128c02d885f02ba 0xc02184f5038e)) (q (w 0x4448f8033119e 0x16a021c00b004a 0x229444480d90136 0x94008891f0086) (w 0x209a02dc00b0006 0x16c42f80619546 0x40a033c00b0006 0x2424413829b0096)))) (q (q (q (w 0xe244f080f1108a 0x16c42f84f909fa 0x190444488f700ce 0x4448f8033119e) (w 0xc02188a5004a 0x233a019c00b1226 0x10e008800b0126 0x12e001800b00c1)) (q (w 0x19dc1de82ef1361 0x217c4f0804b09ea 0x2224467861b0086 0x4432080250006) (w 0x52c41340438016 0xc25e876d0d96 0x4432089e1108a 0x2aba025c00b004a))) (q (q (w 0x290414d8c1f08a6 0x30bc23988f71226 0x52c361896f02ce 0xc09d8827108a) (w 0x4432089e10cb6 0x12e025800b004a 0xe2441380bb0521 0x2294021804b10be)) (q (w 0x1b2021c00b0006 0x177c1e9405b8ace 0x254c39983450462 0xa6c14884dd0d92) (w 0xe2432089e1104e 0x244c0d3805b119e 0x57401280330086 0x2c008804b10be))))))) (q (q (q (q (q (q (w 0x159c484400b8006 0x9603c803e8023 0x283c06584f70979 0xbd438a8719067e) (w 0xce0e3856b0ed6 0x12bc02084dd16f5 0x290a020c407082a 0xf6a021c0b30c02)) (q (w 0x34c418404b8236 0x91c231405b9022 0x27fc32c8b7b0c8a 0x18627789e106ee) (w 0x1403081110251 0x20ca033c00b018a 0x20f2034c81301a6 0x34c064883f0066))) (q (q (w 0x168c530403381aa 0x18141748653032a 0x124370406d8c16 0x5dc3f4828700da) (w 0x128c0608c7d17c6 0x161c3168605017a 0x1a4c51b804a8093 0x12441286830512)) (q (w 0x71c4a880a70432 0x207c405856b0a56 0x73c1c580690066 0x314030805b00ce) (w 0xce00280030016 0x1264f086050561 0x19e0248ca50251 0x1cac0f780ef07b5)))) (q (q (q (w 0x1a0c144856f0de2 0xbd442187171272 0x181430381c7012e 0xe2c64882b10b02) (w 0xba2036c00301a6 0x12c058872f0dde 0x1a0c144856f0b7e 0x182c0e38097104a)) (q (w 0x324415886050c0e 0xe2c29780c512e2 0x73c034806d1016 0xc00580670092) (w 0x12f2019c033000a 0x1e5450788870122 0x862024c7170e32 0xbd4525837f06da))) (q (q (w 0x34c41e81c70092 0x12e30b86410006 0x221c21480450f31 0x120423e843f0082) (w 0x27f428886e10b7a 0x185c320850b18f6 0x130c5ea85870aca 0x1245254041838e)) (q (w 0xa2400380410432 0x208440f8825038e 0x2f542b285870096 0x16c00180c50986) (w 0x54094864113c2 0x278402d80691232 0xcc30b82b10c82 0x20f2002c00b000a))))) (q (q (q (q (w 0x182003c8b301b6 0xb401e800b018a 0x552019c00b000a 0xd2c03b80990012) (w 0xc8c565885f02ea 0x16dc17286830fe2 0x184431b8927036e 0x247c4618b7b0cb2)) (q (w 0x13041bb89af13fe 0xc45d821d078a 0xb406b84ef0266 0x222400580c5104e) (w 0x1052002c033000a 0xaac2008051001a 0x16cc061851d08fe 0x159c1e084a3006a))) (q (q (w 0x159421884ef0892 0x213c0ba81da8013 0x14bc4a5868314a6 0x85c32883650012) (w 0x11c31686050c0e 0x10c427784c3024e 0x15944b589a910d6 0x2c06b88b50052)) (q (w 0x512004c003000a 0x2f5400b882b00fe 0x26a440a84310986 0x208405a856512d6) (w 0x2c00280030012 0x22ea004c005015a 0x36004800b026a 0xe2c047803b0021)))) (q (q (q (w 0x294c42f8369123e 0x233c4898003016e 0xddc46189270616 0x2c002800d005a) (w 0x31401040058012 0xb4002800d0016 0x2272002c0090016 0x12ca004c5710ad2)) (q (w 0x42b289d50062 0x1431187c312de 0x15b42b888a28017 0x140048000801b) (w 0x462b888a88013 0x242d684a30049 0xc9400085650402 0x1430e8003078a))) (q (q (w 0x8602a8866802f 0x1400080170019 0x140c2728a78802f 0x12444ab40258f66) (w 0x172c2b884228053 0x30a42f884e509d6 0x16b42b280110946 0x4600480050002)) (q (w 0xce4348815310a1 0x120c1bf839102b2 0x313430386130352 0x175c24283d51396) (w 0x9c40a6823f04c2 0x1594251803f0be2 0x1cd432d85ad0042 0xd1434086230f9a)))))) (q (q (q (q (q (w 0x128c5a4803e805b 0x25bc168802d0dc2 0x4434086230f86 0xc2b280090b5a) (w 0x5c00280010042 0x260028001001a 0x3645f80d71055 0x12008c5691219)) (q (w 0xccc41e4017820e 0x17bc08c84a31222 0x4ec285801704ee 0x1f2c3e18c270022) (w 0x49431187cd0d42 0x2ba2010c0050002 0x128c4f383b71956 0x159430d801710f6))) (q (q (w 0x1400080110012 0x215c4d588c6805b 0x24dc010802d002e 0x188c3e687c10e36) (w 0x140018001024a 0xbf41e482f08043 0x240c06b809f005b 0x5c463881f056a)) (q (w 0x4940088093002a 0x8400280030002 0xca4003811e8043 0x1dfc27585b30cb2) (w 0x2ba42e684f50a06 0x128c4f383b713c6 0x275c2b4887b10ae 0x4400485650c36)))) (q (q (q (w 0x8400280030002 0x231c638881e800f 0x84003801710ae 0x140018001024a) (w 0x1124109881e800f 0x1b2c61380171206 0x24dc3e1896f0f9a 0x409286230f82)) (q (w 0x1400180070d02 0x205421880f4800f 0xb6c0ca8234802f 0x2c25a8345080e) (w 0x1f3435085ad0012 0x1431187c312de 0x862a884b88017 0x29940ab80e90f4d))) (q (q (w 0x12145dd83390906 0xa4c061834b0bae 0x6cc01f89e70be2 0x17c2d680930946) (w 0x28441540318bb2 0x202409981630036 0x218c01f82a70526 0x176402f8003078a)) (q (w 0x159400480070062 0xc0a018c0050002 0x4c00c801d080a 0x139427589d7032a) (w 0x1904614861b1326 0x1c2d680090062 0x3402689788063 0x1c2d6803101ae))))) (q (q (q (q (w 0x21241dc882a801b 0x234c01f82930266 0xc00685d900be 0x9a018c009000e) (w 0xc0c350860709ae 0x264c25981950ec2 0xd1461484dd0c82 0x13bc21885ad12f2)) (q (w 0x2400680311852 0xa4c01f400d800e 0x17c40584ef0056 0x2c06d80d70bb2) (w 0x14001800d0d02 0x5a005c0070012 0x5a42e588bf0d02 0x4cc00d8835026e))) (q (q (w 0x17c415382930fea 0x17c00584a3007e 0x42b280070b5a 0x240028003078a) (w 0x15a440f40078bb2 0x362b4883c8017 0x2c069856901d5 0x15a43c74017818a)) (q (w 0x6e17680050002 0x9e3708b290351 0x29c418585651932 0xc62b4887a8057) (w 0xc425984dd0055 0x1f0c365896f002e 0x400586230f9a 0x1a0400480070616)))) (q (q (q (w 0x5e00280030036 0x132402b80710301 0x13d420b84dd131e 0x250449f8a45080e) (w 0x278400681670206 0xf142b280110c82 0xc400180070012 0x6e00280010016)) (q (w 0x13344a28595028d 0x1a041c586230f82 0x5400481dd0036 0x2c00b86dd0006) (w 0x3200dc0050002 0x402006c01118d6 0x1f0420d871b128a 0x188c61084f70f9a))) (q (q (w 0x1a0419e838b0d3a 0x34c06480d5001a 0x400586dd0036 0x5c00380050006) (w 0x7400984048017 0x183455281d30032 0xd9c18184e509d6 0x1c00581b100be)) (q (w 0x188a003c0090bb2 0x1b2c3e182911196 0x7a005c76112de 0x1c00280010ad2) (w 0x462b688b8801b 0x309c006852f0425 0x1f0449b87cd0d96 0x1431187c312de)))))))) (q (q (q (w 0x444128007121e 0x15b40028001000e 0xf02008c0050002 0x1400080110ada) (w 0x2c4124011800e 0xef44d884dd0966 0xc04e802501fe 0x221430d864105da)) (q (w 0x140008565001a 0x1a1445c83c1000e 0x14001801115d6 0xb41144013800e) (w 0x342978825056a 0x233445c890f002a 0xc00886850026 0x1a141e08007000a))) (w 0x1c00280030022 0x23 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,2072640),(2,2072696),(3,2072817),(4,2072744),(5,103069781104273810392293396),(6,2072804),(7,257511174986999933356833144849),(8,2072756),(10,1491011),(16,188023938293854),(19,9335043392732535292066),(20,990910679170154655),(23,631422266376464884735633801375),(27,270246217769091097),(28,631422266007399389527205552290),(33,57179302715430),(39,4058738588918745473062),(41,132506520756388),(50,9298028308494352777246),(53,1148550411499987113),(63,69822679785503),(64,102762605782353958121209876),(66,8892199937773231423647),(83,69822679662623),(90,92915846938689),(95,1085488470972170385),(97,1085469776657326242),(103,567034875341983123852542337172),(111,869295344739172509),(125,1265544484197007380),(128,4259864303160831471737884163940462421159755780),(129,37387757658137),(130,69821068976153),(133,1148536666195222673),(134,140204444623064),(137,170428463505449),(147,16711614633),(152,122105677222655503727239217),(167,14905446628856040955950),(173,71334740861516989099909265),(190,188031254069456),(194,16712122473),(204,138553096519884),(208,11363649248705133256724),(212,102266259734690),(214,1085493417432424617),(235,10330361346455935025169),(236,1031427681043259561),(252,3837377668280769347604),(271,1148550411701575856),(284,1112516666678870180),(296,169876694179860),(301,72846562344937562890936489),(305,1400675013140848681),(306,9076653871010986516646),(311,454893802491289638),(314,136905372713120),(320,1085473625216458909),(328,1261043631872221204),(336,1085473625552068770),(341,132507124498601),(342,14905541226988472623148),(344,16712122597),(379,1396183508611162150),(382,11474352250387853156372),(405,851279847053607069),(409,999920077515251869),(414,69827109068831),(415,229255154540621),(421,860288145685758111),(455,69822679760927),(467,72844901921771755551326367),(475,1148522920622260386),(510,22952001615),(512,13826056326),(536,12080873493),(568,262463237560108839246212947972),(614,113945169505690240801775636),(688,16912908309),(747,139654017433774),(828,140203706269886),(841,13208440776057900425257),(842,1823994134176776196),(847,170428463505461),(855,7121271971551890391199),(868,3514649),(869,3547417),(888,3481897),(905,31433842382079912250122248),(909,3547447),(930,14610298737421724516418),(953,58337681387915715420618897),(969,3449191),(970,3481959),(978,138548264091780),(1002,1135012667871715449),(1004,51177427936563469212387987540404125700),(1091,1612349146516611113),(1115,8855252377839759532060),(1173,1080963974248079414),(1179,3383639),(1183,38485054660628),(1184,51679194193940),(1186,3383679),(1190,138549270151198),(1197,22884892742),(1207,3416405),(1217,16712081592),(1223,132506051117216),(1242,3416373),(1246,306273915075067924),(1257,1144052852475240513),(1263,118761215754333),(1269,3383390),(1273,11437553318590417354790),(1275,999920077515530397),(1282,1031424932129874068),(1287,3514711),(1288,2547782),(1294,136903694672053),(1300,1387138925356941337),(1301,108210298332288148834803750),(1305,1387137825643986969),(1306,846776246755033139),(1314,50579682566164),(1317,1396151622304055327),(1320,1396185707835744309),(1321,70377267453983),(1343,6308986900),(1347,316946806270231605805400326182),(1358,70124745022643199228035236),(1366,132507124932784),(1367,311992929939422357805041467422),(1368,8892199939423304261792),(1383,170427993604115),(1386,1135039057156775977),(1395,1540349833776758920),(1396,77078097884006443725979810),(1412,1032535084037082625523725967380),(1416,1396185707164516383),(1430,1720445434923434075),(1438,22951976991),(1441,14647975838707683164185),(1482,257506036793989633953746812936),(1497,13245230645675735433224),(1511,8560316189677488537798),(1514,140204444549336),(1529,8892375604549595537584),(1537,8892375604550803300525),(1545,132506990739632),(1547,13245338775502938030142),(1562,153935990202393),(1567,3088454),(1607,1261024939771830280),(1608,16711983288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9c0e88a9d05fd 0x153411c81930c9e 0xc2c16081b10a92 0x2092009c1d906ea) (w 0x101c25a800b0ada 0x159400182ed0026 0x4008800d0012 0x2092005c005000e)) (q (w 0x240ee890f099a 0x24ac311856d000e 0x1c000800b002a 0x28d41794013800a) (w 0x12fc421855306ee 0x1c6c0d8882501a6 0x188c3e089370f9a 0x4c0628a051256))) (q (q (w 0x4004800d0022 0x42b68005000e 0x292c5574009800a 0x154c20c8453098e) (w 0x250449f82fd148a 0x59c005892b0206 0x23cc487882501a6 0x243428681116e)) (q (w 0x1c006852f0022 0xe00280010006 0x1615c825105b1 0x68416d81a30fb1) (w 0x264da8b08800f 0xab41eb813107b5 0x3614282ac8017 0x1a008c505131d)))) (q (q (q (w 0x341ee4007829e 0x83c0a7400d87ae 0x3e2005c00b001a 0x361a780d101f6) (w 0x32009c1c70085 0x18c2006c167033a 0xba00bc6190622 0x8459640198b16)) (q (w 0x7618886348037 0x15740ca85290a8d 0x7e378879503d6 0xe9c357835b0541) (w 0x5843f640219562 0x57c3fc402582d6 0x323a012c02510a6 0x8c079402780c6))) (q (q (w 0xc446402381ee 0xb60ac82748057 0x12017c16b03ad 0x24a2002c0c7033a) (w 0xa9410240318006 0xc45e4033862a 0xbdc60b8886806b 0x221c3cc871b038e)) (q (w 0x1c6c3c98a2a8077 0xf633487e50fc2 0x42a01fc49d17e5 0x17f45434041894a) (w 0xe2c34185bf007a 0x19cc32480c28087 0x14140cc40458bf2 0x154c17a40298052))))) (q (q (q (q (w 0x1f3438d8c3f008f 0x12e50882f48093 0x19201fc57d007d 0xa1c007404d8006) (w 0x2e341800a801f 0x242a028c0031051 0x15b449040558ad2 0x234202bc0010006)) (q (w 0x540018829099a 0x24a4035832a80b7 0xc468405f908e 0x2534008886080c3) (w 0xa6014851e8023 0x201c2de82a91559 0x1b043f180270cde 0x12f42ff89eb141e))) (q (q (w 0x13fc1c7839d11c6 0x9e02b8003067a 0x19627385050665 0xca033c571114d) (w 0x22f43ea88a70362 0x1fc5298027037e 0x42b28003014e 0x197c53f402780ae)) (q (w 0xad426e82fd05e2 0x21401a80110862 0x128c3ea868100ca 0x245c446852f00ae) (w 0x15c4453802710c2 0x33a008c0030002 0x3142b088e3129a 0x188c02484cd0716)))) (q (q (q (w 0x21842b888a70022 0xc000888d122e 0xc40288061004e 0x300c0d44011802a) (w 0xc617486130586 0x292c1e680230201 0xad445e803911c6 0xbd41798acf06fe)) (q (w 0x12fc31185530836 0x24dc4a289eb0f86 0x1d5c4b7871b0d96 0x15c4453888d0ec2) (w 0x17c0d880308047 0x223406280d30ac2 0x6c411c40319052 0xdfc15a8677117a))) (q (q (w 0x24fa019c2f505e6 0x148c0ac80330aa6 0x12cc25a84dd080e 0x20a4011803105fa) (w 0x245c2b888a700d6 0x128c00085650006 0x196c00a84c50a5e 0x44281864700ae)) (q (w 0x19a008c00311a2 0xedc2d88c13053a 0x191c28186770056 0x41442340158c36) (w 0x176447180df009a 0x96a011c003111a 0xeec1a585d70b62 0x1bc209842a8057)))))) (q (q (q (q (q (w 0x3a407384010f4a 0x5d4084802b02a2 0x14143658c35108e 0xcf431188610f9a) (w 0x15c4453802313a6 0x1594001888d1252 0x110c02b84a30002 0x4400a80510022)) (q (w 0x15c00085650006 0x6b41db8ae88023 0x1142e581990822 0x99200ac61b111a) (w 0x30c0fd81f3076e 0x1044029803f035a 0x186c00a85070332 0x6a00ac88d0946))) (q (q (w 0x28142b0401b89ee 0x13ec1fe402b818a 0x30d400d802b0102 0x1b2c4b78937128a) (w 0x188c3e687c30f82 0x24a4414802313a6 0x4402b8565002a 0x15c445388fb122e)) (q (w 0x66200ac0030002 0xa944fb803f0a12 0x9c31188610faa 0x12cc26e882900b6) (w 0x245c00880570946 0x23440008571114e 0x12200dc003002a 0x1f5447186230716)))) (q (q (q (w 0x15c445385610502 0x8e02b80030002 0x12fc15a855305e5 0x188c3ea8281117a) (w 0x25bc38d89370f86 0x8c00d87610eae 0x42b888a700ae 0x6e001801511a2)) (q (w 0x13cc241894d0a45 0xfc15580270332 0x1f5434082a51052 0x229c00880570946) (w 0x5446880010ae2 0x16a011c01b0006 0xc48b882901a6 0x6c42380230c46))) (q (q (w 0xc00a80010ae2 0xdfc023893e8037 0xa9c33c8019004a 0x87c2e58507054a) (w 0xf2434f40198aca 0xa9445e88e3006e 0x664029803f0362 0x16c17e86230032)) (q (w 0x24a403588290062 0x229c00a88d10036 0x223448b88fb0ae2 0x15c00085650006) (w 0x2008c0110a5e 0x6008800300aa 0x283c5a18b3d0e89 0x49c45340118d92))))) (q (q (q (q (w 0x2d429a82fc802b 0x25bc2b08a29096a 0x245c5288715136a 0x22f418d88e311f6) (w 0xc4c46888290632 0x2d200cc8a7002a 0xc6c4718917030a 0x24a430b88a7002a)) (q (w 0x168c00f40158032 0x16fc0e382890086 0x16fc01d40198ade 0x27cc00c87168037) (w 0xf448585ff0b02 0x71c2df856f0036 0x2f3a00cc6830716 0x5200dc42708be))) (q (q (w 0xcfc00840198032 0xe2408987150e32 0x46009841902c2 0x201c031816b0e25) (w 0x71c00888610082 0x2f5415885651216 0x245c00c89290c2e 0xa24261882911f6)) (q (w 0xb407b4011802a 0x10b425e805909ea 0x1c6420b86c9141e 0xe2c0e382f50096) (w 0x4342c384a31252 0x5426180111242 0xc5c31840119052 0xac4485826f006a)))) (q (q (q (w 0x540e3801111c6 0x2ecc34940138986 0x2b54485856500c6 0x324431a88071242) (w 0xd418b87730042 0xdfc430894d056a 0x223417a8b1105e6 0x71c00888e31052)) (q (w 0x185c49484c3002a 0x1a4c48540198026 0x544c18c911242 0x1e5400986171252) (w 0xbf2009c0190e2e 0xc5c45e82630ac2 0x23ec48b80190026 0x444718829002a))) (q (q (w 0x4e50e80348023 0x12ca00bc01711c5 0x211c4b7817513be 0x18c017800d0d86) (w 0x7447184a3002a 0x242c50e8561117a 0x248426185870562 0x20a400888d10c32)) (q (w 0x12cc20b895a801b 0x9d426e801b09ea 0x344038177017e 0xac450e85610946) (w 0x234430c89210b0e 0x5f2006c4c30022 0x291436084dd126e 0x3443081610522))))))) (q (q (q (q (w 0x7450e88e30ac2 0x20a449085870946 0x36261801111a2 0xa200cc1f91379) (w 0x12cc2d184dd02b6 0x101c261896f0012 0x342ba819d0032 0x2b9a004c4a5002a)) (q (w 0x1bb43b281f100b2 0x58442388610012 0x64203815902ce 0x3c40384a50512) (w 0x130c006819d0aea 0x2182004c0151052 0x2c14889290082 0x20a448b872d0d86))) (q (q (w 0x13a005c00d0986 0x68400384710b82 0xae434a800b136a 0x201c00c840d122e) (w 0x2e5402e88fb001e 0x342ba82890012 0x1e00a8829033a 0x1a5451989b50015)) (q (w 0x2e5402e8007000a 0xa2400788070012 0x20a400c840d11f6 0x540068575033a) (w 0x130c00888d1002e 0x14158890a800b 0x4c00888d10c32 0x1584261801111a2)))) (w 0x4446884c3143a 0x140008924800b 0x6 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h76 h100 h112 h122 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3913,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1032,(R u101 (R u65 Z1698 65) 101),(R u57 Z2927 57)⟩,⟨⟨Z291,Z4008,Z291,Z291⟩,Z1195,(R u101 Z1996 101),Z3271⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,Z1390,(R Z2406 u48 48),Z3525⟩,⟨(R Z824 u76 76),Z1554,(R u100 Z2687 100),Z3757⟩⟩,⟨⟨⟨Z35,(R Z3934 u76 76),Z35,Z35⟩,(R u85 Z1064 85),(R u100 Z1858 100),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨Z376,Z4029,Z376,Z376⟩,Z1223,(R u112 Z2051 112),Z3339⟩,⟨⟨Z690,(R Z4163 u62 62),Z690,Z690⟩,(R Z1444 u76 76),(R (R u112 Z2484 112) u128 128),Z3608⟩,⟨Z901,Z1577,(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3956,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u101 Z1892 101),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z449 65),Z4050,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3432⟩,⟨(R Z747 u11 11),(R u85 Z1493 85),Z2580,Z3661⟩,⟨Z941,Z1599,(R u51 Z2813 51),Z3858⟩⟩,⟨⟨⟨Z155,(R Z3979 u62 62),Z155,Z155⟩,(R u85 Z1159 85),(R u101 Z1937 101),Z3225⟩,⟨⟨Z491,Z4076,Z491,Z491⟩,Z1331,(R u42 Z2347 42),Z3495⟩,⟨Z783,Z1532,(R (R u51 Z2619 51) u59 59),Z3715⟩,⟨Z992,Z1634,Z2880,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3917,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u42 Z1729 42),(R u121 Z2937 121)⟩,⟨⟨(R Z323 u5 5),Z4012,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1200,Z2011,Z3317⟩,⟨⟨Z648,Z4145,Z648,Z648⟩,Z1421,(R u112 Z2417 112),Z3563⟩,⟨(R u21 (R u1 Z847 1) 21),Z1559,Z2691,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3938 u62 62) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1073 85),(R u100 Z1866 100),Z3087⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,Z1228,(R u112 Z2057 112),Z3353⟩,⟨⟨Z695,(R Z4167 u62 62),Z695,Z695⟩,(R u21 Z1452 21),Z2488,Z3613⟩,⟨Z908,Z1584,(R Z2777 u62 62),Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3960,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121)⟩,⟨⟨(R u42 Z463 42),Z4059,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u121 Z1277 121),(R u37 Z2284 37),Z3437⟩,⟨Z757,Z1503,(R Z2591 u122 122),Z3668⟩,⟨(R u51 Z946 51),Z1610,Z2830,Z3862⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3983,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1169 85),(R u101 Z1941 101),(R Z3233 u59 59)⟩,⟨⟨Z555,Z4088,Z555,Z555⟩,(R Z1339 u122 122),Z2365,Z3505⟩,⟨Z791,Z1538,(R u51 Z2649 51),Z3721⟩,⟨Z1001,Z1649,Z2884,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3921 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1046 21),(R u100 Z1750 100),(R u121 Z2941 121)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,Z1214,(R u112 (R u100 Z2042 100) 112),Z3322⟩,⟨⟨(R Z668 u69 69),Z4155,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1427,(R Z2434 u107 107),Z3570⟩,⟨(R u85 (R u65 Z873 65) 85),Z1563,Z2700,Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3942,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u37 Z1873 37),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1232,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3390⟩,⟨Z711,(R u21 Z1462 21),Z2545,Z3617⟩,⟨Z924,Z1588,Z2792,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3965,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z471,(R Z4063 u62 62),Z471,Z471⟩,Z1296,(R u101 Z2304 101),Z3454⟩,⟨Z773,Z1514,(R u51 Z2600 51),Z3691⟩,⟨Z967,Z1626,Z2852,Z3868⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3987,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1182,(R u37 Z1961 37),Z3255⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4094,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2375,Z3512⟩,⟨Z805,Z1542,(R u51 Z2656 51),Z3745⟩,⟨(R Z1015 u28 28),(R Z1656 u128 128),(R Z2906 u128 128),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3925 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u51 (R u43 Z1782 43) 51),(R u121 Z3029 121)⟩,⟨⟨Z346,Z4020,Z346,Z346⟩,Z1219,(R u112 Z2046 112),Z3328⟩,⟨⟨Z681,(R Z4159 u62 62),Z681,Z681⟩,Z1435,(R u112 Z2470 112),Z3578⟩,⟨Z896,Z1570,(R u37 (R u21 Z2720 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3946,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1086 21),(R u37 Z1880 37),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z437 65),Z4046,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3403⟩,⟨Z723,(R u85 Z1481 85),(R Z2562 u58 58),Z3632⟩,⟨Z930,Z1595,Z2797,Z3835⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,(R u21 Z1144 21),(R u37 Z1913 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u42 Z477 42),Z4071,(R u42 Z477 42),(R u42 Z477 42)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2322 101),Z3488⟩,⟨Z777,(R Z1525 u62 62),(R u51 Z2613 51),Z3708⟩,⟨(R Z985 u115 115),Z1630,Z2859,Z3875⟩⟩,⟨⟨⟨Z284,Z4001,Z284,Z284⟩,Z1190,(R u37 Z1974 37),(R Z3261 u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4098,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1384,(R u43 Z2395 43),Z3519⟩,⟨(R u112 Z813 112),Z1546,Z2665,Z3750⟩,⟨Z1022,(R u37 (R u1 Z1666 1) 37),(R Z2910 u128 128),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3914,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1036,(R u101 (R u65 Z1703 65) 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z296 u69 69),Z4009,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,(R u101 Z1998 101),Z3273⟩,⟨⟨(R Z642 u5 5),Z4142,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1391,(R u112 Z2411 112),Z3528⟩,⟨Z830,Z1556,Z2688,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3935 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u100 Z1861 100),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z377,Z4030,Z377,Z377⟩,Z1225,(R u112 (R u100 Z2054 100) 112),Z3341⟩,⟨⟨Z691,Z4164,Z691,Z691⟩,(R Z1445 u76 76),(R (R u112 Z2485 112) u128 128),Z3609⟩,⟨Z903,Z1580,Z2753,Z3821⟩⟩,⟨⟨⟨Z88,Z3957,Z88,Z88⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R u121 Z3137 121)⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,(R u121 Z1268 121),(R u112 (R u100 Z2266 100) 112),Z3433⟩,⟨(R Z749 u11 11),Z1496,Z2586,Z3663⟩,⟨(R u51 Z943 51),Z1600,Z2814,Z3859⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,(R u85 Z1166 85),(R u101 Z1938 101),Z3227⟩,⟨⟨Z502,(R Z4077 u62 62),Z502,Z502⟩,(R Z1336 u122 122),(R (R Z2353 u48 48) u62 62),Z3496⟩,⟨Z785,Z1533,(R (R u51 Z2620 51) u59 59),Z3716⟩,⟨Z993,Z1637,Z2881,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3918 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1040,(R u42 Z1730 42),(R u121 Z2938 121)⟩,⟨⟨(R Z326 u5 5),(R Z4013 u62 62),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1201,Z2021,Z3318⟩,⟨⟨Z650,(R Z4146 u62 62),Z650,Z650⟩,Z1422,(R u112 Z2418 112),Z3564⟩,⟨(R u21 (R u1 Z849 1) 21),Z1560,(R u100 Z2692 100),Z3782⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3939 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1867 100),Z3088⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,Z1229,(R (R Z2112 u106 106) u107 107),Z3359⟩,⟨Z697,(R u21 Z1455 21),(R u57 (R u51 Z2490 51) 57),Z3614⟩,⟨Z920,Z1585,(R Z2778 u62 62),Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3961,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),Z1905,(R u121 Z3150 121)⟩,⟨⟨Z465,Z4060,Z465,Z465⟩,Z1282,(R u37 Z2285 37),Z3439⟩,⟨Z764,Z1506,(R Z2592 u122 122),Z3670⟩,⟨(R u51 Z954 51),Z1614,Z2840,Z3863⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3984,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1170 85),Z1957,(R Z3234 u59 59)⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4091,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,(R Z1340 u122 122),(R u112 Z2369 112),Z3508⟩,⟨Z794,Z1539,(R u51 Z2651 51),Z3722⟩,⟨(R Z1011 u28 28),Z1653,Z2885,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3922 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1048 21),(R u100 Z1754 100),(R u121 Z2943 121)⟩,⟨⟨Z335,Z4017,Z335,Z335⟩,Z1215,(R u100 Z2043 100),Z3323⟩,⟨⟨(R Z669 u69 69),Z4156,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1429,(R u112 Z2462 112),Z3572⟩,⟨(R u85 (R u65 Z875 65) 85),Z1565,(R u37 (R u21 Z2710 21) 37),Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u37 Z1875 37),(R Z3102 u122 122)⟩,⟨⟨(R u1 Z414 1),Z4042,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3395⟩,⟨Z718,(R u21 Z1464 21),Z2551,Z3618⟩,⟨Z925,Z1589,Z2793,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u37 Z1910 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u42 Z472 42),Z4064,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1305,(R u101 Z2311 101),Z3458⟩,⟨Z774,Z1517,(R u51 Z2604 51),Z3694⟩,⟨Z968,(R Z1627 u28 28),(R Z2854 u115 115),Z3870⟩⟩,⟨⟨⟨Z258,Z3988,Z258,Z258⟩,Z1187,(R u37 Z1969 37),(R Z3258 u128 128)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4095,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2380 u106 106),Z3514⟩,⟨Z806,Z1543,Z2658,Z3746⟩,⟨Z1016,(R Z1657 u128 128),(R Z2907 u128 128),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3926 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u51 (R u43 Z1785 43) 51),(R u121 Z3038 121)⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,Z1220,(R u112 (R u100 Z2048 100) 112),Z3331⟩,⟨⟨Z683,Z4160,Z683,Z683⟩,Z1438,(R u112 Z2474 112),Z3579⟩,⟨Z897,Z1571,(R u101 (R u85 Z2736 85) 101),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,(R u37 Z1885 37),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1248 57),(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3408⟩,⟨Z724,(R u85 Z1487 85),(R Z2563 u58 58),Z3635⟩,⟨Z932,Z1596,Z2802,Z3840⟩⟩,⟨⟨⟨Z146,Z3976,Z146,Z146⟩,(R u85 Z1156 85),(R u101 Z1933 101),Z3211⟩,⟨⟨(R u42 Z478 42),Z4073,(R u42 Z478 42),(R u42 Z478 42)⟩,(R (R Z1314 u28 28) u58 58),Z2325,Z3489⟩,⟨Z778,Z1527,(R (R u51 Z2615 51) u59 59),Z3710⟩,⟨(R Z988 u115 115),(R Z1631 u28 28),Z2863,Z3880⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,Z1191,(R u101 Z1986 101),(R Z3262 u128 128)⟩,⟨⟨Z618,(R Z4099 u62 62),Z618,Z618⟩,Z1387,(R u43 Z2399 43),Z3521⟩,⟨(R u112 Z818 112),Z1547,Z2684,Z3752⟩,⟨Z1026,(R u37 (R u1 Z1672 1) 37),(R Z2911 u128 128),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1037,(R u101 (R u65 Z1704 65) 101),(R u121 Z2935 121)⟩,⟨⟨(R Z298 u69 69),Z4010,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1197,(R u101 Z2000 101),Z3282⟩,⟨⟨Z645,Z4143,Z645,Z645⟩,Z1392,(R u112 Z2412 112),Z3559⟩,⟨(R u21 (R u1 Z836 1) 21),Z1557,(R u100 Z2689 100),Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3936 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u100 Z1862 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z379,Z4031,Z379,Z379⟩,Z1226,(R u112 (R u100 Z2055 100) 112),Z3351⟩,⟨⟨Z692,(R Z4165 u62 62),Z692,Z692⟩,(R Z1446 u76 76),(R (R u112 Z2486 112) u128 128),Z3610⟩,⟨Z904,Z1582,Z2765,Z3822⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3958,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1108 85),(R u101 Z1896 101),(R u121 Z3138 121)⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,(R u121 Z1271 121),Z2276,Z3434⟩,⟨Z751,Z1500,(R Z2588 u122 122),Z3665⟩,⟨Z944,Z1606,Z2815,Z3860⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3981,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1167 85),(R u101 Z1939 101),Z3231⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4078,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R Z1337 u122 122),(R u112 Z2358 112),Z3501⟩,⟨Z788,Z1536,Z2647,Z3718⟩,⟨Z995,Z1643,Z2882,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3919 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R u42 Z1732 42),(R u121 Z2939 121)⟩,⟨⟨Z331,(R Z4014 u62 62),Z331,Z331⟩,Z1202,(R (R Z2032 u36 36) u48 48),Z3319⟩,⟨⟨Z656,Z4147,Z656,Z656⟩,Z1424,Z2424,Z3568⟩,⟨(R u85 (R u65 Z862 65) 85),Z1561,(R u100 Z2693 100),Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3940,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u100 Z1869 100),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,Z1230,(R u42 Z2135 42),Z3384⟩,⟨Z701,(R u21 Z1458 21),(R Z2537 u115 115),Z3615⟩,⟨Z922,Z1586,Z2790,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u37 Z1906 37),Z3194⟩,⟨⟨(R u42 Z466 42),Z4061,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1288,(R u37 Z2290 37),Z3443⟩,⟨Z767,Z1511,(R Z2593 u122 122),Z3689⟩,⟨(R u51 Z956 51),Z1616,Z2841,Z3864⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3985,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R Z3236 u59 59)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4092,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z1341,(R u112 Z2370 112),Z3509⟩,⟨(R Z799 u48 48),Z1540,(R u51 Z2652 51),Z3724⟩,⟨(R Z1013 u28 28),(R Z1654 u128 128),Z2897,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3923 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R Z1763 u106 106),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z343,Z4018,Z343,Z343⟩,Z1216,(R u100 Z2044 100),Z3325⟩,⟨⟨(R Z670 u69 69),Z4157,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1431,(R u112 Z2465 112),Z3574⟩,⟨Z883,Z1566,(R u37 (R u21 Z2716 21) 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),(R u37 Z1876 37),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R (R Z429 u11 11) u41 41),Z4044,(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,(R u57 Z1239 57),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3399⟩,⟨Z720,(R u85 Z1475 85),Z2557,Z3619⟩,⟨Z927,Z1591,Z2794,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u37 Z1911 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u42 Z474 42),Z4065,(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2313 101),Z3467⟩,⟨Z775,(R Z1523 u62 62),(R u51 Z2606 51),Z3696⟩,⟨Z970,(R Z1628 u28 28),(R Z2855 u115 115),Z3871⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,Z1188,(R u37 Z1970 37),(R Z3259 u128 128)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4096,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2382,Z3515⟩,⟨(R u112 Z807 112),Z1544,Z2660,Z3747⟩,⟨Z1020,(R Z1658 u128 128),Z2908,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3927 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R (R Z1817 u107 107) u115 115),Z3052⟩,⟨⟨Z365,Z4026,Z365,Z365⟩,Z1221,(R u100 Z2049 100),Z3333⟩,⟨⟨Z684,Z4161,Z684,Z684⟩,(R Z1441 u76 76),(R (R u112 Z2482 112) u128 128),Z3598⟩,⟨Z898,Z1572,(R u101 (R u85 Z2742 85) 101),Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3953,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z443 65),(R Z4048 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3410⟩,⟨Z734,(R u85 Z1488 85),(R Z2565 u58 58),Z3637⟩,⟨Z934,Z1597,Z2806,Z3841⟩⟩,⟨⟨⟨Z149,Z3977,Z149,Z149⟩,(R u85 Z1157 85),(R u101 Z1934 101),Z3214⟩,⟨⟨(R u42 Z479 42),Z4074,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1315,Z2329,Z3491⟩,⟨Z780,Z1529,(R (R u51 Z2616 51) u59 59),Z3712⟩,⟨Z989,(R Z1632 u28 28),Z2866,Z3881⟩⟩,⟨⟨⟨Z288,Z4006,Z288,Z288⟩,Z1193,(R u101 Z1987 101),Z3263⟩,⟨⟨Z619,(R Z4100 u62 62),Z619,Z619⟩,Z1388,(R u43 Z2400 43),Z3522⟩,⟨(R u112 Z819 112),Z1550,(R u100 Z2685 100),Z3754⟩,⟨Z1028,(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3916 u62 62),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1038,Z1712,(R u121 Z2936 121)⟩,⟨⟨Z309,Z4011,Z309,Z309⟩,Z1199,Z2009,(R (R Z3288 u48 48) u62 62)⟩,⟨⟨Z647,Z4144,Z647,Z647⟩,Z1393,(R u112 Z2416 112),Z3560⟩,⟨(R u21 (R u1 Z842 1) 21),Z1558,(R u100 Z2690 100),Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3937 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R u100 Z1865 100),(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨Z400,(R Z4032 u62 62),Z400,Z400⟩,Z1227,(R u100 Z2056 100),Z3352⟩,⟨⟨Z694,Z4166,Z694,Z694⟩,(R u21 Z1449 21),(R (R u112 Z2487 112) u128 128),Z3612⟩,⟨Z906,Z1583,Z2766,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3959 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u101 Z1901 101),(R u121 Z3143 121)⟩,⟨⟨Z462,Z4057,Z462,Z462⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3436⟩,⟨Z753,Z1501,(R Z2589 u122 122),Z3666⟩,⟨(R u51 Z945 51),Z1609,(R u51 Z2823 51),Z3861⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3982,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1168 85),(R u101 Z1940 101),(R Z3232 u59 59)⟩,⟨⟨Z550,Z4087,Z550,Z550⟩,(R Z1338 u122 122),(R u112 Z2359 112),Z3503⟩,⟨Z789,Z1537,(R u51 Z2648 51),Z3719⟩,⟨Z996,Z1644,Z2883,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3920 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R Z1735 u36 36),(R u121 Z2940 121)⟩,⟨⟨Z332,Z4015,Z332,Z332⟩,Z1213,(R (R Z2033 u36 36) u48 48),Z3321⟩,⟨⟨(R Z666 u69 69),Z4154,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1425,Z2428,Z3569⟩,⟨(R u85 (R u65 Z868 65) 85),Z1562,(R Z2695 u115 115),Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3941,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u100 Z1870 100),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,Z1231,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3385⟩,⟨Z702,(R u21 Z1461 21),Z2541,Z3616⟩,⟨Z923,Z1587,Z2791,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u37 Z1907 37),Z3204⟩,⟨⟨(R u42 Z469 42),Z4062,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1293,(R u37 Z2291 37),Z3449⟩,⟨Z772,Z1512,(R u51 Z2598 51),Z3690⟩,⟨Z957,Z1620,Z2842,Z3866⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3986,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1180,(R u37 Z1960 37),(R Z3237 u59 59)⟩,⟨⟨Z576,Z4093,Z576,Z576⟩,(R (R Z1363 u28 28) u59 59),(R u112 Z2371 112),Z3510⟩,⟨(R Z800 u48 48),Z1541,(R u51 Z2654 51),Z3742⟩,⟨(R Z1014 u28 28),(R Z1655 u128 128),Z2904,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3924 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1053 21),Z1765,(R u121 Z3026 121)⟩,⟨⟨Z344,Z4019,Z344,Z344⟩,Z1217,(R u112 Z2045 112),Z3327⟩,⟨⟨Z671,(R Z4158 u62 62),Z671,Z671⟩,Z1433,(R u112 Z2468 112),Z3577⟩,⟨Z894,Z1569,(R u37 (R u21 Z2719 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3945,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R u37 Z1879 37),Z3105⟩,⟨⟨(R u65 Z434 65),Z4045,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3401⟩,⟨Z722,(R u85 Z1478 85),Z2560,Z3620⟩,⟨Z929,Z1592,Z2796,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3973,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u37 Z1912 37),(R Z3209 u122 122)⟩,⟨⟨(R u42 Z475 42),Z4066,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3475⟩,⟨Z776,(R Z1524 u62 62),(R u51 Z2610 51),Z3707⟩,⟨Z979,(R Z1629 u28 28),(R Z2858 u115 115),Z3872⟩⟩,⟨⟨⟨Z262,Z3991,Z262,Z262⟩,Z1189,(R u37 Z1972 37),(R Z3260 u128 128)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4097,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R (R Z1367 u11 11) u59 59),(R u43 Z2394 43),Z3517⟩,⟨(R u112 Z812 112),Z1545,Z2662,Z3749⟩,⟨Z1021,Z1659,(R Z2909 u128 128),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3932 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u100 Z1857 100),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨Z366,Z4028,Z366,Z366⟩,Z1222,(R u100 Z2050 100),Z3337⟩,⟨⟨Z687,Z4162,Z687,Z687⟩,(R Z1443 u76 76),(R u112 Z2483 112),Z3602⟩,⟨Z899,Z1573,(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R u101 Z1889 101),(R Z3129 u62 62)⟩,⟨⟨(R u65 Z447 65),Z4049,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1256,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3412⟩,⟨(R Z745 u11 11),(R u85 Z1490 85),(R Z2567 u58 58),Z3641⟩,⟨Z936,Z1598,(R u51 Z2811 51),Z3854⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,(R u85 Z1158 85),(R u101 Z1936 101),Z3221⟩,⟨⟨Z480,Z4075,Z480,Z480⟩,Z1325,(R u42 Z2336 42),Z3493⟩,⟨Z782,Z1530,(R (R u51 Z2618 51) u59 59),Z3713⟩,⟨Z990,Z1633,Z2877,Z3882⟩⟩,⟨⟨⟨Z290,Z4007,Z290,Z290⟩,Z1194,(R u101 Z1995 101),Z3269⟩,⟨⟨Z621,Z4101,Z621,Z621⟩,Z1389,(R u43 Z2401 43),Z3524⟩,⟨(R u112 Z823 112),Z1553,Z2686,Z3756⟩,⟨Z1029,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
