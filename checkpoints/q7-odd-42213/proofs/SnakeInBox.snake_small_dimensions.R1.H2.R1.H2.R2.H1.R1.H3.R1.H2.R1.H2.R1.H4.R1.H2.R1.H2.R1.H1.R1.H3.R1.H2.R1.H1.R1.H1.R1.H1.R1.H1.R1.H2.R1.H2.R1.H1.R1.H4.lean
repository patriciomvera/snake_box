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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 483363) (lf 127557309071496) (lf 17114816699)) (node (node (lf 9961593105864873598982) (lf 17046683755) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030833321) (lf 16174948497) (lf 3309861)) (node (lf 32437673631771) (lf 136902151184565) (lf 13134568226422339960868) (lf 3244381)) (node (lf 417827) (lf 106115691372719) (lf 8523735119) (lf 13087408144))) (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 1679437) (lf 140203773386943)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 6376087579) (lf 3309875)) (node (lf 51131384602653) (lf 12685107355) (lf 1908841) (lf 3457383)) (node (lf 99517413531813) (lf 9371806279240076607646) (lf 111225898279994892218925104) (lf 10469859356))) (node (node (node (lf 1105927) (lf 125357211287616) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 1695823) (lf 3260675)) (node (lf 1946329093) (lf 846777897163571364) (lf 139103053652125) (lf 3350935)) (node (lf 10551960982613844549646) (lf 139100906021021) (lf 16712081641) (lf 3391859)) (node (lf 2751782919) (lf 869299194305118384) (lf 2023651) (lf 15771877406))) (node (node (node (lf 11342520455) (lf 2064451) (lf 11342520455) (lf 11342520455)) (lf 35737416622097) (lf 16040714383) (lf 3490067)) (node (lf 10805764245) (lf 9076653869361651925158) (lf 14967087265) (lf 3342667)) (node (lf 106113677910173) (lf 35738356211759) (lf 62129722662957) (lf 3359103)) (node (lf 10920940892388331929608) (lf 11953940561512599404548) (lf 206716776947816) (lf 15301640227)))) (node (node (node (node (lf 155655) (lf 15771959336) (lf 155655) (lf 155655)) (lf 1532077) (lf 647235) (lf 139104999932092)) (node (node (lf 96217938911367) (lf 139654083887216) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 22817767492) (lf 3309863)) (node (lf 120407194837147) (lf 12953526441) (lf 1062977070778040484) (lf 3211615)) (node (lf 1466531) (lf 140200686117039) (lf 140203907735727) (lf 136349106503696))) (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 15906250925) (lf 6241755205) (lf 1148555359906676926)) (node (lf 3422724115) (lf 12282388627) (lf 16846119067) (lf 3473717)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 8121098345) (lf 3244397)) (node (lf 125906229469349) (lf 70922862567473) (lf 132507057856689) (lf 16912711708))) (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 6375989319) (lf 3416479)) (node (lf 10537312403) (lf 846777897163456660) (lf 8523604047) (lf 3473729)) (node (lf 8191075032088930599054) (lf 106115557073053) (lf 1117024664621449384) (lf 3408249)) (node (lf 88858040197222780681601030) (lf 869298094524989600) (lf 2056371) (lf 139648580960286))) (node (node (node (lf 11342520453) (lf 15301697636) (lf 11342520453) (lf 11342520453)) (lf 35737416605713) (lf 1513254010252525584) (lf 3326235)) (node (lf 10805747849) (lf 106115288719541) (lf 122060556337312) (lf 3391829)) (node (lf 1319071) (lf 69823350956079) (lf 132507057823917) (lf 3473791)) (node (lf 97318121824393) (lf 1630279) (lf 16712122552) (lf 1925283)))) (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 12175328519692063703106) (lf 69827243663455)) (node (lf 1187857) (lf 8855301943827497320592) (lf 186923151294484) (lf 3522857)) (node (lf 981886983952629915) (lf 9150449853405433594024) (lf 7449894983) (lf 3514795)) (node (lf 55528357437477) (lf 140200551866527) (lf 1144045712696787118) (lf 10469269532))) (node (node (node (lf 10000343173) (lf 12214689846) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 14027432133) (lf 70927023808577)) (node (lf 10403111059) (lf 33538661720085) (lf 6241755165) (lf 3408183)) (node (lf 8117414157133615939732) (lf 35738221977645) (lf 62129454227497) (lf 3285391)) (node (lf 6641602578041397330052) (lf 11806492703664705601568) (lf 1085498367919390896) (lf 92369580261406))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 14027448519) (lf 3383707)) (node (lf 12147925125) (lf 170427993702438) (lf 17114587355) (lf 3227973)) (node (lf 1318945) (lf 139100905971869) (lf 876643) (lf 3506553)) (node (lf 100617059360903) (lf 811075) (lf 17114800375) (lf 12080930868))) (node (node (node (lf 1384585) (lf 16913301604) (lf 1384585) (lf 1384585)) (lf 62125695639569) (lf 16174948559) (lf 3440927)) (node (lf 828750302433935496) (lf 106115288719529) (lf 14765654176) (lf 3539285)) (node (lf 12953329821) (lf 69823216705567) (lf 139104127590573) (lf 86871082516496)) (node (lf 6789194545579406164104) (lf 113263053914246) (lf 8523833435) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1695939) (lf 14093889002893577404478)) (node (lf 82209907429036952849055752) (lf 3557187603) (lf 22952001606) (lf 3309867)) (node (lf 33537051025429) (lf 4228341787) (lf 1612349146718289958) (lf 3539301)) (node (lf 55528894341157) (lf 140200551768223) (lf 111225898279995991999184976) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 16912924726) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 15906480325) (lf 3187075)) (node (lf 1220629) (lf 11363464594523139899412) (lf 139103053766813) (lf 3522871)) (node (lf 52231030448159) (lf 106115557187765) (lf 16175145189) (lf 3457393)) (node (lf 30239724216359) (lf 106115691421873) (lf 1007667) (lf 10603749406))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 16040714439) (lf 3457297)) (node (lf 10671546503) (lf 105015642841239) (lf 17114587295) (lf 3195211)) (node (lf 1297054836638056464) (lf 9298010295745849426076) (lf 1925347) (lf 3277179)) (node (lf 26940786663433) (lf 1859779) (lf 206716776947816) (lf 12886237248))) (node (node (node (lf 112710479093893) (lf 16643981419) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849705) (lf 14027432081) (lf 3178789)) (node (lf 101165808402568) (lf 136901614297257) (lf 55531981545509) (lf 3473751)) (node (lf 12953329809) (lf 96114251527134608856825886) (lf 8523751535) (lf 98965710602256)) (node (lf 8560118009301034123400) (lf 114362498449544) (lf 17114833147) (lf 17046986878))))) (node (node (node (node (node (lf 155653) (lf 13087604776) (lf 155653) (lf 155653)) (lf 876603) (lf 647245) (lf 139104127525053)) (node (node (lf 87420906365063) (lf 17047576702) (lf 87420906365063) (lf 87420906365063)) (lf 106114751766673) (lf 16174948497) (lf 3326245)) (node (lf 50029859676187) (lf 12416622761) (lf 130307766132901) (lf 3277149)) (node (lf 811043) (lf 106115691372703) (lf 8523735087) (lf 125353990062096))) (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 5436448837) (lf 1148555360443678942)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 14967087323) (lf 3375413)) (node (lf 51131384569877) (lf 12819325083) (lf 7584161893) (lf 3506535)) (node (lf 95119098552453) (lf 1581121) (lf 132507192107217) (lf 15771861020))) (node (node (node (lf 4764803079) (lf 12885778496) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 5436465223) (lf 3293443)) (node (lf 3557007381) (lf 846777897163571348) (lf 1826911) (lf 3375425)) (node (lf 105014166282395) (lf 106115557138605) (lf 136905372803241) (lf 3539315)) (node (lf 3691372583) (lf 869299194305118368) (lf 2023635) (lf 131951999451166))) (node (node (node (lf 1122439) (lf 2064579) (lf 1122439) (lf 1122439)) (lf 62126769446959) (lf 8781650092566125265038) (lf 3522835)) (node (lf 10805764233) (lf 9076653869361651925142) (lf 14966988961) (lf 3178833)) (node (lf 10805829789) (lf 35738356211743) (lf 13429734148749316948012) (lf 3383707)) (node (lf 10920940892388331913224) (lf 15369609413) (lf 136905775456441) (lf 15302156388)))) (node (node (node (node (lf 286727) (lf 131952670539816) (lf 286727) (lf 286727)) (lf 1925293) (lf 745551) (lf 1139548160517701820)) (node (node (lf 927828394321764486) (lf 16913465464) (lf 927828394321764486) (lf 927828394321764486)) (lf 7084346957107568115856) (lf 186923151294484) (lf 3375401)) (node (lf 102814874558611) (lf 136902151184553) (lf 1044961022799544484) (lf 3277151)) (node (lf 1859747) (lf 140200686117023) (lf 132507191861423) (lf 16912613392))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (lf 12684992677) (lf 7315497029) (lf 1148553160883421374)) (node (lf 1234013787435204627) (lf 6863008549520194945170) (lf 9224371956933029675162) (lf 3506485)) (node (lf 85837127663781805736230924) (lf 35738222026805) (lf 7584161833) (lf 3309933)) (node (lf 125905424130181) (lf 70922862469153) (lf 1085498367919587536) (lf 139648446742556))) (node (node (node (lf 13355786375) (lf 16913006656) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 7449731143) (lf 3449251)) (node (lf 12147925139) (lf 1499191) (lf 6375989279) (lf 3522881)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 1925227) (lf 3424633)) (node (lf 100617059377319) (lf 1597507) (lf 1859795) (lf 11274616867))) (node (node (node (lf 1122437) (lf 15772450916) (lf 1122437) (lf 1122437)) (lf 62126769446957) (lf 1712335) (lf 3440925)) (node (lf 12416458901) (lf 101717107974313) (lf 14899970208) (lf 3424597)) (node (lf 12953329823) (lf 69823350956063) (lf 139104396091597) (lf 3506559)) (node (lf 128104984289447) (lf 647239) (lf 136905708339384) (lf 16107044899)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 1695949) (lf 69827243532351)) (node (lf 26940249612297) (lf 1466419) (lf 22952001606) (lf 3162411)) (node (lf 981886983818403986) (lf 4228358203) (lf 6644359207) (lf 3375461)) (node (lf 29139809902597) (lf 105015642808479) (lf 1974385) (lf 10940022812))) (node (node (node (lf 11074084997) (lf 15772074038) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 14832771277) (lf 70927023743041)) (node (lf 14161207443) (lf 1387141674136125476) (lf 1567303803656044572) (lf 3424567)) (node (lf 8117414155484147122316) (lf 35738221977629) (lf 66527500738601) (lf 3375473)) (node (lf 8412490009117514285188) (lf 96718788228421268288176160) (lf 1085498367650955440) (lf 98966650126366))) (node (node (node (lf 13355901063) (lf 876611) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 14966989007) (lf 3178761)) (node (lf 810733704834072708) (lf 170428463505446) (lf 14967070879) (lf 3260741)) (node (lf 35736342749213) (lf 139100905906333) (lf 1007723) (lf 3539321)) (node (lf 783718705347707014) (lf 1614019) (lf 16712130743) (lf 12214255651))) (node (node (node (lf 15944059559941) (lf 139653278580836) (lf 15944059559941) (lf 15944059559941)) (lf 62126769446929) (lf 14027448465) (lf 3490079)) (node (lf 87970997764232) (lf 12953526455) (lf 827491) (lf 3359063)) (node (lf 12953329809) (lf 69823216672815) (lf 139104127393965) (lf 9663963152)) (node (lf 8560118009301034123428) (lf 14027366537) (lf 8523833403) (lf 2064419)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 1794255) (lf 14093889002893577273406)) (node (lf 114908697059465) (lf 3959873587) (lf 6376104027) (lf 3326251)) (node (lf 51131384569883) (lf 8254906427) (lf 1612345847780524070) (lf 3359079)) (node (lf 55528894275589) (lf 7084410014100092207262) (lf 111225898279995991999184944) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 15906611405) (lf 3195139)) (node (lf 29139004465171) (lf 1387141674136010772) (lf 16980353229) (lf 3162431)) (node (lf 52231030431759) (lf 106115557187741) (lf 132506789388457) (lf 3482023)) (node (lf 3154452519) (lf 106115557171377) (lf 811059) (lf 13087522846))) (node (node (node (lf 1188959098322862084) (lf 16107724912) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737416622121) (lf 13893165199) (lf 3522833)) (node (lf 12282224791) (lf 105015642742935) (lf 140202699612319) (lf 3244363)) (node (lf 1297071879269629980) (lf 1564735) (lf 2056427) (lf 3309947)) (node (lf 57727649128487) (lf 1613893) (lf 206716776947816) (lf 548899))) (node (node (node (lf 17043571204103) (lf 16644923512) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783057) (lf 16174948557) (lf 3195173)) (node (lf 101165808386184) (lf 16711622839) (lf 13134568226422340206660) (lf 3490135)) (node (lf 1335331) (lf 106115691405495) (lf 7584210991) (lf 100065222246416)) (node (lf 8560118009301034107016) (lf 1044949476048404616) (lf 16980599003) (lf 98967321215016))))) (node (node (node (node (node (lf 286725) (lf 125355600674856) (lf 286725) (lf 286725)) (lf 10994736881380318609442) (lf 745549) (lf 139105000063196)) (node (node (lf 96217938927759) (lf 136355548954736) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 119860928987282) (lf 3227943)) (node (lf 10404369013426501156891) (lf 136901614280873) (lf 130307497435301) (lf 3293533)) (node (lf 1351843) (lf 140200686117047) (lf 110621361578709332567638062) (lf 15771762704))) (node (node (node (lf 4630585349) (lf 16912908340) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 6241787981) (lf 1148555360443678910)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 14832853147) (lf 3391797)) (node (lf 85835946946058649289785356) (lf 12550824091) (lf 8121032805) (lf 3539303)) (node (lf 125905692598437) (lf 70922862583869) (lf 132507192107185) (lf 131951865233436))) (node (node (node (lf 4765048839) (lf 15772155968) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 6376005711) (lf 3326211)) (node (lf 3556941829) (lf 828761849185206420) (lf 8523604059) (lf 3408193)) (node (lf 87421577519247) (lf 106115557138589) (lf 16175145129) (lf 3252619)) (node (lf 3154436103) (lf 869299194305052832) (lf 2023603) (lf 136350046027806))) (node (node (node (lf 11342520455) (lf 17046683715) (lf 11342520455) (lf 11342520455)) (lf 35737416605737) (lf 1712209) (lf 3178773)) (node (lf 12416458903) (lf 9076626847213796245654) (lf 14832771233) (lf 3211601)) (node (lf 10805829777) (lf 69823350956087) (lf 13429720636300764741676) (lf 3408255)) (node (lf 97318121824421) (lf 15369543813) (lf 16712122600) (lf 1925155)))) (node (node (node (node (lf 9518817198302440767492) (lf 136350717116456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 745539) (lf 139104060407996)) (node (node (lf 927837190414786694) (lf 139654620758136) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827497320616) (lf 22817767444) (lf 3408169)) (node (lf 837756402579759250) (lf 16711688377) (lf 1062975421309026468) (lf 3318163)) (node (lf 1351717) (lf 105015911309471) (lf 140203773255855) (lf 139647641436176))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 5167947789) (lf 9408965512754617893054)) (node (lf 10134659219) (lf 1482805) (lf 1810525) (lf 3522869)) (node (lf 88521223397525) (lf 35738222026781) (lf 8121032745) (lf 3162479)) (node (lf 125906229502117) (lf 11806208975238779502624) (lf 1085498367919587504) (lf 10603487262))) (node (node (node (lf 10134610055) (lf 139650862661696) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 7449862223) (lf 3514795)) (node (lf 10537312389) (lf 1396149973036711974) (lf 8523603999) (lf 3547567)) (node (lf 8191210140627843104910) (lf 139101174472861) (lf 893035) (lf 3449251)) (node (lf 96218610196615) (lf 565315) (lf 1859763) (lf 11275624488))) (node (node (node (lf 11342585993) (lf 131956697071716) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 16174948559) (lf 3490077)) (node (lf 12416360585) (lf 12416639157) (lf 122060556337312) (lf 3473749)) (node (lf 12953329821) (lf 34638576148511) (lf 139104396091565) (lf 3539327)) (node (lf 128104984289445) (lf 581639) (lf 16712007864) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 1794253) (lf 69826438225983)) (node (lf 82209907429028706310520840) (lf 3691421747) (lf 2801758) (lf 3244331)) (node (lf 981886983952621714) (lf 4094124083) (lf 7449665575) (lf 3391845)) (node (lf 55528894308389) (lf 140200551833775) (lf 70926084202605) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 15906513101) (lf 70926621089857)) (node (lf 12013756563) (lf 1387141674136125460) (lf 16980353243) (lf 3473719)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 66528037642281) (lf 3408241)) (node (lf 8412526040113556504708) (lf 11806492703664705503264) (lf 1085497268139327664) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 1925187) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 16040730831) (lf 3227913)) (node (lf 10671546515) (lf 1396149973036711974) (lf 17114587343) (lf 3342661)) (node (lf 35736342749201) (lf 7084401006900703232156) (lf 1941739) (lf 3187075)) (node (lf 1384489) (lf 1630403) (lf 17114783927) (lf 12215148598))) (node (node (node (lf 42333143965709) (lf 16107044971) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783081) (lf 1712333) (lf 3522847)) (node (lf 101165808402580) (lf 136902151184567) (lf 1876069) (lf 3408215)) (node (lf 1319057) (lf 69823216672799) (lf 8855504637150434525356) (lf 10939924496)) (node (lf 8560081976655523119240) (lf 15638077577) (lf 8255135803) (lf 2064547)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 1925339) (lf 14093889002892771967038)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 8255152219) (lf 3359023)) (node (lf 33537319477269) (lf 3959840795) (lf 1612349146718060582) (lf 3408231)) (node (lf 88255274378863047984037892) (lf 9371810785588751548590) (lf 111225344864161882050265136) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 14832738445) (lf 3227907)) (node (lf 1946329107) (lf 103916265447589) (lf 14832738461) (lf 3244351)) (node (lf 10551816850933027127310) (lf 139101174472891) (lf 16712016101) (lf 3539313)) (node (lf 30239321546759) (lf 106115557171361) (lf 203417839222834) (lf 125354929586206))) (node (node (node (lf 9731907719) (lf 16643981379) (lf 9731907719) (lf 9731907719)) (lf 26941189333009) (lf 16040845519) (lf 3358995)) (node (lf 12282159239) (lf 135801968320663) (lf 140202699514015) (lf 3260747)) (node (lf 10805829789) (lf 35738356244535) (lf 1941613) (lf 3342715)) (node (lf 10920940892388331929636) (lf 6778626117) (lf 25233981561) (lf 1597475))) (node (node (node (lf 25840603766799) (lf 2064491) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607919) (lf 1974481) (lf 3227941)) (node (lf 1269787) (lf 106115288703145) (lf 13134568226422340206628) (lf 3539287)) (node (lf 303139) (lf 106115691405471) (lf 69826572574799) (lf 105562780467216)) (node (lf 385059) (lf 127556637982856) (lf 16980598971) (lf 100066832859176))))) (node (node (node (node (node (lf 548869) (lf 11275165736) (lf 548869) (lf 548869)) (lf 1433773) (lf 876621) (lf 139105000063164)) (node (node (lf 113810124972175) (lf 16913399920) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607913) (lf 6241689621) (lf 3260711)) (node (lf 87421711769747) (lf 16711622837) (lf 1062977070778040516) (lf 3342685)) (node (lf 1368227) (lf 106115691307167) (lf 140203907735759) (lf 131951059927056))) (node (node (node (lf 4630618117) (lf 139650057355316) (lf 4630618117) (lf 4630618117)) (lf 12685025453) (lf 7315529805) (lf 1148555360443547838)) (node (lf 1204243) (lf 12550856883) (lf 14967070875) (lf 3424565)) (node (lf 85837127663781805736280084) (lf 16845856923) (lf 7047258153) (lf 3178861)) (node (lf 99517145063557) (lf 35738356162593) (lf 132507057856721) (lf 136349911810076))) (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 7449747535) (lf 3350935)) (node (lf 10182836931262867980292) (lf 846776247694688404) (lf 6376087583) (lf 3440961)) (node (lf 122606218076311) (lf 139101174472885) (lf 16712016041) (lf 3375481)) (node (lf 3691307015) (lf 869299194036617376) (lf 2056419) (lf 16912728094))) (node (node (node (lf 9731907717) (lf 17047249022) (lf 9731907717) (lf 9731907717)) (lf 26941055115281) (lf 1513271052884099148) (lf 3227925)) (node (lf 12416376969) (lf 9076653869361651826838) (lf 14899970256) (lf 3375445)) (node (lf 12953329823) (lf 35738356146207) (lf 139104396091621) (lf 3441023)) (node (lf 101716705222823) (lf 1026932878448541828) (lf 136905708339384) (lf 1335403)))) (node (node (node (node (lf 1106053) (lf 16912810024) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 876635) (lf 2089087)) (node (node (lf 927837191354318991) (lf 17047715966) (lf 927837191354318991) (lf 927837191354318991)) (lf 8855234388183685070992) (lf 22817570836) (lf 3457321)) (node (lf 981871590655615122) (lf 16711622825) (lf 1062977070777794724) (lf 3342687)) (node (lf 29140078370853) (lf 140200551866551) (lf 1080995317913600174) (lf 86871887822876))) (node (node (node (lf 9463472261) (lf 125356540198966) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 7315628109) (lf 70927023808625)) (node (lf 10403094675) (lf 33538661834789) (lf 6241869853) (lf 3359031)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 66528037642341) (lf 3260783)) (node (lf 125906229436549) (lf 11806492703664705601584) (lf 8892402629997261095088) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 15301640259) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 7449731087) (lf 3547567)) (node (lf 12147990677) (lf 170428463505458) (lf 12913288357382577569822) (lf 3178821)) (node (lf 8191210140627843072142) (lf 139100905971885) (lf 909419) (lf 3473785)) (node (lf 100616656707719) (lf 581699) (lf 1126035161941164210) (lf 12080021539))) (node (node (node (lf 1187977) (lf 136354743648356) (lf 1187977) (lf 1187977)) (lf 62126769446953) (lf 14027448465) (lf 3522845)) (node (lf 12416458889) (lf 136901614297269) (lf 14899871904) (lf 3490133)) (node (lf 1319069) (lf 69823216705591) (lf 139104127590605) (lf 85771570872336)) (node (lf 128105521225897) (lf 13893165191) (lf 2056315) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 1925325) (lf 14093889002893577404510)) (node (lf 82209907429036952849072140) (lf 3959857203) (lf 2801734) (lf 3260715)) (node (lf 1286173) (lf 4228341811) (lf 1612349146718289990) (lf 3457381)) (node (lf 55528088969221) (lf 140200551833759) (lf 62129856946225) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 14832738501) (lf 3162371)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 14832853149) (lf 3506487)) (node (lf 1302559) (lf 33538661785629) (lf 136905372803301) (lf 3441009)) (node (lf 1368103) (lf 11806492703664571285536) (lf 1007715) (lf 105563719991326))) (node (node (node (lf 7305658333200028598407) (lf 1925315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 14966972615) (lf 3326223)) (node (lf 12282159251) (lf 105015777091763) (lf 14966972575) (lf 3162443)) (node (lf 35736342732817) (lf 9298023808194401632412) (lf 1958123) (lf 3219847)) (node (lf 26940786663461) (lf 1728707) (lf 2039929) (lf 12885426211))) (node (node (node (lf 86321394720901) (lf 16108052592) (lf 86321394720901) (lf 86321394720901)) (lf 97318524493969) (lf 16174948557) (lf 3326241)) (node (lf 101165137297544) (lf 12416639145) (lf 59930162520133) (lf 3424599)) (node (lf 1581217) (lf 96111964126363120197550110) (lf 1957999) (lf 92368640737296)) (node (lf 8560118005452542083208) (lf 127557309087940) (lf 13946306040904549089338) (lf 17046683683)))) (node (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 1053962173398220994) (lf 14093884496544365527102)) (node (lf 7674638247921714299016) (lf 92484965266054652776169490) (lf 8255168603) (lf 3277107)) (node (lf 51129505521685) (lf 12819341499) (lf 1612349146315407398) (lf 3424615)) (node (lf 88255274414894044026257412) (lf 9371810785588751483038) (lf 111225898279995991730552880) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 15906480269) (lf 3252619)) (node (lf 3556941843) (lf 103915996881045) (lf 16980353181) (lf 3326271)) (node (lf 10551960982613844549658) (lf 139100906021045) (lf 15638241449) (lf 3359091)) (node (lf 3691323431) (lf 106115557105825) (lf 2056439) (lf 10604077086))) (node (node (node (lf 9731907719) (lf 16644595832) (lf 9731907719) (lf 9731907719)) (lf 62125695688745) (lf 14966972559) (lf 3391763)) (node (lf 819742003734659206) (lf 7010591510958326464662) (lf 1144036915530023070) (lf 3293515)) (node (lf 88521357631633) (lf 69823350956091) (lf 62129722662989) (lf 3416479)) (node (lf 10920940888539839889416) (lf 6778560517) (lf 25233924200) (lf 1335363))) (node (node (node (lf 43432789811215) (lf 2064619) (lf 43432789811215) (lf 43432789811215)) (lf 106114751766697) (lf 1712273) (lf 3260709)) (node (lf 17044376608787) (lf 12953526453) (lf 13134550210374361710628) (lf 3178845)) (node (lf 319523) (lf 140200686117051) (lf 69826572574767) (lf 9664225296)) (node (lf 876591) (lf 127557309087880) (lf 17114816731) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec22fbc5530bed 0x20d2448c15306c6 0x171417348938a52 0xa8417142df85be) (w 0xdfc1c4821685cf 0x1c563af871486ff 0x1d8c37948958e6a 0x22663b186ae912f)) (q (w 0x8141b981b90599 0x18fc33c8695033a 0x3431b863d0c72 0x18cc2bc86189137) (w 0x4b4057810c913b 0x4d41908114825b 0x16e4167489f825e 0x19343b386b70c36))) (q (q (w 0x192e37b86fb0c96 0x228626b84d3083d 0x1812451c295059d 0x1d8c3b048a58bf2) (w 0x22a63258494914f 0x1cc434348ab899a 0x212418787fe8d0f 0x20942b3881a915b)) (q (w 0x5ac3e348af9042 0x5a407c48b19096 0xc0c17f87fe9167 0xdf41c38216916b) (w 0xe1e279851686fb 0x17b245bc5f90c11 0x1d8c37348b98a8e 0x181c44748bb8de6)))) (q (q (q (w 0x22f62f485bf0ba2 0x22fe353874d0cd5 0x22b2460c75f0d89 0x150444448c3861a) (w 0x23162f485ed0ba2 0x22b446183091019 0x230e23e84e6915b 0x123a463c347116d)) (q (w 0x232e24988c99176 0x1cfe328873f0b79 0x233618183071019 0x1822467c6310c35) (w 0x1a9a468c5f9069e 0x5a43db46a78e9a 0x1be2469c0f902ee 0x1a8a46ac7210e76))) (q (q (w 0xe5c17148d79132 0x1d7c37448d98baa 0x1ffc17b882891b7 0xbcc18487fc91bb) (w 0x230435248dd91ba 0x19ac3a686ea9183 0x208a335c12b0922 0x1bae46687fb061e)) (q (w 0x85a46fc5f90c0d 0x6140d081a910d6 0x238e1b2861a91c3 0x1b0a472c3051171) (w 0x226436148e78ec6 0x1b1c35382ba91d3 0x15042f646a7875a 0x23b613f821691d7))))) (q (q (q (q (w 0x23be3cd83090f29 0x522478c2870791 0x1abc166415d82ba 0x23d623e84f091e7) (w 0x1cca47bc295056d 0x174c2f547338ec6 0x23e62b3860c8bd7 0x1fea326c64d0cd9)) (q (w 0x19b645a88150612 0x104434c870d0dbd 0x162410b48b5840a 0x23f62e985e891f7) (w 0x23fe2b385890b59 0x1822480c3470c11 0x191c34d49038652 0x1d7c3a4469b840a))) (q (q (w 0x175417149058d4a 0x24260e782de920f 0x13fa485c1cf00ad 0xd44304490d8b76) (w 0x24462fe8216921f 0x244e3fd82f71025 0x244c18182ed0ff9 0x1e5417b87989227)) (q (w 0xff421883fe922b 0x24661128216922f 0x7a352c75f0d49 0x20c242fc7f110be) (w 0x20da48dc80705ee 0x1aaa48ec2f7061e 0xadc48fc6ef0e22 0x1c5c39d86ec9243)))) (q (q (q (w 0x249627f848f1247 0x85a493c3510585 0x239c3b0438f871e 0x1bbe38886ee9253) (w 0x7da495c1771029 0x1832496c185030e 0x1d343a5492f8aba 0x176c363c6c70e97)) (q (w 0x1d22499c3b51263 0x24de247893591b6 0x8a410b49398bba 0x24f63b1871a9277) (w 0x81249fc5d505c9 0x17442f446998d32 0x5a426c84ee9283 0x1cce39987609287))) (q (q (w 0x243a3b0c4a509d5 0x11642c84945897e 0x128c21b841e928f 0x252627784f108ae) (w 0x252e2b682810b69 0x253632886f30929 0x1eee3d787bb003d 0x7a493c2a1124d)) (q (w 0x219c41d80dd01ae 0x5b41a683c8929f 0x254e03780f292a3 0x255617d83071025) (w 0x3ea4abc3650599 0x193c37e4959819a 0x7724adc6b90932 0x1d3437b495d831a)))))) (q (q (q (q (q (w 0x188a4afc7670def 0x1d3435949618bf2 0x1d1431e46b38ece 0x85a4b1c00d0d2a) (w 0x1b6a4b2c33f069e 0xa8416249678e8a 0x25ae14a82cc92d3 0x25b61a08353042d)) (q (w 0x19124b7c19509fd 0x1ba424446458c8e 0x8ac10b46478c92 0xb9c16282c3071a) (w 0xf6c28346498542 0x1c4437d46e98912 0x7724b9c6b712e3 0x25de2988975832a))) (q (q (w 0x25aa153c2a7042d 0xdec1e1497986ca 0x25f6300821692f7 0xdf24bfc97305a1) (w 0x5841e483c70692 0x18fc31e800c9303 0x18fe32888f28c7b 0x194612582450781)) (q (w 0x1a42479c2a10581 0x193c35c46918c9e 0x1ab632786ac8d73 0x8124b1c9630409) (w 0x1b6c20846958d2a 0x260e19c82168db7 0x25da39cc73b0e71 0x193c39e497784de)))) (q (q (q (w 0xb0a327c6cb0b42 0x2d415549858456 0x238e2dc88e28557 0x186a4c3c5710a11) (w 0x18dc00649898b72 0x1cec34746378c72 0x1a3e4bf84968c73 0x25f24c5c3850c49)) (q (w 0x42420f497d8ab6 0x263e1b182d2931b 0x1bca4c8c5f90c49 0x42c1cf46f391ce) (w 0x1d8c345410b820e 0x22aa357c6af11cf 0x424098499386ea 0x265e1b1896a932b))) (q (q (w 0x3ea4ccc24d0119 0x9cc1d9499b80e2 0xb544b98496933b 0x260e1a1898292e7) (w 0x166a059c0b30909 0x235c15a499f8e66 0x52c22d898c9343 0x116e1ea88a1029e)) (q (w 0x186a450c69103b9 0x13f24c6c4cd06d6 0x187a4d1c2b70b76 0x173a4d2c5170b6e) (w 0x10742ac88570166 0x140c16040b38ab6 0x17a42df85c50c0e 0x15c41bf45038bda))))) (q (q (q (q (w 0x17e41a386070786 0x172411282c0934f 0x185a4d4c2290c0e 0x40c45a49ab8af2) (w 0x1ccc2cf41018202 0x1cce23e85488207 0x187a4d6c74d0ecd 0xb224d7c49512be)) (q (w 0x22324d8c3c9044a 0x22ec24649b3899a 0x21fc4c149b5892a 0xd2410b49b7868e) (w 0x1364313433b8676 0x26ee29e88409373 0x82415181b30581 0x14c02a82e4937b))) (q (q (w 0x16042c188b480ab 0x26fe45d84968b07 0x34407d80330589 0x187c2dc82d49383) (w 0x1d3439d87670d6a 0x26ea3a6c71f0e42 0x15e43a6851909e6 0xdd42668541108e)) (q (w 0x22542cd49bb8a42 0x1c44391851a912b 0xcea37dc6fb0b76 0x270e1e383c90702) (w 0x9f410b833b12f5 0x25ca4e2c9c3050a 0x13c237dc4970df6 0x14624b9c4bb08ea)))) (q (q (q (w 0x150443b474d8e9a 0x272649184fa938f 0x1c7a4e5c55d0c0d 0x1cec390471f935a) (w 0x1c6e473871a8e43 0x402473c06b12b1 0x22ec244407d80fa 0x223c26687c692b3)) (q (w 0x273648f8490935b 0x3d238bc73b0e2d 0xf1a4e7c0f90062 0x21412b49d1848a) (w 0x18242e482c2810b 0x122424784ad0172 0x17244e5850084af 0x272e16482c3031a))) (q (q (w 0x85a4e9c2290791 0xf241bd8381050a 0x225c3a349d58786 0x17644ecc49513af) (w 0x27761bd821693b7 0xb824afc95f0929 0x12324efc5d5070a 0x181a49ac5d9126a)) (q (w 0x181c43f49e18ace 0x2466123891893c7 0xf2416182c90546 0x279e26689da93cb) (w 0xb124f4c5cd0581 0x92431249eb8b9a 0x16ca4f6c37f078e 0x324f7c53908fa))))))) (q (q (q (q (q (q (w 0x9f44c146458c8a 0xe044e882e093e3 0x36c4f387c093a3 0x36c4d689da93cf) (w 0xf1c1c0898293e7 0xc7c1cf49838792 0xe3e1ca838e873f 0xb820d7c1af0589)) (q (w 0xe5431289f5849e 0xb924fbc5d50bf2 0x27e615082e70496 0xecc4fdc9290c39) (w 0x85a4fec6330af2 0x16fc2fe89ff93f2 0x280e27985189403 0xe7e17389f9073d))) (q (q (w 0x37a4c2c9850589 0x15d206fc011001e 0x1824281822f0976 0x171416085bf0c0e) (w 0xdac4fe45038bd2 0x1b3436549fd899a 0x53a502c3b30d97 0x281e1c982df049a)) (q (w 0xb9a504c24505bd 0xdc09a4a0b871e 0x283e279851a941b 0x2632508c15313f9) (w 0xe7a4afc4cd12be 0xa8416189f90c92 0x19262ea8a0a873f 0x282e1c285d505cd)))) (q (q (q (w 0x284e15089f712c9 0x28563c58271110d 0x285e0b5837d078d 0x13aa50cc71f0c39) (w 0xcf410b4a1b8986 0x83c1ac4a1d8696 0x9244c84359840e 0x28241e34a1f943a)) (q (w 0xe0c16f4a098702 0x19d636686749443 0xed2511c4ad1435 0x25f2512c5dd0d8e) (w 0x289e31586270b12 0xf8420889670da1 0x18c431a88888da3 0x28a631a888692cf))) (q (q (w 0x28ae15080db11b1 0x260e4c189f113a9 0x27c630285c70a19 0x25f410b83910c4d) (w 0x17242aa86068723 0xd1c1e182c313ca 0x18a42df862a93cb 0xdc11681b28c53)) (q (w 0x8b60278998806f 0x164201bc185006d 0xf541f845918aae 0x163e2ab858e87e3) (w 0xf9a1ebc3d70909 0x61c0e943e787a6 0x12162aa857483a7 0x6c20d9c1850365))))) (q (q (q (q (w 0x6140da41b1830a 0x15d62ab8946836b 0x282a155c3250555 0xbb4515462b85d2) (w 0x24660c28918928f 0x158a2b2c54d0ac9 0x5fc0e445638a9a 0xa7e0c0829e8393)) (q (w 0x16121f0c3cd07c1 0x5f40ce45858a9e 0x67e0be819e833b 0x26a24a7c7f9129d) (w 0xf4c4a44999869e 0x116e0b1845a9293 0x160a109c2131379 0x5f444d45838a9e))) (q (q (w 0x190e321800c9137 0x3231dc63b0019 0x1974055400d8c82 0x197632f80aa8c83) (w 0x2aa32fc6610155 0x1a4c10240ab8cc6 0x81634b82048cc3 0xa7a121c69d0485)) (q (w 0x1a8414f46638d3e 0x1a4e36b8410853f 0x104234bc6d90821 0x1b7c208469d8dba) (w 0x104637084108d3f 0x16f2350c7410b79 0x1d642fb45bd8e86 0x1b663ae85f68daf)))) (q (q (q (w 0x19022fbc75b0bed 0x1d8c12146418ec6 0x19763af865c8487 0x1962350c75f0d41) (w 0x1c4433946598e76 0x197e388865e8ce7 0x196a337c6cd0cdd 0x1b34055465b8d9a)) (q (w 0x1aee3aa86ba8157 0x1982366c7550e59 0x1d5434946618eaa 0x19ee3ab867a8d27) (w 0x1a5a31dc7570c75 0x1d1432a46978eae 0x199e3a286668cab 0x1a1233ec7450cf9))) (q (q (w 0x1cc433f46858e8a 0x1b76398872e8cff 0x32369c7310da5 0x1cc4102400d8e62) (w 0x1a76398869c840b 0x190a36fc70d0e09 0x1c3434f46438e1a 0x1afe36086be8d3f)) (q (w 0x1a0a32bc6c10cad 0x1b0433446838d82 0x19de36086768cd3 0x7a360c857003d) (w 0xf4c00f44198832 0x1b863ee801e87a7 0x7a1e5c3cb003d 0xf6400f43d587aa)))))) (q (q (q (q (q (w 0x1c16401801e87b3 0x7a386c851003d 0x218c00f4711907e 0x1cbe433801e8e5b) (w 0x7a398c85b003d 0x206400f473b905a 0x7e3c0801e8e83 0x107a00ec01d083d)) (q (w 0x6c20f4015802a 0x107e3f486c08037 0x1b82155c1890555 0x1f7c1e546c182f6) (w 0xf660c583d88797 0x1c32370c7cd0e09 0x1f6438847058fc6 0x1c463fa872c8e1b))) (q (q (w 0x1cc2396c7f90e5d 0x1f5439d472f8fda 0x1cee3e887408e63 0x287a00fc775003d) (w 0x6544d147418772 0x37406b870c8e87 0x1d5649883b68e8b 0xd8c45188e90759)) (q (w 0x1d660ca85008eaf 0x1d6e0ca890d0565 0x1d76318836b1265 0x258a3afc3330f51) (w 0x64c3b1c299052e 0x6ca3bac2bb056a 0x1e0616289850066 0x1d6e35287150eb5)))) (q (q (q (w 0x5400d801d10bd 0xf9420047dd90f6 0xf4a3f4c53908fa 0x217a401c0dd01ae) (w 0xb3a40cc0dd01ae 0x1ae4167482d86c6 0x134426a801a907f 0x1214119860890a3)) (q (w 0x216e123829090af 0x18044c283570585 0x241415a43578b92 0x241a300c2950bb6) (w 0x1b1c1d84863871e 0x18c41b585dd10cf 0x24361998754920b 0x30c49bc9370bbd))) (q (q (w 0x26a643385da9347 0xffa4dec63106d6 0x2412505c47d0a8a 0x10ac45a49058666) (w 0x13f427f854d043a 0x189c129839a943f 0x1a7a515c5f912c2 0x2082516c4cb098e)) (q (w 0xd8c41d4a2f8af2 0xa544164a3186d6 0x18d413989329467 0x24c649888909267) (w 0xa8451ac1a70589 0x215e42b8604946f 0x28e626a847109cd 0x190614c80ff0c81))))) (q (q (q (q (w 0x1fc09f807d0281 0xccc3ab407d8282 0xa544d088a280ff 0x35c370475786c6) (w 0x1b1c2ee49a181ba 0x37406b873a8d8f 0x1d041c483c69477 0xa0c4ee4741943a)) (q (w 0xa0e1e483c304f6 0x9ec51ec381078d 0xf0a13dc283143a 0xe416042838e82) (w 0x84e10982a30e83 0xf0c4cc8247042e 0x121251fc9e50792 0x1824160843b045e))) (q (q (w 0x29062df85c50c0e 0x2442521c8db091d 0x244630686090452 0x258e0dd81c112c5) (w 0x28fa522c5f90c4d 0x8bc0d94a3f868e 0x172416082c30072 0xb0a523c60d0c12)) (q (w 0x1462109c2a30426 0x29262798579037e 0x166a525c1bf1405 0x772526c54d0a9e) (w 0x1592527c17f02fa 0xb3a528c69f0e56 0x12b44974a53853a 0x20ec1c587b494ab)))) (q (q (q (w 0xe0c1c287c894af 0xba44794a5794ae 0x181c21d848494b3 0x63402c81e294b7) (w 0x297e0df851a94bb 0x5400d801d0e19 0x298e0de82d094c3 0x220c00a801b0e59)) (q (w 0x1dc03380a494cb 0x29a6256848c94cf 0x29ae27985790a2d 0x19c00a846f0149) (w 0xdc430d406780ee 0x60c27e87e086e3 0x15e42cc446f82fa 0x29b633a813e8c37))) (q (q (w 0x8ee11d823d0c31 0x158a537c3cd0911 0x29c62a686930e4e 0xb32539c6930dc5) (w 0x8742b14a7586de 0x29d614d8a7494ef 0x29e615082e90585 0x2912042c3930109)) (q (w 0x154427e4a7b872e 0x155c127896494fb 0x5f40ef4a7f830e 0x8e45014a8182fe) (w 0x1c5c3a7423d847a 0x13cc2ef84fd1507 0x11242268516950b 0xd1c1a287a8950f)))))))) (q (q (q (q (q (q (q (w 0x29e61a38a789513 0x23ca545c35b0599 0x1402546c2e9068e 0x1862280c429085e) (w 0x1724304437786ee 0x17cc4674a8f858e 0x231c44048cf86be 0x13ea548c87d1086)) (q (w 0xcb40924a93885e 0x29f62a68a7c952b 0x6ca1e9c03d07a5 0xa40ef4a978ada) (w 0x7400d87049533 0x1fd44db4705802a 0x6141e949b7868e 0x29864228a6087a7))) (q (q (w 0x13ea54dc4230c8d 0x186254ec54d0aa2 0x161c4b04a9f8be6 0x177c390874e9543) (w 0xd3c2b688de9547 0x96c1328698954b 0xba41c083c084b7 0x2a941c78626954f)) (q (w 0x27ec1da4aa98bf2 0x229c47182ce93f7 0x112c28d48e39132 0x6fc27985271496) (w 0x11b423b87dc9557 0x2abe2fe8606955b 0x1cc2558c01b07a5 0x1ae43924ab38036)))) (q (q (q (w 0x18fe31f868a956b 0x299255bc351151d 0x85a532c883003a 0xb0213ec28504fa) (w 0xdfa142c189030a 0xd141424ab9954a 0x6c39743458f26 0xb3a55dc877003a)) (q (w 0xff255ec6c31132 0x238a48bc91707ce 0xd41fb48e386ca 0x1d041614abf87fe) (w 0x2b06129858e8e83 0xfe2561cab505a5 0xe643124ac587ce 0x17442f24ac78b12))) (q (q (w 0x1d0454b82c09593 0x2a5e2df85c50c0e 0x2b2e1b081c30599 0x111e22384430a2d) (w 0x29404180770e19 0x6341624acd8146 0x28c01780a0959f 0x2b463a485dc8143)) (q (w 0x15dc28c4ad391b6 0x2b5e23584ee95ab 0x9440464ad989ae 0x106c269814b0292) (w 0x2b76350876495b7 0x2b7e2e8858f0c49 0x3ea570c45707e1 0x26c2571c06b01a2))))) (q (q (q (q (w 0x26424d8c37f0686 0x13843044ae58baa 0x2ba62b3860495cf 0xe0c5048a1d0785) (w 0x17541414aeb81b6 0x9f451e4283870a 0x2bb64ea833d143a 0x3da577c4ad09d5)) (q (w 0x237a578c2e50092 0x162450e83c10b4a 0x253437345a59322 0xd244f6833a95e7) (w 0x59406c80f88693 0x15e430e49ed80ba 0x2b8c06a86e095eb 0x2a5e54b8a4095ef))) (q (q (w 0x11e07a804701f5 0xf8257cc9eb0a15 0x74a57dc6370d9e 0x1d1c2ec4afd849a) (w 0x94e12989f495ff 0x74a4facab90b49 0x235428b405180a2 0x2ae62e88a4491ab)) (q (w 0x18a4313825312f9 0x231c4074253871e 0x2c0e44b84969603 0x27fa582c2490c51) (w 0x18342df85fd045e 0x24624ffc8f30c12 0x16d2583c8f306f6 0x46c09f4b0988fa)))) (q (q (q (w 0x2c3648883c89617 0x261213dc17904f5 0x148c27e4b0f8172 0x11f42774b1189e6) (w 0x2c5624d848c9627 0x2c5e0bf81810599 0x125c4ebc9d70bb9 0x125a58dc3cf1633)) (q (w 0x2a9c4ee48c99192 0xbf447849dd8782 0xf0c191891891e3 0x22643a34b1d8792) (w 0x13aa58fc2cf0bba 0x4243dc4b2182ee 0x11942764b238f3a 0x13343258498964b))) (q (q (w 0x1dfc136807e8c97 0x5bc0ba87b90f3a 0x205c400815102d2 0xc1c18784eb107a) (w 0x129425385e9061a 0x5a42754b279056 0x2cae1e784969653 0x2cb625284a71651)) (q (w 0x19d409f815109d5 0x1ee426684990dfa 0x129c07e83cf165a 0x20f2596c365094a) (w 0x17444328b2d1642 0x1294253882b164e 0x2cb648f82b4964f 0x53a597c5890c51)))))) (q (q (q (q (q (w 0x2c0a598c62904aa 0x12945904b03879e 0x1d1c2ef4b33894e 0x1b9a59bc897166b) (w 0x2cee2478b399606 0x14942ef8a8309f5 0x159c42783d1079a 0x12a4541c6050aba)) (q (w 0x133c2494b3d894a 0xd8c135869b0e1e 0xedc1b0836506ba 0x10241e783290762) (w 0x182420688530fb6 0x1d4c3a386cb112e 0x18d425284a90bba 0x10264308b3d10b2))) (q (q (w 0x2c6a34dcb030e8d 0x55c59147db8c6a 0x120c2764b0382aa 0x1dfc3ed88591647) (w 0x129c20481511606 0x2c9c42e882b094a 0x13fa204cb33107a 0x6a41644b038a66)) (q (w 0x29b437e4b278606 0x227e03c889e94db 0x21541e5810f002a 0x2cf623584e89667) (w 0x1262325c3cf0c95 0x2182536c3cf14da 0x29b42668865116e 0x4443dc832106c6)))) (q (q (q (w 0x3f40a8816f02d2 0x11ec00e8b32967f 0x13ac2788a3909b2 0x18d4432885910aa) (w 0x123c2ee80b90c62 0x1bd444b88db0e8e 0x10241e68b3f1656 0x18a251cc82b107a)) (q (w 0x74191858709aa 0x11f44a1810f0222 0x218442c84bf0976 0x2154318863510ca) (w 0x2cac45d8a6e9667 0x7400a83ca9177 0x21825a0c471167f 0xf343234b43897e))) (q (q (w 0x28e45998ad1095a 0x22ea51cc409107a 0x30c15a48bb895a 0x2d1625d886095a3) (w 0x2d1e0b68167021d 0xf441e681951605 0x2d2611781b09607 0x3ea5a5c34d0c19)) (q (w 0x2c41e58b4700d6 0xf3c52f4b4781ea 0x11f442c4a5f87a2 0x2d1c18488010a6a) (w 0x2d025a3c17709e2 0x2e44654b4188f6 0x5dc2758b470986 0x1a6c2ef83cd079e))))) (q (q (q (q (w 0x28e645d8a390812 0x125a58ecb1d0591 0x1d242ef4b47966e 0x232605c88c8969b) (w 0x15c42fc834b0c0d 0x2d462fc8944969f 0x25ba5a9c83f0df9 0x1c624b7c3d1079a)) (q (w 0xbc0794b559142 0x2b1a017c0cd026a 0x25cc00a4b578bf2 0x58c25f8b2909ae) (w 0x215419081150226 0x2e450682c696b3 0xb3c14a848f102e 0x1bf437a86b911b6))) (q (q (w 0xd9408a81631656 0x22dc30488650bfa 0x28365ac83cd097e 0x545adc16915b1) (w 0x43c19386090976 0x21545ac8a0d0226 0x20f41e584091056 0x44c2e48944941b)) (q (w 0x102450682ab064a 0x283618087408557 0x26041e182471221 0x18242fe811502c2) (w 0xd3442a87df097e 0x21741558409061a 0x11cc27741619472 0x30c59c84909303)))) (q (q (q (w 0x205c256879d079a 0xc841938a0d0c12 0xaac0b08113064a 0x28e442e84090796) (w 0xaae0bb83c282c3 0x3d2192c323061a 0x24ea506c30d02ee 0x1f7c1e183c9048e)) (q (w 0x59c088493b90aa 0xc94186893b02da 0x12ec30443258c0e 0x254e0b289529673) (w 0x26025acc3070585 0x55c3dc877f09ae 0x49a4c0c15102a6 0xccc06182b5117e))) (q (q (w 0x26045ac8817052a 0x3f425684bf0f3a 0x7430480af016a 0x2154192883d1672) (w 0x1cfc35182b4864b 0xa5419980c3117f 0x2d6440b498187a2 0x120c2784b399302)) (q (w 0x55442c877f16b3 0x192c536863302a2 0x41c25f87b9099a 0x2d407e8b390f3a) (w 0x2d64328365015e 0x2d441e80b11419 0xc9405785ef0bf2 0x4440b380f4816b))))))) (q (q (q (q (q (q (w 0xc96190834d061a 0x5960b2806d01e1 0x2bc325c16901e9 0x12b4248477f8162) (w 0x17bc35586050dde 0xf340618981056a 0xc1c40b82950652 0x30c4e682b48923)) (q (w 0x8cc2484981879a 0x1e743bf830706aa 0x124641e8321020e 0x1dfe35b89711655) (w 0xd4440b8295105a 0xc8424887b90222 0x2c40578325107a 0xf3459d40af816a))) (q (q (w 0x20ac05781608163 0x2be51c885d0812 0x2d0205acac910c9 0xc342f6411190aa) (w 0xc964ad88a282c3 0xf3c26c87b906c6 0x1c7c28b44098986 0xf441e78579113a)) (q (w 0xdd42668a6c8923 0x15e446a8b2a8e3f 0x126246ac3d1079e 0x2bc430495b879e) (w 0x12462958490815f 0x13aa4e6c5670a11 0xd8c41e4a0d82de 0x28e60a8817114da)))) (q (q (q (w 0x29b61b18155027d 0x1422595c16309d5 0xc1c2f642bd857a 0x2d0626184e69673) (w 0x129c229847b0035 0x2b7a5aec4eb09e2 0x137c10783270646 0x2d742538453022a)) (q (w 0xc9e00b84eb09e2 0x130c2538a39021d 0x189a51cc7b901fa 0x2b062e886231582) (w 0x12a4560871f10c9 0x11d4235847d0036 0xc9c0a88a3909ce 0x1ee400b80fd10aa))) (q (q (w 0x12945a1810e864f 0x140a087c017064e 0xc9e180834711d6 0x1c9438fc6b912ad) (w 0x15e4248851f0b72 0xd940df83d1079e 0x28e62a08b388923 0xc9c41e849110b2)) (q (w 0xc9e42a88e51002 0xa541b2877f059d 0x20ac4308327102e 0x1d862538760864f) (w 0x5ac56c89730036 0x2b7c193883c95bf 0x2bc087885510c2 0x2b6456043279056))))) (q (q (q (q (w 0x17940a1854115bf 0x13642e885f91572 0x43c193886510c2 0x2c7a087c82b015e) (w 0x12a408941438b72 0x23e442743278bfa 0x2c7e17f89e48953 0x205c1a382ff1639)) (q (w 0x5dc05880b90186 0x2b4a058c79d10aa 0x12b42528a6f1666 0xec408f8a6e894b) (w 0x1d4c3a486cb11b6 0xe6443286310bba 0x5a406c814f06b6 0x44c0868089094e))) (q (q (w 0x1f7c194832112ca 0x30c40b801710aa 0x5c19386090f3a 0x2cec058883d094a) (w 0x43c42e80af079a 0x225c50d84928113 0x2be1e785dd0e8e 0x219442c85f91505)) (q (w 0x12fc05786310c6a 0x43c42e808902de 0x2c629485de815f 0xc9e49d83230785) (w 0x200442c85330951 0xc9c18485df0162 0x20f41a6860d0d36 0x12fc087885d015e)))) (q (q (q (w 0x1a82044c08902de 0xa5415a40af852a 0x2260448860821f 0xb12193c3cf168d) (w 0x9242d544a58352 0x159c4b28b09094f 0x1f7c23e886111f2 0x17e457444a990aa)) (q (w 0x44600d81109277 0x13c42fd847b08e2 0x286e42a85670c0a 0xc9a254c5390951) (w 0x14cc2ef4a838a4a 0x12a4541884e95a7 0x18c443244a99176 0x2a0e00d8b3e9177))) (q (q (w 0x2aba363c6c7076d 0x21540884aaf8ace 0x2a0a088c43308e2 0x1ac3f44a8390aa) (w 0x2c634d80b08fd3 0x216234dc4b50955 0x2792058c4a90162 0x2d32254c2ff02ee)) (q (w 0x19fc36b4b1d91b6 0x14bc29a862f033a 0x2322003c40d000e 0x4c2206c3cd079e) (w 0x30c3ce816f097e 0x205c04483cd1676 0x123a33fc0b1081a 0x2cb61e688c9965a)))))) (q (q (q (q (q (w 0x13ac41e84091175 0x1e740b784bf069a 0x19fc1948b2d0186 0x2c440b882b052a) (w 0x5bc47a467f90c2 0x12b4061879d1177 0x1d2446d8a6f091e 0x205c1e6867f0bba)) (q (w 0xd941d7467f8162 0x19fc3ed885894df 0x4c41a688608fb7 0x1f6c41e840d0112) (w 0x1c2ee440d9686 0x1cfc3a488f70bbe 0x236c19783370d5a 0x123c59686f10dce))) (q (q (w 0xa541e883cd0186 0x1e740b8840c800f 0x21643ed883d000e 0x2c440b882b0cfe) (w 0x13442ff84aa800f 0x114c22a86288163 0x13c40bb883c82e3 0x2d14273440d8c62)) (q (w 0x1f6e0b484de8cff 0x250420a841309e2 0x2cb65a2867f060e 0x5a441e840909bd) (w 0x2cb440b84f102ee 0x1054209867f168a 0x1026003885d1056 0xa5433fc365059d)))) (q (q (q (w 0xc2c40b883d165b 0x147c0df8801060a 0xf3c2e888650af2 0x20ac2f6877f07a2) (w 0xf46003885d0bca 0xc2e185867f1079 0x200433fc1bf05a1 0xf4439286b90616)) (q (w 0x217441585ed052a 0x124441e430b800e 0x205c18283011002 0x1c42e85ed0616) (w 0x1744432430b9056 0x1c42e85e50616 0xf4635c82d08617 0xa540df8a5f0e4a))) (q (q (w 0x14844a08307102e 0x20ac003885d0616 0x124418788008923 0x1c42e88651282) (w 0xc2e185852111aa 0x21943dc83750649 0xf3c26884d3064b 0x135419244918986)) (q (w 0xf3c2488a8309ae 0xd9405a43258986 0x1bf435c82d30a82 0x200441e81bf12b6) (w 0xc9440b83050602 0xccc4c040b58986 0xc340b7883d0f3a 0xa54256800710ba))))) (q (q (q (q (w 0x13bc51c882b102e 0xc2c42c80b509ce 0x20ac003885d0812 0x2174185885911d6) (w 0x11ac54140b5800e 0x1212192c4b50617 0x181411985a70a7a 0xc9418585fb0c12)) (q (w 0x217443080b50bca 0x12ac1854409800e 0x16fc2e183250112 0x22605a88610812) (w 0x1ae4185c1bf05a5 0xdd424c86fd064b 0x134426988650f72 0x22426184531506))) (q (q (w 0x102605a882b079e 0x22e41828491102d 0x200404484531506 0x1c42e882b0812) (w 0x1e05a8475016a 0x1e02044c26f0b3d 0xd4447c40b580e2 0x10260c6850e860b)) (q (w 0x16aa248c58b0b59 0x18c07944ab8b0e 0x142c5a485068b4f 0x11f427445cb8b96) (w 0x200429683268eff 0x20ae17d885d05ee 0x11f420048d5800e 0x21840bb828292b7)))) (q (q (q (w 0x18d4317883d10ca 0x260600388550fbe 0x21543ef8aed10c1 0x12ac5414a5f800e) (w 0x286c25d84b50222 0x18c443288610ace 0x260442c8a5f107a 0x173427082528223)) (q (w 0x143c28386050456 0x17542fc856713c2 0x20f4318886510c2 0x260442c811102ee) (w 0x235400388550fbe 0x37403180f88223 0x4460888b1a8957 0x235408885eb10b9))) (q (q (w 0x23f40034111800e 0x235606e8af08bd7 0xc9a4fdc57913f5 0x17ac42e81110a42) (w 0x2a0e2ae85a09437 0x2172578c35b075d 0x286c17d8b1b864e 0x44600381110a42)) (q (w 0x2bb250dc98110b1 0x297c50d4b3385e6 0x286e003817705e6 0x23f252fc38505bd) (w 0x2cee0038b3985f6 0x2cfe23e80710801 0x14bc29988591002 0x2cec42e8111109e))))))))) (q (q (q (q (q (q (q (q (w 0x2cec42e83270a42 0xd401d80f68223 0x24160a98904864f 0x2c6a59dc4ad0c15) (w 0x17ac42e852d0bd6 0x6a406582c49637 0x2d1603880f89687 0x2d262f585dd10b9)) (q (w 0x1c45a6c22703f5 0x6342b388df10c6 0x18c415d886110ca 0x286c42c883d0666) (w 0x1ab43a48b491302 0x123c3ce86f111b6 0x21543ef80b90192 0x205c2f5885d079a))) (q (q (w 0x200400382a91686 0xa0458448619636 0x14a443188590ad2 0x20f448289a310ca) (w 0x5a40bb879d0f72 0x205c43080f502de 0x200c1e582a91686 0x1c1e688550fbe)) (q (w 0x20042f5885d0222 0xf9408843cb9636 0x28940a880f88ad3 0xdec432883d0c62) (w 0x69412c8919071e 0xb7c0fb81f906b6 0x200c1e581cf00c2 0x1f7c58d88010ad2)))) (q (q (q (w 0x2174088800710aa 0x20021e5c53f0bd6 0x205a1e5c3cb1636 0x1e7424780c312d2) (w 0x3ec37a816f11b6 0xf4c01a803b092e 0xf3c06e80d71006 0x44400383cd0fbe)) (q (w 0x2d605a80f687a7 0xf341e78b411195 0x10c421b80b50172 0xf2c1e9832707ce) (w 0x15a600382a10222 0x20043ce85331345 0x3dc07a807102de 0x213c2f5885d079a))) (q (q (w 0x15a440b83d30796 0xaa431089068f3b 0x34c2a285ab10ca 0x5bc2738859081a) (w 0x1c45a480f91302 0x1c5c3a48b031002 0x2e424786ed11b6 0x10c42b488170f3a)) (q (w 0xc9c1f384370872 0x44400383cd07a6 0xf2c42785eb10ba 0xaa626a8aa08223) (w 0x446003882b0221 0x25a21e5c2eb0585 0xf9a1e9c2eb0352 0x10361fb8abf0872))))) (q (q (q (q (w 0x10c60d482a30581 0xfc22b4c27511d9 0xfdc20084590096 0x17ae01d83e68097) (w 0x1886217849b0821 0x8ac0d8c03d0361 0x7da3cec5090a0e 0x259415f81fb048a)) (q (w 0x146c11f81c88f73 0xbe445c47df8a2e 0x2fc0628644902f 0x11ac23a801a9057) (w 0x21861c78ae490b3 0x8cc476c31f042d 0x2aea482c6090c0a 0x22a483c877002a))) (q (q (w 0xbcc16f804d01b6 0x1d8c15a404d845a 0x8b64eb84948117 0x190c33e8a630339) (w 0x163a33ec6990d2a 0x274212ac25508c2 0xf0c19d83490b92 0xd262ea82f3070a)) (q (w 0x225c1688045092d 0x1d8e3a987470d72 0x1a2c4c0c89905a1 0x275e4b8849493a3) (w 0x13341164a1b8d6e 0x1f2c1e987e0845b 0x26d2531c52d0a4a 0x151c2f34aa1895a)))) (q (q (q (w 0x3440d745e78ba6 0xa8406e80d70d82 0xbbe17788fc9577 0x123255fc22703e1) (w 0x15e428c4ae5961e 0x5fc29c87eb1607 0x1d1c49e85210306 0x16143668652961f)) (q (w 0x112e136844b00b6 0x2772366c271149d 0x1f940bd81a103da 0x1fcc546834705d2) (w 0x1fac0bb8aec83db 0x5ec13d87730d9a 0x1d3c2ef46cd8fca 0x1f2c36689dd8c72))) (q (q (w 0xbbc3f782e903da 0x16c20f6c7f30a42 0x1f8427e855d15aa 0x60c0be817f161e) (w 0x24f43a487150a42 0x177c3f746cd8e8e 0x218256ac52105de 0x1fdc28c8aa50aee)) (q (w 0x9bc3f5847d0d9a 0x1a4449e8a4f04b2 0x5fc56a87530e8e 0x14840c187e502f6) (w 0x7b60f687d70fe6 0x2c3c1608a130fed 0xa843f2817b0352 0x237a366c2eb0fe6)))))) (q (q (q (q (q (w 0x1fcc3f2817b1426 0x14642bc87f6961f 0x1f8427e855d161e 0x24f42a287eb0d9a) (w 0x2b543a487470e2a 0x14840c1817d02fe 0x7b60f687cb05d6 0x1b3617580d1146d)) (q (w 0x2b5606e80d70d81 0x182c38a855d08dd 0x1fcc2ec84ad0e92 0x1f5c2928631126a) (w 0xafc0d48b070fc2 0x18416f81f903ee 0x32c06886c1039e 0xbbc3f787e50172))) (q (q (w 0x1fdc2df82eb03da 0xa8405a4b078baa 0x2c1c587c3d305d6 0x2c6e53c87f2960f) (w 0x34451a4b498fae 0xbac1508b0715aa 0x2d763668ad4960f 0xe7a5afc2eb12d1)) (q (w 0x684324821706f6 0x27e43f2817b16be 0xbac5838b5d05ce 0x32c06886c085cf) (w 0xb940e782e7073f 0xbac1508b0716ba 0x69c01881f685cf 0x8b6318822c8063)))) (q (q (q (w 0x16ba583c5670fe5 0x25943f94b5d88fa 0x1dca5afc7e502f6 0x9641368577010a) (w 0x1a4449e8a4f0a32 0x17843d687530e8e 0x2c6c3eb8631045a 0xb9c3e5818302fe)) (q (w 0x1fbc53185d50fee 0x141401b408585de 0x120404f85af07f6 0x1641f487eb0ee6) (w 0x77c28d826f04da 0x1d1c348893d149e 0x5fc31885e10ea6 0x2d243e5818302fa))) (q (q (w 0x1fbc53182e703da 0x93c126824505de 0x17543fb82a1058a 0x133424a4085810a) (w 0x1fbc1168b48813f 0x9bc225424d85de 0x293c0ef85190a36 0x1d4c3a38691127a)) (q (w 0x93458d87d70bbe 0x5f4005800502fe 0x1f8429981fd0306 0x27e406d87ad1576) (w 0xbbc3f782e70f96 0xfa402b400b810a 0x24f40ef851b00b2 0x1d4c3a382510d22))))) (q (q (q (q (w 0x2b5436085df05be 0x5f40bf80cb01a2 0x1fbc296800b0306 0x21617387cb05de) (w 0x1dcc1fd84810fd5 0x2140e8839e83fb 0xfa40fe400b8016 0x9bc136805907b6)) (q (w 0x293c0ef848f0a36 0x1d1c34888db127a 0x14b42ef87530e92 0x7b40c1817d02fe) (w 0xba43eb82e70f96 0xbbc3f7800b0172 0x1fcc2c48860810b 0x2a1458387e083a3))) (q (q (w 0x1dcc24085af0aba 0x9bc13685770fd6 0x24f4527851904b2 0x5fc3a987470d22) (w 0x7f63f7818302fa 0x18d43fb81d10fd5 0x81c3f2817b0c62 0x298c0fe85e083a3)) (q (w 0x21417387cb03da 0x2c17487d703a2 0x1222005c2ef0fde 0x14b43f740859676) (w 0x74617387cb05de 0x7b624181750145 0x2d7a0fec4e101e9 0x2c74246400b8016)))) (q (q (q (w 0x2b544ff84ad049b 0x1fcc16187410172 0xa843f2817b05da 0xbbc3f7800b03a2) (w 0x7461378a4e8017 0x15043f542e78a6a 0x60c0bf85190af2 0x255c3eb439f8a42)) (q (w 0x1ae42a08503068e 0x17b43fb839f0e4a 0x1f940c0817f1282 0x1d4a1fdc00b0fa6) (w 0x6040bf85df07a2 0xfec3f7800b0fa6 0x1fba225c5210017 0x120600583fb0a4a))) (q (q (w 0x27ac4f480710f71 0x1f940bd85670a12 0x14a43f544e18352 0x1fbc24087e109c2) (w 0x112e005844b07f6 0x2c225852d0f95 0x1b02005c3fb0fde 0x128c00a801b003a)) (q (w 0x13bc278845f087a 0x5d424181ed014a 0x16412c826d0ee6 0xb9c5408a4f0fd6) (w 0x1f5c29687e513ba 0xc0c17f87ef0f96 0x1252005c00b060e 0x6b44c340a592fe))))))) (q (q (q (q (q (q (w 0x255c4a087f683db 0xf0a173c18102fe 0xd6c58b43fb82ce 0x112e50c8518887b) (w 0x12060c1817f1605 0x10c20b2c30302c9 0x1fca19cc2fd0672 0x12043fb400b8016)) (q (w 0x1b4c36b44e18ba2 0x159c3f5862f07c2 0x80400287e10c0a 0x1f4a002c5ef0fe6) (w 0xbcc1e28201887a 0x1f5c3c8895102da 0x96419483a90186 0x1ab452782b3056e))) (q (q (w 0x14b42ef87530d22 0x60444c87f302fa 0x25aa1d4c00b0f9e 0xbdc3eb87d3074a) (w 0x2c3e7817f0612 0x1f5c0b683c2878b 0xe96194835b074a 0x25440b6897b0ad1)) (q (w 0x11ba21ec7e502f6 0x1fac4f084bf125e 0x1f4c21e87d70c6a 0x1e441e283a5162e) (w 0xacc15b83290186 0x1d4c3a486ad0e2a 0x1fcc0be81810bbe 0xf0a1d2c00b0f9e)))) (q (q (q (w 0xc241a6843d0402 0x10f647a87ea8403 0x10a424e80050a5e 0x30c246848f095a) (w 0x1f3c0bb82010f22 0x2cfa002c7f30016 0x806290848f07b6 0x140e0b784bf11e9)) (q (w 0x1fac10080c30f22 0xe9400287d70c6a 0x22643f983a90f96 0x60c0c0873f0bde) (w 0x1e42002c00b0f9e 0x12b425f848d0186 0xf0a100c00b0f9e 0x12121d2c34d05e6))) (q (q (w 0xaca1d4c43f046a 0x17743a986ad1206 0x2c3e7817d0302 0x1cfc2f787f30402) (w 0x1fbc00281830302 0x10f629a843c800b 0x25441e183230ad1 0x4c421e87cb0612)) (q (w 0x1f940bd816d0402 0x1fac10088ba8647 0xc8c3eb42018c6a 0xca43c882010172) (w 0xadc15985df0186 0x1435187470bba 0x1f3c3f9817d0302 0x1f82002c7ef0016))))) (q (q (q (q (w 0x14d429987eb13c2 0xc8e0b7899a8403 0x1e4410087cb078a 0x177c05c80c30652) (w 0x5f40c082b70566 0xf02100c00b0f9e 0x8042ee43c58652 0x1ab439f87490bde)) (q (w 0x1bc437388db0d72 0x60c0c087ef000a 0xbd447e40058fe6 0x1fdc38e84808403) (w 0x6042f785f90d42 0x1217ac5210306 0x9641e242018402 0x2c5c52782b306b6))) (q (q (w 0x60435c86910d5a 0xf1600587cf02fa 0x181c4c883891439 0x13842ae87f70aee) (w 0x1c94237839f0a32 0x14f43e583c50e32 0x15043f582f50a8e 0x1f940bd817f0a42)) (q (w 0x17b43f980050306 0x8043e9830d000a 0x1ac44bc417b800a 0x17bc2fc86a10fee) (w 0x1f3c0c1818102fe 0x12fc30441838016 0x30c19487910403 0x1ac435282b70566)))) (q (q (q (w 0x17942e887f712f2 0x140be818102fe 0x1f3c0bd87d70306 0x1eb20bec7f30016) (w 0x265c1ad87f71372 0x1a2c44c8b1712f2 0x15042f187eb03a2 0xc3c3e5817d0a42)) (q (w 0x1f5c0c1800502fe 0x1fcc00587cf02f6 0x1ad431c81d08017 0x14842a082e70fd6) (w 0x5ec3eb800502fa 0x22e43e5417b8016 0x2e002800b02f6 0x1f4a0bdc5d30bc9))) (q (q (w 0x16002800b1672 0x13aa005c30907f5 0x1c4079417d89b2 0x60622984f082ff) (w 0x60e318836b0761 0xff20e8c91f0919 0xca452a42e787d2 0x5d424184ee85eb)) (q (w 0xe7e17989c48713 0x28da1e2c4370bd5 0x149450743fb85d6 0x10fe2a68620887b) (w 0x1902229c3031685 0x14ac52440bb8176 0x12062918a6a88df 0xd5a03fc15300fd)))))) (q (q (q (q (q (w 0x149454243578bf2 0x1416174898289c3 0x2aa2297c54d14a1 0x5b41a445af8baa) (w 0x57e0af8acc8693 0x114a129c5d504a5 0x149c52542a5854a 0x178e2128a9a88a7)) (q (w 0x196406806510bd 0xc122f5c1a11519 0x745584305897e 0xea61d481348c43) (w 0xa541e846418c1a 0x18fc0ee43d1837e 0x6fc293823d0482 0xa544e8423d88a6))) (q (q (w 0x165c53b463f837e 0x1c6427f84fd0856 0x1c9c31f81dd07a2 0x13cc0df85270cc2) (w 0x153c0ca8295047a 0x16f211ec00508a6 0x10ac53845bd8bea 0x165c10e823d0b7a)) (q (w 0xf4438c84ff09fa 0x114c55582cb000e 0x13cc0df852703ba 0x16f60cd82b68b2f) (w 0xaea2fac00515f5 0x12b4194848d123e 0x45231fc6050c0e 0x4cc09a801102c6)))) (q (q (q (w 0x1e6a008c0370366 0x12e44874037897e 0x11fc27841158bf6 0x1b062ea8a7a8267) (w 0xc4e18983150599 0x173a382c86b0e09 0x18322e7c5f90baa 0x1c1238ec56d069e)) (q (w 0x289a3b9c4b50976 0x25842c48233120a 0x18142b5870509a2 0x21ac1548773116e) (w 0x1f1a3b9c5f90fc6 0x209441c888f128e 0x1eb621a84848f23 0x1ee600b800f01a5))) (q (q (w 0x1f2e34b8709099d 0x166a3e7c8651102 0xb423e9c5790c5e 0x199406347d7853a) (w 0x67a332c0050c6e 0x276456947e18436 0x1fae59b84948fcb 0x6c00a801d003d)) (q (w 0x60427547ef8f0a 0x1fce25f860a8303 0x11ee23d84bd09d9 0x1fde23584d509d9) (w 0x14ba1c5c38b1371 0x8762cc859f043a 0xeba1e5c2a10795 0x22ee1b28295157a))))) (q (q (q (q (w 0x4c4128823111d9 0x52e0a5815d025e 0x57639b874b0bb5 0x22d2081c1030c39) (w 0x13fc27e842b0ac2 0xdd41694737800a 0x3c02f8ac48e97 0x17c4262861680bf)) (q (w 0x50e0a1861891db 0x1426284c91169 0x215c2b886049207 0x4060028100923f) (w 0x1dd22c1c0050b05 0x144b14775800a 0x251e0028a1e925f 0x3231bc0050c6d))) (q (q (w 0x1431d400d800a 0x191600286448c77 0x190a31ec0050c79 0x1434c4643800a) (w 0x1f6002807c8d33 0x198234ac0050d29 0x141024661800a 0x22d600288b4840b)) (q (w 0x22a12dc00504b5 0x14415408b800a 0x16002867c9057 0x1c0a33ec2f71071) (w 0x1c40fd49578d3a 0xb940e5821692c7 0x25e62df85c90bfa 0x16aa4bdc6370ca5)))) (q (q (q (w 0x10424bfc56b08ee 0x16ec28c49838c8a 0x265e35c893d05a2 0x16d24dcc0b90499) (w 0x276623e89d18ace 0x4d24eec5c90c09 0x2b8a119c2350466 0x83c1aa423585fe)) (q (w 0xbac479420f840e 0x218c0e582a691e7 0xbb40d742a785be 0x23a4448486381a2) (w 0x2b42448c363059e 0x130c4ed48e98666 0x156c4f149f9829a 0xee61dc89e38aaa))) (q (q (w 0x27fe43b82871011 0x15542ab847d0b55 0x15542ad8606941f 0x2b4c45087529433) (w 0x3e405680fa9143 0x28de0df896a943f 0x27fe294852d13fd 0x278a524c539141d)) (q (w 0xf6c2454a4b8776 0x109c53984688917 0x12542cf88ed0992 0x21542a585790fa6) (w 0x18a426189b4949f 0x18bc49a4a518aae 0x12b40618a511106 0xd1c30287a3103e)))))))) (q (q (q (q (q (q (q (w 0x14ac2aa855b069a 0x298e261849494a3 0x21fa535c5570c52 0x21ec0bc83c314a2) (w 0x82c14783b91496 0x21ac52488770422 0x14f42f641799012 0x21fc50c83bb1493)) (q (w 0x18920bcc86b02f2 0x130c3f24a518ba2 0x294443d88090c52 0x5e42ad85570772) (w 0x29460df81e08fcb 0x8f2539c1950575 0x28dc159836f0442 0x24f444c86a5052a))) (q (q (w 0x1a3438a84fd0d16 0x8f629384f3032a 0x146170805105c5 0x286253bcb5509f9) (w 0x29ee108887f136e 0x1f04540c4cd0fd5 0x7740db82df01b6 0x9642ef87530d22)) (q (w 0x1f9444185270772 0x207c4048179032a 0x23f443d4a8594f6 0x8f40ee48fd950a) (w 0x23f441981bf150b 0x96453d881f032a 0x220c40481790a4e 0x29aa0bcca4b0fca)))) (q (q (q (w 0x30c15a86a3112e 0xca41a682950f46 0x26442ea86071066 0x156c2ab83b90aaa) (w 0x264443f43b990fe 0xee453d881e8fcb 0x18044f388328773 0x266c03880b901f2)) (q (w 0xca41df89b7103e 0x1554108855b0c0e 0x18bc4ff887f1496 0x220c0bc828710ee) (w 0x22e443d43b98772 0x5e60bc8a4b0772 0x17a21dcc3e91631 0x6c428343bf861a))) (q (q (w 0x155c3f241b18a12 0x32c068841e8c03 0x12b4305887e8fcb 0x23f616180b9091a) (w 0x15542ab84830b55 0x82c4ffc28b051a 0xbb41624a4b8422 0xca44f14a9b8542)) (q (w 0x29be3188a6e93c7 0x84443588e10a11 0x23862ac8555042a 0x21fc554c7f30f45) (w 0xebc19483331563 0x36c4594abb8ab6 0x225c5314abd80e2 0x111c56588b4958b))))) (q (q (q (q (w 0x16dc2f884270442 0x1f4c2cf8a9f0b72 0x152c2948579113a 0x24f444c825910aa) (w 0x5e44228365114e 0x22760ab8ab0888f 0x111c43b82890f0a 0xd9453783b50652)) (q (w 0x211412c85550ab6 0x1ce43a986cb02f2 0x156c44e44478e9e 0x293a44ec3290aaa) (w 0x1e1414488770a52 0xa26453889704b2 0x211412c889d0769 0x96414483af02f2))) (q (q (w 0x1d4c3658179108a 0xb7a44ec74f0e72 0x293a558c2f701b6 0x14a4453889704b2) (w 0x2b3655887c0949f 0x20cc44e835b06d6 0x111e0bc8845088e 0x15542ad830311f9)) (q (w 0x1364314489d8652 0xd6c1b187c10aae 0x111c44185d51066 0x5e442285dd0e8e) (w 0x23f444e83ae91fb 0x1d4c36585c504b2 0x21142ee874911b6 0x127c36b48fd82f2)))) (q (q (q (w 0x81427984950d42 0xacc1ae81990a96 0xa545658259075e 0x18f2102c179108a) (w 0x24d4244802b017e 0x21fc30584ad0ec6 0xca4198832b0d2a 0x152c2ad8525040a)) (q (w 0x1ab436588550aaa 0x1d1c44b874911b6 0x5e442282951596 0x21fa102c7530d72) (w 0xf6c1598329010a 0x21ac2848507031a 0x23f440f8295040a 0x236c44185d51066))) (q (q (w 0x1d243a384470d5a 0x15542ad85dd0ea6 0x2b3441940858ab2 0x5e4422836506d6) (w 0x1894441420586b6 0x155c2ad835b040a 0x1b2c12c85551576 0x5e442285dd0ea6)) (q (w 0x2143004205810a 0x5e4422825915e2 0x14942ec87530d96 0x211412c8af0888f) (w 0xa84170460182f2 0x1804537883305d6 0x1d4c36584471106 0x211412c85250bb2)))))) (q (q (q (q (q (w 0x81440f808502f2 0xa8405982e4888f 0x236c44e460185d6 0x238429285d90e92) (w 0x220c26c862c8daf 0x155c2ad835b06ca 0xa4c41f87528c5b 0x176430088330dae)) (q (w 0x207c47084470a4a 0x1f043168085040a 0x20cc36b8293105a 0x5e442284470c02) (w 0x17643a986b9010a 0x81440f88e10a4a 0x87c11084fc810b 0x18d45078876840b))) (q (q (w 0x2160bc8845010a 0xd52223c8c1075d 0xc3c2f64601897e 0x2a12042c08510f6) (w 0x18b629381bf032a 0x155420b850907cd 0x21452546d78ab2 0x654435408582f2)) (q (w 0x23064bd805a907f 0x1f02470c3ed092d 0x175426c883306c6 0x156c1ad86250c52) (w 0xc943a948fd8aae 0x17545318622864b 0x155c2ad83251066 0x225c0bc884511fa)))) (q (q (q (w 0x148440485df0e8e 0xebc1948606864b 0x23f412c85550ab6 0x1d4c3658179108a) (w 0x21fc04285210bbe 0x18d42a2887692f7 0x5e4422832512f6 0x164c4e34325810a)) (q (w 0x21ec2a3897b851a 0x5e4108820b064a 0x1ae41694325810a 0x5e4105897a941f) (w 0x2142a380850422 0x292e2e282c092f7 0x772531c1211269 0x14844f34a85925e))) (q (q (w 0x25ec43d8631010a 0xc944418179108a 0x2b3626187ea9577 0x7bc14585210712) (w 0x8441058179010a 0xd6c16f897b10f6 0x96455d89e3075e 0x14842ed87530d96)) (q (w 0x25ec43d8631010a 0xc944418179108a 0xa440488a4e83df 0x1d3c39c81ef10ee) (w 0x84410585db0e8e 0x21ec31880850a42 0x220c0bc884512f6 0xa243a341ef864a))))) (q (q (q (q (w 0xa44048828d0bc2 0x14840ae820b0422 0x5e44228631010a 0xc94441897b10f6) (w 0x2442a280848123 0xd9450787528123 0x20242ed815d837e 0x14840f788330122)) (q (w 0x25ec43d8631010a 0xc944418179108a 0x1240f481d2810b 0x2462ea86228093) (w 0x282c145805f03a5 0x82c27a843d07d2 0x1240db8179082e 0x17e23e8211010a))) (q (q (w 0x7a60f581e50a1d 0x7940f483e50dad 0x11fc0f583fe83cb 0x82c02f8291051a) (w 0xfa4108804902f2 0x12604281b7087a 0x27fc042855503c9 0x17e0bc82110416)) (q (w 0x82c0f585390519 0x79604281790422 0x177c3a3893d0091 0x17c43540498a4a) (w 0x12443581e50092 0x1242f6887a8093 0x17e04281e703d6 0x164c02489c710f5)))) (q (q (q (w 0x17c108820b051a 0x5e44ff404982f2 0x124105805f0422 0x25d438d8a028093) (w 0x21649e846e80bf 0x85410583070c01 0x156c2aa86051432 0x17b40bcc87f061a)) (q (w 0x79e0c682ba83cb 0x12b406181d10569 0x18141a683290f46 0x20cc14a855b0aaa) (w 0xd1c40f85e90ba6 0x7920f4c87f1432 0x7920f5c8090a8e 0x157c45a41ef938e))) (q (q (w 0x21436142898ac2 0x1b2c19483ae810b 0x207c392887f1482 0x20cc1b2862d08de) (w 0x7bc13785930ba6 0x220c0f581e9108a 0x14f42f4886b1282 0x250444141e583ca)) (q (w 0x21140f781e50c66 0x24a41d741e583d2 0x5e60bc81e483d3 0x155c2ad85d51315) (w 0x155c23e85b083cb 0x13fa0f5c0490aaa 0x10f20cbc19707be 0xeb20f7c1c107da))))))) (q (q (q (q (q (q (w 0xd7c54f428d8d96 0xc9622184928523 0x15542ad83510fe5 0x10f623f84e8882f) (w 0x1832221c35b0c51 0x123415a84ad0652 0x151e1ed893889ff 0x242178c2f1078d)) (q (w 0x1432048c5570ab6 0x19122acc5590aaa 0xc640824601808a 0x1b5e21285a0820b) (w 0x1c6e1b4835f0d31 0x3d2178c38305e1 0x5a417684ab0fca 0xdac3e087f381b6))) (q (q (w 0x202444e81829253 0x1d2413786cb11b6 0x21ec2f08a250ea6 0x1fcc3e0815302f2) (w 0x24a415084170f46 0x1e140ab83b08307 0x16c450c84830652 0x1d4c365818310ee)) (q (w 0x1242aa85570bc2 0x105c3d1817910f6 0x298a0c1c8451252 0x21ec1da83af023a) (w 0x20c4fc45e182f2 0x59406587e50226 0x5e443d841d042a 0xa4c51a408382d2)))) (q (q (q (w 0x36416787e5083e 0x1e14181808301aa 0x178413782731012 0x105c3d186cb0d72) (w 0x20e53d884510fe 0x5e443d87530bbd 0x5964718afe8227 0x44c04187c1099a)) (q (w 0x8541ce817910f6 0x20cc1b2860f0422 0x29ec422887f0306 0x177c0ab88668107) (w 0x286424183290f0a 0x155c04188770b62 0x5e443d80490aaa 0x20cc1b284170f46))) (q (q (w 0x29ec422887f0306 0x21ec53d88450c62 0xd5459d408382f2 0x82c05c80c9126a) (w 0x21ec2aa82150ab6 0x63c49740c982f2 0x152c0f181e10326 0x324079411390aa)) (q (w 0x207c053811300b2 0x21aa089c84504de 0x1e8c2ac833314e6 0x2e406680390076) (w 0x78c2ac883e8073 0x3cc02c8033006a 0x9bc089841f0072 0x1ab43488845103e))))) (q (q (q (q (w 0xce17b88090ea6 0x130c259832512ad 0x34c49a84ef022e 0x1d1c44b88550a96) (w 0x5e443d80830bb6 0x211431880b908ca 0x109c2d3817910f6 0x15e43e988ed0b3e)) (q (w 0xd7c0198017001e 0x1d3c39c8747114e 0x21fc0f5887704de 0x5e443d86310bb6) (w 0xbdc40488450106 0xca41998aa8802f 0x21dc1378017075e 0x156c17b880903d6))) (q (q (w 0x176c3a986cb0aaa 0x20c40f88450c62 0x5e43f817910f6 0x273c07a80c9083d) (w 0x21ec04188450c62 0x279c00b403382f2 0x21140bc887b0c62 0x279c2558032802f)) (q (w 0x5e443d8631002e 0x1d7200bc84510fe 0x5d43e0878504e6 0x5e443d815102d2) (w 0x5c59688328067 0x1ae40f588770066 0x211431885db0ea6 0x5e443d8083103e)))) (q (q (q (w 0x5e4540887a802f 0xbcc1e383830f82 0x2d2a019c1770092 0x236c27f4035897e) (w 0x177c3a987490d5a 0xa540bc887b0aaa 0xd43d180c30073 0x155401988330077)) (q (w 0x5c43f8083103e 0x24405981fc802f 0x181417682a10baa 0x24ca019c55b0aaa) (w 0x11f43c2887702ae 0x250c0bc887b08fe 0x29ac05c80330736 0x1d1c46d8897091a))) (q (q (w 0x1e8c25685df0e92 0x156c20b88fd0c0a 0x21ec2aa82150422 0x220c43f884502f2) (w 0x242019ca7b002e 0x20e0bc887b159a 0x5bc25f817d0f81 0x30c35c87a3105a)) (q (w 0x21ec2ef80390ea6 0x20cc43f829502f2 0x5c44188450106 0xea01cc033103e) (w 0x794419887f0aaa 0x220c019881f0072 0x2d7443b4017802e 0x1242aa85570a52)))))) (q (q (q (q (q (w 0x5c290817910f6 0x26ac2db8518802f 0x1bfc25940338af2 0x64434c40398d26) (w 0x1134222859e8077 0x1d5419a871a8093 0x178c2b089028107 0xda430a859f0b36)) (q (w 0x1b02048ca4d06be 0x4741d740b389b2 0x102c25940c9944a 0x44e470864481a7) (w 0x10441f0849b0911 0xfb458c411d8daa 0x13e0278afc82f3 0xc541d7417d829e))) (q (q (w 0x12220c1c29f062e 0x1cfa0f2c3dd1526 0x7ae2a982030cc6 0x1e944b38b511451) (w 0x21cc2ea877283fb 0x2ada105c82f10e2 0x161428c4211897e 0x7f631a81fc842b)) (q (w 0x133a0f5c55103d5 0xf7424443258e16 0x1f5c2a789828737 0x21321cec1bf08a6) (w 0x102e41487b70166 0x1e6218bc317053d 0x1140ef4417928a 0x107e1a38a46883b)))) (q (q (q (w 0x872082c1050cbd 0x14e44e844458c5e 0x21cc182888889ff 0xd1c17483c88a97) (w 0x1f1c1748a208aab 0x145430c42e99072 0xe9c0ef85578be6 0xe9e34087e104b6)) (q (w 0x1cfc10f8613075d 0x78c0c18513033e 0x190c34083a703c2 0xc5439f4183914e) (w 0x17cc54f83b10a22 0x229c132825b0e36 0x184c289873e833f 0xe9e1b28618843f))) (q (q (w 0x2134288c351116d 0x1cfa2acc79b1096 0xd8c185455b8bee 0x16160ae85de8617) (w 0x6fc52887e103bd 0x1eaa2edc6430d02 0x1cfa2a5c88f0a96 0x20ea2f0c5130db2)) (q (w 0x7822fbc839118e 0xde2309c1df0fc2 0x942fa42418482 0x20041f685f48cc7) (w 0x50c28a82d28d03 0x1a6631883650287 0x186a089c1130821 0x24bc4bb461b8c5e))))) (q (q (q (w 0x20e0418a248dab 0x1ecc41280b3104d 0x7439d475d9026 0x1e16321829e8ee7) (w 0x1e8e00a801b0ee5 0x77c1e785150889 0xcc40cc82ba879f 0x216400a87728333)) (q (w 0x19141f58410888b 0x1f0631a80888ee7 0x18c38847e19042 0x8d407a80f90196) (w 0x1f9617f8177083e 0x1fce06782ed124d 0x2082404c2ed127d 0x2094413881b1276))) (q (w 0x20ce28981de903f 0x6fc2fa802d03bd 0x282441c46638cc6 0x5dc1e48347136e) (w 0x83f85fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112509794809503356645026060241616900),(3,1491011),(5,869299194304995487),(6,1805979735667294212),(8,37887460549781589250162963966414004372),(10,1053962173398220933),(11,235),(13,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(23,8117414157133615906949),(24,70124486754712069675851909),(25,945894393597824541485775437862),(26,139104060186781),(27,1139532214645030940),(28,32039965719552235623956508),(29,122105418945716624359235621),(35,101165808386183),(36,111225898279992692591681584),(37,131407210479812),(38,7600927857562304512143),(39,11275657359),(40,74355948497810652570960040),(42,9076694401758298259591),(47,33249297417062336535273510),(50,9150242661430939549736),(51,579421832369791269522193391749),(62,389300641935232441916208542080817074249745),(63,2398324456702026702877),(65,67128610250040862891164607874255290397),(66,11843381714603393605673),(68,911162558709727164256689332265),(69,51177427936563469212387987540404125700),(72,4650206290807966624812617752350180830123384880),(79,22952271903),(80,7674638256168252850309),(82,51680737902630),(85,1950086128187113491),(87,1878068121399910453),(88,1148538865957093530),(89,140204712583327),(90,8412544059460740628628),(93,1860015785242763283),(100,792320315233275877970602598421),(105,1567303802917847068),(111,100066162565253),(128,2150128559605231334346751075393563),(129,2596462900193605457090606491222064),(130,8701851945351879022627333664309267),(133,76773873955536453938405523),(135,1387141674270367764),(136,67),(137,846783026726185151528656060420),(138,139102919237789),(142,8276064949556819588044675623698436),(150,837758051981418645),(153,14765260945),(161,945879886487989170331510620215),(165,38884422116383384638206448489983033492),(174,1697926882869567529),(175,4219216619733235869011128433573952),(176,16712007873),(178,38690312245655591641948215),(184,140201759989950),(188,8590925831),(189,16712007863),(190,67102393508056486183690390),(191,92919471194260),(192,14765645984),(193,93411438465339090329332525656175298391242231011336012018912762063019546034180),(203,13134550210374361489413),(204,11363649248705133256724),(206,10773348923201055662084),(207,562213602657865504098973889046733511794720),(215,8449437547608159715461),(216,71335183677961894102401192),(217,1026915284316102788),(218,1026919682631049348),(228,10846928735012546469894),(232,20737392660),(233,95668787273862),(242,13135613061535890161741),(243,1387199398966370324),(244,14130782456952109105200),(245,15238812103562534223890),(246,9335097462319832539309),(247,1612355193830449159),(254,8855252377839759532060),(256,139104999669917),(258,13134550210374361653293),(261,1085492862978392118),(263,864795044384989340),(264,1139510222534189204),(265,8412562077158187901096),(266,7424248318089935564403094237593638),(270,500916914047738640329096488782097111679042),(271,124826276776086186005774375),(278,69827109068831),(281,8744747577974843482260),(282,106115020095621),(285,14093889002893576904751),(286,10957937992465178337321),(288,96114251738804341434695710),(289,124825649438156246720233486),(294,66527433555988),(297,631420150387174527681011482786),(298,16108085391),(299,12544925484194662359108),(301,14905446628855839596585),(317,76473192036147686804832401),(318,8892384591956164354210),(321,631425893227580087885358186656),(322,103366442524835),(324,2292182188181463838263381710028846),(326,15975173135897138167840),(328,14093889002892771729467),(335,14905230450026009223186),(338,125906229469331),(339,5172593862300327173842513933123734),(340,1148557009711145167),(341,106115624304824),(350,71335183677961894706487477),(367,855785096552431766),(371,127556503273543),(372,76169447894176891979350046),(375,16711606453),(376,7121267467952061677727),(378,139095536541757),(386,1139543212245295261),(389,1396151622304079903),(393,1396149423549374502),(395,14905252968024146075666),(401,101166412439700),(402,14757962764753532731422),(403,108314244595845),(412,1031430430090764457),(413,8633945525139679756445),(418,869295895300300828),(420,9408893426019830349981),(427,77078282130749907755303060),(428,1135011022027219100),(440,115457138711704185023717407),(443,520004296064489325491672697546132056031262),(446,8633945526239057166495),(447,9408893426020367302818),(451,1612349146718314566),(452,16175054993),(453,1148555360443310239),(455,9408893424920318804130),(456,631423777607526361175199858847),(461,186923755470925),(462,487335859064366767922375226486319650750468),(463,72846414577303248115597469),(466,9334921800491002495133),(467,115457138711704186097508407),(468,594282856124500891624589729940),(476,13355712633),(479,16712122561),(482,125359158239381),(485,846777347407683732),(487,2256054941252747767726011285424037352477880153972217774088),(488,238047958835241),(489,1031424932129874068),(490,896305396087570564),(491,14631461010),(492,124804368744580),(496,1459221259950268420),(499,125358017388676),(504,13826056326),(509,824258248953725061),(516,1062977070777794597),(517,9334917261699016212510),(518,1067480670338154694),(520,15053020595190753755202),(523,9335178501271581016092),(524,932334193106534532),(526,89464347894028006462652423),(527,76472970796820940098805928),(536,8449455565305607004329),(542,122060555944081),(543,15053034108739421585474),(545,140203706269759),(546,70730204169237529594593332),(547,11400664334043095466032),(549,316951037510582239310199111718),(553,1612349146516611113),(557,70729687615358670340333718),(567,13208440776057900425257),(573,1085489569745600669),(576,1612358493171130438),(578,1080994217999302828),(581,186930197921812),(584,8892393620597305114799),(594,8449437547608159887508),(595,8892393620597372231855),(596,1139516820744847508),(597,101167351988359),(624,66527702065188),(639,1139543212245516464),(640,13134550210374026240036),(641,16980517021),(642,72846414577303249390682272),(648,1148557007965823133),(663,32946918338680239438708780),(675,108310486261780),(677,9371761210253755842588),(682,9334921796642577711264),(683,115457138711676145329725479),(684,8117432183074916401180),(685,124836496411929454764834866),(689,1639371844329504812),(690,1639370194458083372),(692,8633945523490613698722),(698,139654017376430),(705,38387490355314592152240172),(706,4686017987456105111593),(711,131957436039342),(712,139654017433774),(715,886454532365473789395949920292),(722,5172640920948884651417298712068258),(723,87970997764231),(727,631425893486019173392735183010),(734,11363649242107861958661),(741,70126147096801536703266948),(743,9408979012556504359090),(749,402911604426740729721984663024306829180932),(752,1022661787532309668820322500647),(753,27985059917),(755,136901547188393),(757,9334921796642577686697),(762,30225949706249592599789572),(763,8117436687227991081014),(768,15089756444154457636868),(777,6004316231099598000573751083728900),(781,111225861422538290866487376),(784,8634058124478226407589),(788,140203706269886),(789,1148524020133961878),(790,4685927888524717457449),(795,1751936540138848260),(796,3481897),(797,1769950938648330244),(798,1787965337157812228),(799,9335178530949804883988),(800,626470203840285489743847989396),(801,1823994134176776196),(802,1842008532686258180),(803,27985150020),(804,631420148985217473379543826582),(805,101165741293716),(806,3514653),(807,97021019899522999416127536),(808,869298094524981415),(810,3252489),(811,3350799),(812,3481873),(813,3547409),(814,1878028534149185555),(815,1932071729677631507),(816,1751958533056086060),(817,49183545462251647064761634665296707590),(818,19949194611137382822494212),(819,3252501),(820,3350811),(821,27807802878564067291856908),(822,101709120962600),(823,3547421),(825,3514655),(826,3547423),(827,3350817),(829,3219749),(830,138550881624118),(831,170427993702441),(832,415978079149603030808704204804),(833,3350821),(834,3252519),(835,3285287),(839,38486598369318),(840,3547433),(841,14352044320389790793794),(842,1783483730447679532),(843,14499618272979467206722),(844,115463853326546464001237047),(845,9335178523264364986522),(846,14794766178158820032578),(847,14942340130748496445506),(848,229256362475570),(850,3416373),(851,160950945671151468505186172948),(854,3547445),(855,2548009),(857,3137847),(860,3547447),(861,3187007),(863,3350847),(864,1148557008100057247),(867,4722911454162711871520),(869,3547457),(870,100617462030469),(872,262473514794756239832709087236),(873,3285317),(874,3300664114626700120080608254662740416550551556),(875,911162558709718157058307104816),(876,1837537925454839866),(877,14610298737421724516418),(878,3285359),(879,3318109),(880,756685010740740136),(884,12544848947193273139292),(885,101712879058984),(887,3514709),(889,2810177),(891,3449175),(893,468412848314703910),(898,1026940575633997924),(902,864771401797632064),(904,138548264091780),(906,3416421),(907,3481957),(909,14905541226988472623148),(910,1139543211641315501),(911,15975452360722967052326),(912,3481959),(918,1143994578694602878),(919,1080944183911415920),(920,819735405523927094),(921,1117020815995052200),(923,3969686470582679748221268326546125840978395172),(924,3481969),(925,810728206269186100),(927,227057339220018),(928,846777897163571333),(929,881506399244266231986032812052),(930,864791743903596608),(933,1396185707164516383),(934,314470019275890163902958723110),(938,38690090808144070703448096),(939,2398346975800010727444),(940,107598382910851808959569961),(941,126034354072493372836585513),(942,810717205783543838),(943,1134992872366907445),(944,14698152091),(945,207261633232903),(953,262470491963666838497532100612),(954,51177427936563469212387987541813526534),(959,132506051117216),(960,68915560935102388437680265),(962,163425616602537183589726994436),(968,1134976378954219550),(974,71335183677961894706446504),(977,8634058124478226268212),(982,1080994217999343788),(988,98966516703367),(989,711649014467035166),(992,911160443089542838655633596457),(997,311992929939422357805041467422),(999,76771438552926975259410462),(1001,111225861422538290866487344),(1003,170427993604115),(1005,1144036915530023073),(1006,1117012568181407864),(1007,886453928013438110653714071558),(1008,61149356030105994762009228171599577129),(1010,8412706195644597207190),(1012,16175112325),(1013,8121024606),(1015,981897982155816976),(1017,139100503318685),(1019,140202498187424),(1025,887309742778802308),(1028,9408663735841429176470),(1035,16711606441),(1036,1116993323036344440),(1039,8117378109641878962228),(1045,1842008535035191302),(1046,1396151622304153631),(1049,89464348020145289039216648),(1055,869294245697208374),(1064,1148546562806874247),(1067,9335178533160573698252),(1068,128657491894407),(1069,8855301951524280041616),(1071,1116972980930379896),(1072,77078356124919273377595554),(1073,1031424932129947781),(1096,38688024574643933399998493),(1097,1080963974248079414),(1098,107901352276055761768742960),(1099,3383639),(1100,3383607),(1101,28318010464902690997973752619012672195767316824068),(1103,4462669916623847844076646281920645),(1104,36573843420999817516859428),(1105,170428463505461),(1106,140204713017564),(1107,3383679),(1108,576530577600528439),(1109,576530575452987423),(1110,101712879157288),(1111,1067452075250319412),(1112,138549270151198),(1113,101165741293704),(1114,262470492037476332793191841836),(1115,140204712886460),(1116,16711614633),(1117,38690311993429820636045360),(1118,1121526062205304958),(1119,4501446939737518915604),(1120,2435051291319650533380),(1121,16175055068),(1122,136901546721392),(1123,1148557007965921461),(1124,306277763567206420),(1125,51681744683028),(1126,101716973256744),(1127,14093884495993535733819),(1128,1148557007965823149),(1129,828744803935584286),(1130,9076626847213796098183),(1131,2548021),(1132,9408668240540568117398),(1133,3416405),(1134,101709120978984),(1135,140204713017532),(1136,2801671),(1138,16711590057),(1139,101165808459909),(1140,1387144422915194909),(1141,16712081592),(1142,1720445434923434075),(1143,833251697265803292),(1144,8892199941622327484576),(1145,846777347407683748),(1146,16175038624),(1147,1387138925356941332),(1148,1139543212245614780),(1149,77077913407565104177053858),(1151,77078356138428975835119791),(1152,1139548159443738805),(1153,314468810017930061361778638892),(1154,76473782516625421978943650),(1155,1080983771162443888),(1156,7010591510957722353799),(1157,59848580340445931772117127),(1158,316949223900316223354356105245),(1159,1139548159443640477),(1160,76473192157747075364536482),(1161,101708449873960),(1162,833251696594714652),(1163,1044960471164190852),(1164,1053947328648847525),(1165,101712006660136),(1166,101716167950390),(1167,9335178533160036696237),(1168,1535756613347213332),(1169,2924885),(1170,3837377684774584614932),(1173,98966851551284),(1174,1044936279962443912),(1175,262463237744544753136515039236),(1176,316949223900316227203116556317),(1177,36574175475913290428973073),(1178,576527279736979476),(1179,66527433359380),(1180,70376864907284),(1181,1148557009375502556),(1182,3383655),(1183,9408668240540568174742),(1184,17114800312),(1185,17114464415),(1186,139104999612573),(1187,484579372508127609298420768501293839138852),(1188,1053956675370262688),(1189,9335137996364538290345),(1190,3383390),(1191,1143997327339405366),(1192,1139516820946288797),(1193,87421241950353),(1194,136901613240372),(1196,23019094084),(1197,132506722009224),(1198,10921215642752396894246),(1199,576530579479601183),(1200,1148557009711120606),(1201,1044936280432255140),(1202,9335106447525834768546),(1203,1144046255405473857),(1204,828762948898160788),(1205,1396149973036736550),(1206,9335106447525364908189),(1207,13134550210372281212969),(1208,3514711),(1209,16980222112),(1211,89464680070542517336350758),(1212,5132071146352543551684886922543254),(1214,1148555905367113890),(1215,1139543212849692877),(1216,227052842532902),(1217,262470492037476332790507159556),(1218,828761849185280148),(1219,9335097462319832473764),(1220,14093889002891697963059),(1222,14093889002893577035807),(1223,1396151622304055327),(1224,1148557009711120574),(1225,70377267453983),(1226,66499000599473590939918484),(1227,15976740414958695014438),(1228,1139511872942645421),(1229,101166412464276),(1230,792320314938127972792055103505),(1231,115759370103550851404333104),(1232,824251100920053800),(1233,544992734080311325),(1234,945894393560854487196217425982),(1235,5172640917321664286063109030035616),(1236,38690090808144070837764128),(1237,14093889002893577429086),(1238,139654889455711),(1239,572024230268092478),(1240,5172593863207279797479064707793044),(1241,1144050652847792159),(1242,6308986900),(1243,106115557138606),(1244,81921737293916),(1245,616564566577233645694397759519),(1246,38387859353240413409640479),(1247,2793542),(1248,828761849185173637),(1249,579414275845580449135289696413),(1250,596757828217272723707608170653),(1252,12581165904211053658180),(1253,7221164273386175812283920135528516),(1254,9335137996365948010660),(1255,101165808402565),(1257,8744625989032852431008),(1258,596757828217290738657282769056),(1259,3514462),(1260,1139543212447015088),(1261,70376865202270),(1262,139104060407987),(1263,9408708773487305965734),(1264,1139548160853319868),(1266,76471679362599595298521236),(1268,1022420481855627428),(1269,1022418282630906004),(1270,101165741252743),(1271,132507124932784),(1272,9335115476717939490980),(1273,76776087528783855735480424),(1274,5172640920948884651417298309390498),(1275,9408978989464948195503),(1277,316951037621217649612093259808),(1278,38387564029692099004989471),(1280,5132071146352543551689834926194838),(1281,1612349146718314534),(1282,130870942632534542473625632),(1283,67102172214685994126139542),(1284,7121271975400382398614),(1285,132504440086664),(1286,14899970205),(1288,38387564029692099004981277),(1289,631425893227562073486848860322),(1290,1135039057156775977),(1291,70729281719427358610702495),(1293,2547806),(1294,9335106449725394895010),(1295,101165808377992),(1297,10738196573),(1298,4722911454162846089248),(1299,77078097884006443725979810),(1300,1135039056150732865),(1301,631425893670432554441829171358),(1302,14942340133497141215263),(1303,1080962875139153972),(1304,1144014365272825887),(1305,1396151622304178207),(1307,1396149973036736553),(1308,16712081589),(1309,824257697989820468),(1310,7121271975400449630368),(1311,5132029054578151165235470724776096),(1312,76473671863186975331123381),(1313,27984953364),(1314,1148557009710989502),(1315,76472970796818191319736488),(1316,16711983288),(1317,1112492474403037348),(1318,13577380161132121882672),(1320,10920940896237092413448),(1321,170428463505427),(1322,139100838273117),(1323,869299739899117598),(1324,869298094457921700),(1325,76473782543651419803058348),(1326,10921215660898096906281),(1327,9408708773487305867414),(1328,981897982156210240),(1330,1144034165945630846),(1331,7674638256169058181253),(1332,22818824212),(1334,86441664383096057816629265),(1335,96718751587136349269319728),(1336,33853944744784538091667500),(1338,1396185707433091110),(1339,267426484283635801780595769380),(1340,1139516820879220884),(1342,1603340298196131876),(1343,1139542110049312935),(1344,69827109388319),(1345,111229919737759704090804272),(1346,402911936814869315272106374953688254005252),(1347,1612345847780728911),(1348,106115557138460),(1349,1396220891536703526),(1350,1139516820879220900),(1351,9335043396581295685780),(1352,990891432280416320),(1354,703169589535524665697258078220),(1355,76473671809121789301661864),(1356,89464347758918367367462917),(1357,100617461989524),(1358,1603340298196131908),(1359,14093889002892771704891),(1360,14831829012),(1361,24093073512),(1362,1148557009375109293),(1363,7121289989799294664879),(1365,1612344197237891113),(1366,1117025213370474616),(1367,1139543212245352635),(1368,855784545857093791),(1369,579421832443704358700487573558),(1370,2941239),(1372,1148557009912316094),(1374,101167352062111),(1375,57128534157826009028919432),(1376,9408965514404019552462),(1377,197366498385958),(1378,3383519),(1379,9408965512754818834591),(1380,17114800360),(1381,1396151622304153647),(1382,14966268008),(1383,828761849185075237),(1385,206716307021865),(1387,14899863712),(1388,13892845727),(1389,66194592298161547586437254),(1390,210564664803378),(1391,77078245493997728173392031),(1392,14966907014),(1393,101167217770629),(1394,12544614731971680378972),(1395,1139548159645024417),(1396,1139548160853319900),(1397,626468389160121850305187152031),(1398,626470506292979722898237571232),(1399,14899478621),(1400,11806776465076047544368),(1401,2793566),(1402,14093889002892973293630),(1403,455616644549184175261130735656),(1404,70126147029240945290018964),(1407,226507986247784),(1408,9408830375624912994344),(1410,1148539963522293935),(1412,132506990739632),(1413,708130115659372115452030607389),(1414,5132029052160299544022260554940576),(1415,824258248953741460),(1416,1603343596999450660),(1417,16175055008),(1418,186923352809492),(1420,8590925894),(1422,22885113960),(1423,9334921795541790883988),(1424,14899970241),(1425,1085489570752233617),(1426,122060555944017),(1427,1031427680908943508),(1428,14899970207),(1429,122060555935901),(1430,1396185707835744309),(1431,1148550411030347951),(1432,77077212210581484134981782),(1433,76473450475217251263070368),(1434,27649843304),(1436,2039991),(1438,122060556329120),(1440,14765654111),(1442,101166412464278),(1443,8121024582),(1446,70124671235665804878184584),(1447,1148557008569901229),(1449,188570405363762),(1451,9408979023553700946079),(1452,132505916407953),(1453,1695903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c1e7827108d1 0x223c2df8900879f 0x17dc150862b05ca 0xbcc52f446985fe) (w 0x11a623488271026 0x2932315c3470791 0x2462422c63504de 0x215616083c30bfa)) (q (w 0x212c3cd87f31051 0xfac0dd88b490cf 0x1eac3f9883a90d7 0x24ec487879e90ef) (w 0xe14171487b8bf2 0x5c500487f85e6 0xe040c382169107 0x5c17182e506f6))) (q (q (w 0x12bc2588982913b 0x8c54c48e38182 0x8c01481e291fb 0x249e17688388053) (w 0x16a20bc5f9082d 0x154439f4929812e 0x5d43b849578aa6 0xa144f2477182d2)) (q (w 0x25d61a382ff02ee 0x18aa12ec25d0d29 0xaea4bdc2ff02ee 0xdc24c5c18f0662) (w 0x14e41fb43718be6 0x8842b143f788fa 0x271e0ca87430576 0x21b43f182f313a9)))) (q (q (q (w 0x22724e8c017105e 0x20d42df85c905e6 0x274447c85710c12 0xf0a4e8c60d02ee) (w 0xbd43ad49d58706 0x21b217ac4890eb2 0x5c41787e31666 0x27742df889c8eb3)) (q (w 0x1e94179856715d2 0x27441a6834b0f32 0x23023adc1770eb2 0x63c44d4097812e) (w 0x212a44dc195052a 0x219c40a489d8c62 0x78411f859c90cf 0x2cc3de425f84be))) (q (q (w 0x21d22cec82f10e6 0x1b4c1f049d19276 0x1b4e21484b30e06 0x1e1a4f1c8f510d9) (w 0x5bc4f149e58266 0x5bc0c049e38f3e 0x24ec2fd87ab14ca 0x2a124f3c9e315d2)) (q (w 0x20a24fcc3310656 0x3d24ffc799069a 0x1f641c74a0185e6 0x972507c017070a) (w 0xd24421425d84ce 0x1f9c41888810f42 0x12fc3cf4267802e 0x159c29c850e9433))))) (q (q (q (q (w 0x28d625f87a49443 0x77a526c4bf0f31 0x1a5412e82391182 0x210211cc1110c7a) (w 0x21b2527c84707ee 0x206c41787e30a0a 0x284c1614505802e 0x298e17682a114bf)) (q (w 0x772069c40301a5 0x29ae088892f0472 0x123424784290be9 0x1f1c25f878e94e7) (w 0x46608c83ac94f7 0xc6e166831b0e7d 0x4a2542ca911039 0xa6c18982cd0632))) (q (q (w 0x6fc460809304ba 0x121c2fa842d0bb6 0x211a049c1110c7a 0x4a642588411276) (w 0x211a166c7591081 0xbcc14143139442 0x2404094884c8633 0x5b41cf4759903e)) (q (w 0x1fe43d5883b1112 0xe3c522439f802e 0x1fb441a85710baa 0x5c2fc8ae90c0a) (w 0x2a4e14b825a9523 0xccc4748153075a 0x1c0c52284b306b6 0x20bc34f869d0baa)))) (q (q (q (w 0x12b454888690b3a 0x21c41fb88869533 0x125c1f484491532 0x1ab436584c30222) (w 0x2c543a388970ea6 0x123c1ed848d0852 0x2a662ef874911b6 0x2a4441786c10f79)) (q (w 0xca40f389f09553 0x22240f3c56711f2 0xf6c54c888f10e6 0x1ab4246848f095a) (w 0x177c3a488db0ea6 0x278e54889e29533 0x2ade06184c3095a 0x16242d1896d0c19))) (q (q (w 0x17540b7896109da 0x20bc436879f1432 0x1e822d1c0170fc6 0xc7c47d4abb897e) (w 0x8ac2e08a2712c2 0x14e45108507030a 0x5c2fc89e10ace 0x28d41ed84c311f7)) (q (w 0x30c26185a31522 0x2c4a2d1cab70912 0x30c3d484c302de 0x168c51ac8871443) (w 0x2a642ef874911b6 0x17ec53245a38fd6 0x13b43028471156f 0x159c25f816f08f6)))))) (q (q (q (q (q (w 0x223c43988890f56 0x130c54c80c30b46 0x1b7c069447b8fd6 0x158c53883330e56) (w 0x2c544c582bb0a02 0x158e0ca848d0e86 0x140c2d1c1690f1d 0x10c20e4a719626)) (q (w 0x1044415841d892e 0x29c454cc4cb098e 0x654261811107ba 0x236c17a4a718186) (w 0x1b043e142f58e2a 0xf745388a99106a 0x29f4261811105ea 0x1a443a48715032a))) (q (q (w 0x177c3a388970ea6 0x1c542b182f5946a 0x1d4c356874911b6 0x1b0608887eb0bbe) (w 0x223c44485030f55 0x11ec2b180c30d82 0x1d4c35687eb0222 0x177c3a4871511b6)) (q (w 0x23a454983ae88f7 0x1c6c38184b30666 0x21f2360c69f0d3a 0x1b04434887503ce) (w 0x262c25683db0852 0x1b4251ac48d091e 0x9b40ac4a71818a 0xac438d83af0762)))) (q (q (q (w 0x5bc2d14159831e 0x30c549cb130b47 0x2ba42fd87ee9533 0x2c8c276878308e2) (w 0x130c54947ef8ee2 0x28d406184cd0fd6 0x1fac26284c90c62 0x1ab43a488db08f6)) (q (w 0x4442ef87530d96 0x108459e89069527 0x5bc43a8a7115a3 0xe256ac0c30f4a) (w 0x42456a848915a2 0x36c25f816f0296 0x1fb441a87a50f86 0x13342618a9310ea))) (q (q (w 0x18c451a80c30172 0x11ec3f584c50992 0x1b2c356874911b6 0x5c08885df0ea6) (w 0x1c4408580b69527 0x172c03182d70726 0x1fa407980f508b6 0x29c4210853907ee)) (q (w 0x183c1d182ad07b6 0x221c438887d0172 0x5c0b480c30f52 0x1224256877e8217) (w 0x221c4f981690216 0x28d454989ad1072 0x1ab436584c30222 0x177c3a488db0ea6))))) (q (q (q (q (w 0x1fac26484c50c1e 0xe6a085c47b0c62 0x191416bc4110a02 0x29f420e80c5017e) (w 0x132408581950ac6 0x1fac088847b098a 0x236c3a986ad0d22 0x1d1c44b87490e2a)) (q (w 0x5dc420410b8bbe 0x2c4a0f3c1e7059a 0xf6c0f3884b02ee 0x21b45488888859b) (w 0x12b4166839b910e 0xb36261848d091e 0x291446f85d513fd 0x167452b839f0ace))) (q (q (w 0x23ec1cf445b8816 0x10844f38a19006e 0x116c26584c70da2 0x99c06284c30222) (w 0x99e51083db0186 0x211c41a83490f49 0x116e00b88890fda 0x28821cfc39f1099)) (q (w 0x99c24484ad13c6 0x30c1cf84c308b6 0xbcc5754267859a 0x211c41a87c302ee) (w 0x79e00b81e70fda 0x11c4026c04d029d 0x13b41c180db0906 0x20e444388b10f8e)))) (q (q (q (w 0x12b41ed81e71096 0x1d6a0f3c48d091e 0x1f0c3d280db097e 0x30c54c8847106a) (w 0x27140c382de859b 0x1ea406d82f30706 0x20e444388b10f8e 0x79c06182cd1096)) (q (w 0x5c2618267099a 0x271c31e872883cf 0xadc28083df0532 0x99e0ca848d091e) (w 0x99c06182f5073d 0x79c44b8195083a 0x1fac3a386910216 0x1ab43a488db0e2a))) (q (q (w 0xb3608885df0ea6 0xb3426284c905ad 0x29f420e82671056 0x44408581e7032a) (w 0x1d4c35686910fd6 0x225c3a4871511b6 0xeba085c5df0e8e 0xccc48684cf0272)) (q (w 0x1a5c38480390d82 0x123c58a898b0852 0x9bc0248845091a 0x10ac2d041e78c6a) (w 0xb3636882678846 0xb5e26380c50092 0xbd601c842f0dad 0x12426382d70912))))))) (q (q (q (q (q (q (w 0xca457842d78186 0x17e445b85d50c4e 0x9bc59487c90f6a 0x1eac0598798873f) (w 0x130c1cf84bf14f6 0x126c17a439f8186 0x95431442f58092 0x36c0b7814f0b26)) (q (w 0x20e43d487c7072e 0x44416b839f111e 0xe7e061826f0986 0x10ac2978331075d) (w 0x12404485a10c2a 0x56420e445b84de 0x104434f86771056 0x1224262845b0846))) (q (q (w 0x30c16b82f5073e 0x18d4422804903ce 0x1b2c3f5811104de 0x236c3a986ad0d22) (w 0x1ce43a388970e92 0x12608585df0e9e 0x17540acc3851489 0xb5e0c986d083cf)) (q (w 0x5dc586439f8576 0x21343fc883b05e6 0xaaa22dc017116e 0x212c41c838505e6) (w 0x22d411b845b111e 0xe7c194832f066e 0x12b408884cb0072 0x24bc28c42ab8852)))) (q (q (q (w 0x63c2dd8299052e 0x15dc15d82b50326 0xe7e45b86290652 0x36c220827b0099) (w 0x1f243e7817705e6 0x295c1cf87f91076 0x5c26181110816 0xe2c2e4887e809b)) (q (w 0x20e43e385d501b6 0xaac026888f1096 0x13621484ad127a 0x21f441881770631) (w 0x5c3f388811086 0xaae157873e84f7 0x12342478b150099 0x12fc45b404d84f6))) (q (q (w 0x1754157c9ff0f32 0x5dc1d24319948a 0x295c18c883b0f56 0xdc48f43198816) (w 0x17545228385141e 0x13aa157c2af0bf2 0xe7e0bb838b897e 0x1084157884d0f56)) (q (w 0xc6426584c70da2 0x31406184c30222 0x6240c382e0874b 0xe1417985d50692) (w 0x223c42588390f52 0x2c844264349802e 0x12b401c8421055e 0xe9426584c70912))))) (q (q (q (q (w 0x13406183490632 0x164c261811104f6 0x1d4c35687470fd6 0x42c2ef874911b6) (w 0x1aec1bb404d8092 0x154c10181ff0a9e 0xabe25980390dfe 0x13b423285790439)) (q (w 0x4443db81690633 0x132426284cd0986 0x1314261831886ef 0xc6608881770992) (w 0x153c2cc81771649 0xc641bb43a58a9a 0x63c19b82ba8633 0x12b4214831886ef))) (q (q (w 0x1d2446d848d091e 0x1242ef874f0e72 0x42c026862f0fd6 0x132426286d08633) (w 0x2cf4530445b818a 0x210c261845b0842 0x11ee26687b702d2 0x118c050805d07a9)) (q (w 0x15dc239808702be 0x9c453085990efa 0x1084217842504b2 0x11ec24482af05ea) (w 0x36c0a58109020e 0x1edc3cd803702d2 0x44441487d91086 0x131426688a70986)))) (q (q (q (w 0x5c06180b90992 0x21e55d83a480bb 0x25441e383830f1d 0x1e62050c17705e6) (w 0x168412c80a1073e 0x130c22d84230856 0x2aca0afc0c3099a 0x11cc084810700ee)) (q (w 0x1dec2768131026a 0x2843da89ff0f32 0xbd4210825904e2 0x57c24484ad055e) (w 0x30c02e808702ee 0x130c08883190172 0x1d1c453874911b6 0x1242ef874f0e72))) (q (q (w 0x1fac26484c5099a 0x5c085804d0c5e 0xe0c0be82de80bb 0x26b44f988b105e6) (w 0x18bc02e884b1072 0x124026860f099a 0x12608587eb0986 0xf7c21f82990c89)) (q (w 0x12342478743056e 0x112424b404d832a 0x136088804d00bb 0x1584043c29714d5) (w 0x13cc270849f0e7e 0xf7424b84490822 0x20ac05f80c514fa 0x1d2446d8715009a)))))) (q (q (q (q (q (w 0x65420e81110d5a 0x1d4c3488747112e 0x126c25940a18bbe 0x1c1c05084890a02) (w 0x107402680c31056 0x4440858049032a 0x1d4c35686910fd6 0x225c3a4871511b6)) (q (w 0x1d4a024c5df0e8e 0x12602485df07a2 0x189a026c3131081 0x1042050c5d5070a) (w 0x42e088882b00ba 0x125a0afc1bf0a39 0xeac0a984cf0aae 0x24fa0bec8a7112e))) (q (q (w 0x20a442682ed0e8a 0xbcc4ef42af902a 0xc4c2fb88128627 0xabe1578469129e) (w 0xfa441f83f71041 0x35c2aa87108627 0x204a18cca3b01ba 0xc4c18c883912f6)) (q (w 0xfa41e78a4f0a0a 0x78c12c86970dca 0x5f415784970222 0x225c259812502a2) (w 0x1c0c34b8709095a 0x6dc08881e30d3a 0xc5c18e831503be 0xb40128027053e)))) (q (q (q (w 0x1b3c1f080210006 0xa4c088869f0d26 0x1ce43a9866f0d22 0x10a41ed8b150e9e) (w 0x1d2446d848d091e 0x24f42dd8a870bbe 0x1efa092c0490fd6 0x1814266888301b6)) (q (w 0x23e42b38881069e 0xbb43f384c30b5e 0x18bc1d2417d802e 0x21d4422884304f6) (w 0x1ce424684ad02fa 0x130c3a4874f11b6 0x220213dc87d1062 0x177a189c8750b5e))) (q (q (w 0x1fac40e886904f6 0x49459a427b8092 0x3fc32f412584f6 0x96c0808a9484f7) (w 0x77c0f181bb04ca 0x19140168025004e 0x1c24267815304f6 0x1a7c34b84110072)) (q (w 0x9bc17a43158852 0x21dc43d8aa903fa 0x7f625684c30222 0x1fe441d82ed1105) (w 0x2a441cd871d15d2 0x44402e8314862f 0x9b40ab8082862b 0x10a436840838c62))))) (q (q (q (q (w 0x2a7a18ec1110633 0x99412d85150e36 0x940f181df092e 0x18c434f831d005a) (w 0x1a443a38897114e 0x1fac26485df0ea6 0x1d4418a84290222 0x225c3a9866f0d22)) (q (w 0x2c54092874712ae 0x236c246848f0fd6 0x1b4212dc5df0e92 0x2052000c00100ba) (w 0x566413881302b2 0x56415089011051 0x20e20acc5c90b8a 0xabc0ac88250542))) (q (q (w 0xb401281df036e 0x133c13d86450042 0xb8a0acc4c30222 0x36c17989dd0b7e) (w 0x1ecc40a86050706 0xc62157c813115e 0x1234088874712ae 0x1d2446d848f162a)) (q (w 0x17bc48042e38bbe 0x20cc52782af0e7e 0x9424b83e9079e 0x1d3c39c82e3005a) (w 0x56426686e507b6 0x104401c86970e12 0x225c4ab84290002 0x123425681110e8e)))) (q (q (q (w 0x1d2446d848f162a 0x177c3a887530d22 0x53c02782e8855f 0x212c458838301b6) (w 0xabc41288390f8e 0xe43848159099a 0x12b426186970822 0x1234214800104b6)) (q (w 0x1d2446d848f162a 0x225c09289570ea2 0x177c3a986910e8e 0x17408887eb0092) (w 0x1fac2ef8747112e 0x4961ad80c8809f 0x9bc31a8a4505ea 0x2074409881f0baa))) (q (q (w 0x53e25684c3104e 0xe405e88e111c5 0x96e4f1854a82b3 0x20c40bec17d10e9) (w 0x96c258815910d2 0x126c25684c30222 0x12c417a425b8996 0x9bc31a8159055f)) (q (w 0x225c265825b108a 0x1ce40a7849b0e8e 0x177c3a986cb0e9e 0x36c18b425b8222) (w 0x1674548883b0f92 0x48c08f875485c7 0x9bc31a81fd023f 0x53c12d82e3108a)))))))) (q (q (q (q (q (q (q (w 0x1d4c36584c30222 0x12b42ef874f0e72 0x35c06e87108247 0x6bc4c281850c92) (w 0x223c49382a112d2 0x5c41288711072 0x12ec15487a2829f 0x209c40f8821096a)) (q (w 0x88429741af802e 0x2241d7859b0846 0x15dc0d7826f0c6a 0x1754313862306b6) (w 0x6be41388130bf2 0x131c26580011305 0x1f9c189883083fb 0x82c4364221802e))) (q (q (w 0x230c444425b9522 0x130c05c814f04b6 0x132c01586d084b7 0x23ec10542e3898e) (w 0x1fb41768a5e85d3 0xba600b82a105d2 0xba441788fb1069 0xc4e22c85aa85d3)) (q (w 0x14e423e83f714ca 0x21cc44484b50ace 0x96c171842105d2 0x53c26181110442) (w 0xb8a12dc3db0172 0x2114137863504ce 0x132c26381af04b6 0x1d4c36584c30222)))) (q (q (q (w 0x48c244874f0e72 0x1d2446d80b9029e 0xf6c17441af8bbe 0x96e05c814f0eba) (w 0x2224174c1691625 0x96e12d83158f92 0x2cc31381250f1d 0x17d2092c5f90baa)) (q (w 0x4943cc80bd02f2 0x1b2c08885f9128a 0x49601585df0ea6 0x36c4b48a5d01e1) (w 0x20ec3e482ed02d2 0x3c4133812481e3 0x1d7412d826f0c6a 0x130c0918489035e))) (q (q (w 0x1d2446d87530d22 0x53c2ef874f0e72 0x79c40a40f18172 0x2132091c8271026) (w 0x25d441487d914c6 0x130c0a780f10246 0x2082078c0170172 0x5a426181259626)) (q (w 0x444166414f8f66 0x47c17a40298052 0xa613780290912 0x1a44088881d029e) (w 0x1ce43a488db0ea6 0x131426685df0e9e 0x47e07886310992 0xac0a7c1110da1))))) (q (q (q (q (w 0x6be0c6841c82f3 0xbb4054878512d2 0x2e4088820312ae 0xba43d24203912e) (w 0x1dc44f2425b8f1e 0x2f432180830fde 0xb140c6841d04b6 0x2e408882ed0fe6)) (q (w 0x1d1c44b87530d22 0x141a133c2a10bbe 0xac13342cd8b8e 0x60c0cf81e284cf) (w 0x194c041849700b6 0x63420e86370c86 0xbb412d82c5017a 0x1b2c05c84c30222))) (q (q (w 0xa8431884cd112e 0x1d1c3a986910406 0x130c13384bf0bbe 0xac10181790842) (w 0x1d1c26684c50992 0x16e2ef87530d22 0x5e641a82e90f69 0x16e26684c300b6)) (q (w 0x96c0c1c0bd11c5 0x1fcc162818d083a 0x44415080b905da 0x1d1c44b87530d22) (w 0x177c3a488db0912 0x67c0be8868833f 0x236c24484ad0986 0x130c0bc85df0e92)))) (q (q (q (w 0x3c426484cd00b6 0x2114014405b823e 0x1a44088863100b6 0x1ce43a488db0ea6) (w 0x132426285df0e9e 0x36c500402981e2 0x204c3d988151256 0x36c325405b8172)) (q (w 0x20a43db82ed023f 0x16e05c805b12ea 0x16a0bccacf0839 0xa607884cd0052) (w 0x20e43e38927023d 0x3c42668029104a 0x13c02487eb0172 0x18142328a828053))) (q (q (w 0x17e4137863509da 0x2892027c827103e 0x9bc537805b8242 0x20c3bc8b231042) (w 0xd9431880390d3e 0x1ecc0b4804f0992 0x1ae436584c30616 0x2074256874f0e72)) (q (w 0x12342478429162a 0x177c3a9874911b6 0x7f414e827a809f 0x13c590881481e3) (w 0x123425684c30222 0x13e2ef874911b6 0x1d4c0bec6b90615 0xc331419f8bbe)))))) (q (q (q (q (q (w 0x2a14000803901e2 0x1a4426684cb033e 0x1d443a388970ea6 0x123c21484ad162a) (w 0x177c3a488db091a 0x1124226815e81e3 0x21a442289d08407 0x57410187cf0f96)) (q (w 0x1d3c39c8747127a 0x2a1410187ca84cf 0x940ef427b8222 0xba63eb8645005a) (w 0xc5e20882f5837e 0x132444b81110002 0x25ec17f8854863b 0xa4c0b483471202))) (q (q (w 0xc744ab87bf1086 0x1ae4027826704f6 0x1d1c49e87530d22 0x123c21484ad162a) (w 0x177c3a488db091a 0x13e00b811101e2 0x1d1c44b805d0f95 0x132418b426790fa)) (q (w 0x13c43e800104ce 0x123c58a842901e2 0x1a4435c8111091a 0x225c3a488db0ea6) (w 0x1112000c5df0e8e 0x12ec25a84ef08d6 0x205449580171642 0x4e409d8096809f)))) (q (q (q (w 0x10b416985db0126 0x7f40df83ed0846 0x4444638559017a 0x13c32d866f0d72) (w 0x225c2668497033e 0x177c3a986910e8e 0x24e000802b0986 0x25e3fc84a91099)) (q (w 0xbfc0bb89b10785 0xbfc14280f1802e 0x25c5278139868e 0x1df41388a508277) (w 0x13bc1fc817500b2 0x12d409c8a6108d6 0x24c25d813b012e 0x125c027809707d2))) (q (q (w 0x1d4c3488747112e 0x2e4266819f0bbe 0x24e1ed84c30002 0x1f9c421834701e1) (w 0x231c25885588273 0x24c24484ad02b2 0x67c02780970272 0x1d2446d84c30222)) (q (w 0x132c26680010172 0x177c3a38897098e 0x176c03d8094809f 0x1643c58a15014e) (w 0x11c07d847f0e22 0x10b41fb823509de 0xf6c01582e30846 0x1d4c32d86910986))))) (q (q (q (q (w 0x225c24b83e90172 0x21c443e85df0e8e 0x24e41282ff02ee 0x12c4544834501e1) (w 0xbfc049848902b2 0x20944d6830b1096 0x132c263804f10fa 0x1d4c35c8111026e)) (q (w 0x1d1c44b874911b6 0x13e00080b90bbe 0x6f4021c0430c25 0x6f402184968127) (w 0xbd2021c67b0c76 0x103c08e86830126 0x1ae40888093880a 0x1d2446d87530d22))) (q (q (w 0x18a204ac02b0bbe 0x146c2bb85bb1516 0x125a078c1bf02be 0x225c02487eb012a) (w 0x1f5a04ac5df0e8e 0x1c24021811d837e 0x1fac0888095099e 0x1d4c34886b90092)) (q (w 0xac2ef8747112e 0x177c3a3893d0406 0x124014804f0002 0xabc3e540438fd6) (w 0x126c422826f0c6a 0x16ec1b08214812b 0x2540df82d105a6 0x1124267870b0dba)))) (q (q (q (w 0x1d1c49e87530d72 0x126c2ef874f0e72 0x1d2446d8489092e 0x1d1c44b8111009e) (w 0x12401480430bbe 0x10e01485850fd6 0xc9204ac097104d 0xfb43eb800d0126)) (q (w 0x3c40158111037e 0x2e404a893d0986 0x3422480f0801b 0x2e449e84c3012a) (w 0x24e00b837e801b 0x252204bc017042d 0x5c1be4139802e 0x56600b896c8277))) (q (q (w 0x269a0afc0170675 0x5c4e1419f802e 0x80e00b891883fb 0x285a10ac017071d) (w 0x5c50e4217802e 0x9c600b896484cf 0x284a13dc0170721 0x5c32442af802e)) (q (w 0x5600b801485c7 0x244217ac017147d 0x5c00d4317802e 0x7600b801c8037) (w 0x16ba18ec01710a1 0x5c0334325802e 0xcee00b89f480cf 0x9f21a2c0170b49))))))) (q (q (q (q (q (q (w 0x5c576427d802e 0xa0e00b828286fb 0x2412129c01704a5 0x5c430437f802e) (w 0xe4600b8568871f 0x52a1cdc01710b1 0x5c310414b802e 0xa9e00b82a6873f)) (q (w 0x2c7a00bc01712f1 0x1f9c3df884302d2 0x1afc12f8378874b 0x1094387829b0046) (w 0xb4c1688665085e 0x112447187cb099e 0x6fc07887d711c2 0x12b424d8a850eb2))) (q (q (w 0x25400685f90912 0x1a4435c84c30222 0x225c3a488db0ea6 0x1d3c39c8747127a) (w 0x2e4021804f0bbe 0x1fac02480290002 0x29d412e400d83aa 0x44431e88c103b2)) (q (w 0xb1c149867e8047 0x7740c6804d068e 0x108c21580230c36 0x1d3c39c83a50822) (w 0x131405c8043009e 0xba41ed800d0992 0x238431b86790c26 0x1f5c0888747112e)))) (q (q (q (w 0x401581bf0d72 0x1d4c34887eb0092 0x1360ea80290bbe 0x108c215861b0249) (w 0x13440e892b0822 0x1a44261811105d2 0x10c024874f0e72 0x1fac00684c9098a)) (q (w 0x6fc47087530d72 0xa42ef8747112e 0xe9440e404d83aa 0x122447e86650306) (w 0x6fc3eb88e1009a 0x10c05c800d0992 0x1243f58001009e 0x1d4c34886b90222))) (q (q (w 0x1d1c44b874911b6 0x360ea80290bbe 0x1de2026c29b0635 0x16407d40959646) (w 0x238431b86790c26 0x1a4444b87d711fa 0x177c3a987470d72 0x13c45881bf05fe)) (q (w 0x2e401488251096 0x75408880490fd6 0x5439d400d801a 0x1fac0008028809f) (w 0x600681d50092 0x2006c26f0b41 0x18f2000c1d50086 0x10e36d802983de))))) (q (q (q (q (w 0x31e06384f3032d 0x31a078cb131069 0x25d409140c78cce 0x78a092c8670692) (w 0x251c11184671252 0x2040c884e10e6e 0x17cc50181bb10d6 0x13cc0ad86a10c22)) (q (w 0x195432b86770dc6 0x131436d84110d26 0x125c2248125099a 0x123405c80bd0152) (w 0x236c38a8897127a 0x1d243a386910cb6 0x12400485df0ea6 0x7543f584c30222))) (q (q (w 0x2600083dd07be 0x1e443ae89750815 0x48e09188248103 0x20426584c70085) (w 0x132402140818222 0xf740048081098a 0x44402487eb07be 0x1d1c49e800103aa)) (q (w 0x1d2446d848d0172 0x1d2446d84890bbe 0x90416940098bbe 0x13cc22981bf009a) (w 0xa1417a4081927a 0x5a456c8a60824b 0x1d1a0adc4b50976 0x2b4c3a986b90102)))) (q (q (q (w 0x132c26386da8103 0xf7408886bd0102 0xf7c08e893d0052 0x1d2446d84890222) (w 0x2b4c3a986b90e8e 0x2063f580090002 0xb4c0c883731205 0x1d8c0de841d0536)) (q (w 0x131426486db0c7a 0xf7c1ee811d0102 0x1a4446d88970912 0x1d4c3a487470d72) (w 0x4443f5800915a6 0x8d438840098002 0x1f9420f80dd01ae 0x20617f85f702ee))) (q (q (w 0x213417682af148d 0x2043ec884b1052 0x2425684c30246 0x1fac024800109ea) (w 0x32c386408183aa 0x5a42558ae301ea 0x20a43db82ed01b6 0x2042668b21102a)) (q (w 0x7543f584c30092 0xe72040c009095a 0x2aac0f781e5032e 0x1d4c35c811109e6) (w 0x24f43a4871511b6 0x4760008ad30e8e 0x1fac004849b0102 0x5bc47387108013)))))) (q (q (q (q (q (w 0x249c06387a9014e 0x7bc3224081904a 0x104446a8081017a 0x131c15085d50db6) (w 0x20e444789270996 0x1243f588250f22 0x1d1c49e87150222 0xf741ef848d0172)) (q (w 0x177c3a488db0912 0x1eb2040c00103aa 0x2344273860508fa 0x36c05a41238bf2) (w 0x1f2415082ed016b 0x7439841919076 0x88e1cd81d9802a 0x1ed40b4894315b2))) (q (q (w 0xb140c282ae846b 0x8d415082ed0586 0x64409184b50976 0x105c05e80288323) (w 0xf7c2468747127a 0x12241ee84cb0db6 0x42ef874911b6 0xa608887eb098e)) (q (w 0x2614162818504a5 0x130c01482a105da 0x236c24680b90fd6 0x18f2014c5df0e92) (w 0xbb405e82c5035e 0xa441d88770542 0x64426584c70db6 0x13d43f584c30222)))) (q (q (q (w 0x1d1c44b87530d22 0xf741ef848d0172 0x177c3a488db0912 0x1f82014c0810002) (w 0x10a0c8c46508fa 0x13bc0b78797017a 0x131c4b085770322 0x209c3ae85d50996)) (q (w 0x12404080291026 0x24f43f584c30222 0x12343a787390e8e 0x236c24483dd07be) (w 0x75400485df0e92 0x27cc32540298002 0x209441c8927135a 0x11942bc87c08087))) (q (q (w 0x12fc47a84e9106a 0x1d3c39c84c30f32 0x13343da81690bbe 0x11fc27740818fd6) (w 0x204041877b035f 0x133426187b502d2 0x12241ee84c90d3e 0x18c40218111098a)) (q (w 0x123405c80290c1e 0x242ef874911b6 0x7543f580490002 0x2f405a878e8103) (w 0xb140c6841d0c7a 0x20415087f305da 0x225c3a9869109ea 0x1b6c26683df0e8e))))) (q (q (q (q (w 0x131424483dd0992 0x183c31880430222 0x236c24680b90052 0x400485df0e92) (w 0x2060ea87eb0092 0x20c39d80a7018d 0x3cc3bc806300d6 0x1ecc06d816912a6)) (q (w 0x1b6c34f80811026 0xa426684c50992 0x123424480b907ba 0x408880490fd6) (w 0x177c3a4871511b6 0x1c42014c1d50012 0x5bc47380f501ae 0x1ea40f781828103))) (q (q (w 0x408888d50102 0x132c2ef8747127a 0x2062ea80b90fd6 0xfa41fc873307f9) (w 0x1c4424b806b016b 0x29e36d863d014e 0x15448b873307f1 0x7bc053800f00c6)) (q (w 0x123c1ed83df07ba 0x132c15085d50102 0x1e4441c888f124e 0x427a81110bae) (w 0x24f444b874911b6 0xa424d85df0e8e 0x3e0ea80490fd6 0x13d426181231075)))) (q (q (q (w 0x11341c34081895a 0x12c43e540a78892 0x202407084ea818f 0x94c0c28187058a) (w 0x61e17682a111a2 0x44405c81790305 0x1d1c44b87530d22 0x2d424b41798bbe)) (q (w 0x8d60ea8781016b 0x34439680630169 0xf6c0ea82350196 0x61c43b8179091e) (w 0x20415082ed014e 0x427a85d7001e 0x24f444b874911b6 0xa425685df0e8e))) (q (q (w 0x139a007c7eb0986 0x17544b085770322 0x3c4128813104e 0x1d3c39c84c30092) (w 0xa425680090bbe 0x10a007c1d50fd6 0x20641287a9019e 0x20c3c5806f1165)) (q (w 0x27cc04084b10d3e 0x209441c8927135a 0xa424d81110092 0x7543f584c90c1e) (w 0x206004800f0c62 0x9bc048805b075d 0x2a6c108879880b7 0xf740c6848f0172))))))))) (q (q (q (q (q (q (q (q (w 0x1c5446d80390a02 0x44402d87ea8123 0x1d4c36587490002 0x18c42ef874f0e72) (w 0x1dec591883480b7 0xa843c080fa816b 0x27b43c3417985da 0x34447a87c30e5e)) (q (w 0x2d417681790196 0x1a7c041877100b6 0x130c08880910962 0x177c3a4800109ea) (w 0x1334014849b095a 0x3c0ea87eb0992 0x2082048c0810012 0x178c217800d0a06))) (q (q (w 0x252006c0390f2e 0x16c34f88210106 0x1ecc0b4800d0962 0x132431880810122) (w 0x12b424d800f099a 0x130c08880490052 0x1d3c39c87490fd6 0x360ea80090bbe)) (q (w 0x74388400f823a 0x11ac1cd80150053 0x1f5c332405b88ea 0x20608881bf03de) (w 0x228401dc6430075 0x2992041c1bf03de 0x202048c47508d6 0x24f43a986b90092)))) (q (q (q (w 0xf7c246800d0e8e 0x177c3a488db0912 0xb4a040c00103aa 0x114c0df85770886) (w 0xd7404140958986 0x9bc31a80c906c2 0x130c0888095062a 0x1d4c35c86cb0fd6)) (q (w 0xf7c0068747127a 0x20405e80010912 0x177c3a488db091a 0x131c00740818012) (w 0x472007c7eb0102 0x343f5800f0936 0x242ef800d02ba 0xbfc0bb82f48013))) (q (q (w 0x114c110400d8fce 0x1d3c49e8739108a 0x3442185df0e8e 0x427a87eb0986) (w 0x754024881d0a9e 0x20c2006c00910fa 0xe940bc8631074e 0x154c27a848d0172)) (q (w 0x3e3df81690a9e 0x2c8443a88451085 0x1ce400784ad11ea 0x1d1c3a788db114e) (w 0x1efc0b485df0e92 0x207443e800d099a 0x12426180010012 0x2962000c1d50fd6))))) (q (q (q (q (w 0xa8412981a10686 0x3607f80aa8013 0x1d8a007c001101d 0x2064158049852a) (w 0x20e038854512b5 0x1c450583e9092d 0x256c1e284e6812b 0x2be2055c54508fa)) (q (w 0x13a05ac1a90a76 0x24a064c01d0036 0x4761e183c904fe 0x5760c481850589) (w 0x2e40bb83091335 0x3e126800f02f3 0xe5c46c85c90c4d 0x133a0c4c5d501b6))) (q (q (w 0x212a0c8c403080a 0xcf41c8400f801e 0x5400e86e083df 0x11ac11ac39b0423) (w 0x2c844b984ef096a 0xf1a120c00102ee 0xd2c19e80930722 0x5dc4cd425d823a)) (q (w 0x4760bb811c84bf 0xba61848347050a 0x93217ac17704b9 0x130c007824102f2) (w 0xce42fe8a5a82f3 0x9d44cc8391062e 0x9061a3862b11e2 0xf241e1837b0721)))) (q (q (q (w 0x99c1c88a3c8637 0x9ea1a1c31b067a 0xe645974349958e 0x1714161837384e2) (w 0xde62fc8aa50692 0xf2a1cbc4f309f9 0xa8c515439d855e 0x7944c142a38b8a)) (q (w 0x1bec46d8715038e 0x18a424b835b0dea 0xf9c1fc858d07d2 0x12d425d84e514c2) (w 0x210427980710246 0xb0c0d481a704e2 0x132c26382a3058a 0x20f426181690f6e))) (q (q (w 0x1ffc3ec839d1052 0x2d5c13d43a58002 0xa8c0d0843b090a 0xb2446f86090b8a) (w 0xe742fc8b270586 0x2f41d2899a84f7 0x1ffc4a2879b0182 0xe9605c85f90002)) (q (w 0x30c3cd80371419 0x130c1d28815074f 0x5e4007884d049a 0x236c1d3848c874b) (w 0xe9433685df0e92 0x130c000800f02f2 0x6a429f8af8801f 0x125a1d2c87102f3)))))) (q (q (q (q (q (w 0xd8c4c78a530c02 0x266a1d3c7cb0822 0x131c3e383ab82d2 0x203c41c805d074e) (w 0x2e4003800f0002 0x1d1c44b87530d72 0x1d2446d84890056 0xe921e7c9350bb2)) (q (w 0x12241ee83db0172 0x41e7880f11b6 0xe9649a85d90e92 0x41d28303101d) (w 0x5400d8028874b 0xf3e44b80948053 0x28a440785df0e8e 0xe960078001074a))) (q (q (w 0x64444b805d074d 0x1763878295105a 0x1a8424b851305a1 0x20414a805d093e) (w 0x1ae40038839104a 0xac3a388970ea6 0x1d2446d848d0912 0x17600783a50bbe)) (q (w 0xfc164823104a5 0x35c3888013034e 0xa842ea88d501ee 0x2ac514401380e2) (w 0x1c400980b9126a 0xbb4000880f07b6 0xfe0388a0a8027 0x1d242ec80951451)))) (q (q (q (w 0x122437388db112e 0x3c26184f50026 0x1744478001101e 0x21c44dc83d28027) (w 0x4407805d0026 0x19f419187a88027 0x236c24680b90186 0x4c2ef88250e92)) (q (w 0x402e82cb101e 0x1762c482708027 0x69e29d85670a1d 0x5a44a18ad90469) (w 0x132c26383a68463 0x12ec11887b1046b 0x48c35c8897096a 0x1ff42ef87530e8e))) (q (q (w 0x3c26180011022 0x2bfa118c1110026 0x125c41a88970c6a 0xfe420083e90a8a) (w 0x1c44cd812309ca 0xe9618183db1076 0x1d1c053c93d014d 0xeac3c743d18bbe)) (q (w 0x266c27283f887ab 0x13d4181812300e2 0x1f221fbc3e90172 0xfdc24b44038756) (w 0x100c2ef8747112e 0x225c1e883a7098e 0x177c3a987470d72 0x3c26180b9074a))))) (q (q (q (q (w 0xc0c1ed81110026 0x13d41ee83df0462 0x3fc31e4231849a 0x3fe25086db0f96) (w 0x8c61188b1d0911 0x171415183991489 0x57459382c504e2 0x7340fb424d8352)) (q (w 0x20d44f0853b04e2 0x1cc431a801900c2 0x93405c80d1126a 0x20bc2fc81a9054a) (w 0x441d87fd1226 0x125a00cc2ad0746 0x5d40d743a58d02 0x10ac2d082730eee))) (q (q (w 0x23ec40583a50846 0x6be40283db0986 0x6ba1ccc3991661 0x17e44a28795017a) (w 0x1d1c44b80011022 0xac2ef874f0e72 0xe96181824c835f 0xca449883ab0f79)) (q (w 0xe944a2827b0f3e 0xc0c0ae83a30bf2 0xe9c0bc8872874f 0x2e426181af0606) (w 0x23ec405417987b6 0x21b20d7c811100a 0x259a1d2c3a5012a 0xc0c1d28873016a)))) (q (q (q (w 0xf6c0bc8635035e 0x225c24684890172 0x177c3a4874711b6 0x130c00082310032) (w 0x66009800f0746 0x1d2412988db15c9 0x43e688110bbe 0xe7205ac2ed0542)) (q (w 0x954485417982ba 0xc9403080dd00aa 0xf5c2e7818b07b2 0x32c4b08187096a) (w 0xbb415085d502f2 0x2c3a0bcc0b50d9a 0x1b340bc894f1372 0x130c00c82cb016a))) (q (q (w 0xb9c24b40198026 0x5e60b7838a816b 0x130c40980c30f32 0x177c3a488db091a) (w 0x166a0d7c0130032 0xd84131896b047e 0xacc19583310d2a 0x127c35084f709f2)) (q (w 0x18d414a80a70f96 0x4c2618178814f 0x35406c804e8463 0x13ac0bf8973096a) (w 0x8d43d9816915b2 0x130c3fd881b07ba 0x644053825a809f 0x1c3c31e882d0f3e))))))) (q (q (q (q (q (q (w 0x12414a80c3017e 0x4118804f0102 0x1ae400380130986 0x1d1c44b87530d5a) (w 0xac05c874f0e72 0x1d2446d848d0912 0x6bc00780190bbe 0x1c429f80b4809f)) (q (w 0x225c00087fb014f 0x236c24483db0e8e 0x13c00c85df0e92 0x20b40c885f4816b) (w 0x12414a80bf0e1e 0x13c27a80b50102 0x1d4c35c8007035e 0x236c24684890056))) (q (q (w 0x13e00785df0e92 0x2c2205ac159116d 0x8542b682810a8a 0x43fd87d11042) (w 0x1e5404a87a48323 0x266a0d7c0c302de 0x8fe405823185ee 0x8fa085c3ed0215)) (q (w 0x123405c81af1626 0x1d243a388db112e 0x452281910bbe 0x4c00c804f0baa) (w 0xa7c2ad41918986 0x14bc27b832d145a 0x167c2cd83b30846 0x1e5c3bc80bd04e6)))) (q (q (q (w 0x4440a8816f02ea 0x1d4c3658747126a 0x236c244874f0e72 0x64431a85d90e92) (w 0xb2c3ae84c70996 0x8641ad89610aee 0x17540078a45042a 0x643e884c30026)) (q (w 0x1fec489899b009e 0x6402782cb0002 0x64431a89350172 0x24cc3b741af801e) (w 0x94e0a8816f02ea 0x8c412ac1790f29 0x30c522835b04a6 0x18d449a80b9035e))) (q (q (w 0x130c00085d50322 0x3e0278013001e 0x2e406183230f55 0x177c3a488db091a) (w 0x3c408882705ee 0x3e0008019009e 0x2d1a009c373116d 0x12c43e580198892)) (q (w 0x203c181899a809f 0x144418183d48323 0x123c05c819104aa 0x10a42ef874911b6) (w 0x12b426180010f96 0x168c003800f0936 0xe6c03586e0835f 0x6ba129c4e901e6))))) (q (q (q (q (w 0x2c043ff40198032 0x126c0278018835f 0x7da00cc007001e 0x48a027c1a90a7e) (w 0x91c0b84255849a 0x10d40f8801b02e3 0x139c12dc0b1039a 0x3a415f812d0e62)) (q (w 0x1ff214fc0cb01a2 0x3c256800104aa 0x18412d43258986 0xa7c398810d09da) (w 0xc9406580d1057e 0xcfc1388a2b0b86 0x105c45b81170c0a 0x1f5441c85f70bf2))) (q (q (w 0x130c00087fd1226 0x6409b800f095a 0x24ec1ef8804821b 0x8d40c1880b091e) (w 0x24c425880450c6a 0xca43ca898f092e 0x243c35c88db112e 0x1d4c3a48747116e)) (q (w 0x203c0d785df0bf2 0x132c00784ad0002 0x7942dd882c808b 0x21ec35c88db0e2a) (w 0x177c3d287530e92 0x1ea43b783631266 0x60e25680390f36 0x7c20d7c30304a9)))) (q (q (q (w 0x73421a8a6102e2 0x4b438684e70162 0x32c06882bf01d2 0x9c451585c3035e) (w 0x17e445b8605067e 0x5dc181884b0fb2 0x1e1c49d87828163 0xeb431a82690f16)) (q (w 0x70c45a83351262 0xa6c060848f07be 0x225c4c7882d046a 0x1d1c36586b911b6) (w 0xd8c2ef87530e92 0x5d40c184b10162 0x130c0a8817702de 0x4dc007849b095a))) (q (q (w 0x13ac00380450996 0x12b42618019021a 0x268407a4019801e 0x2afc164404595c6) (w 0xb8407182150342 0x2c62ea82a11012 0x374071c1cf1011 0x40c3880e81d3)) (q (w 0x175416d8626821b 0x5c603880f6825b 0xbb41ab80b1025a 0x2c63fa817702de) (w 0x34407080e30e21 0x43415080b10196 0x130c00784ad030e 0x40c840b18032)))))) (q (q (q (q (q (w 0x344074871081c3 0x61c05880e10196 0x130c00c82a1021a 0x27200cc00f095a) (w 0x4d40a2815904ee 0x208203bc077025e 0x177c4998747079e 0x24ac3d9877906c6)) (q (w 0x1fec0a8816902ea 0x12b426184eb0002 0xdfa04ec019001e 0x17e431380b1872a) (w 0x2092074c5d501c3 0x27440985d501c2 0x12b426180190fa2 0x3744844019801e))) (q (q (w 0x9e41408096813b 0x4b62a281f5021b 0xb431e810514a5 0xa5404082b7091e) (w 0x1ab435c87510092 0x19a43a488db0ea6 0x86c1b388b4820b 0xaec3aa89a9052e)) (q (w 0x17643a986ad11d2 0x4be0a983330186 0x10a4387882b091d 0x51624d87cb099e) (w 0x34c38381050e01 0x236c024849b028a 0x9fc4be40d38e92 0xc6c05083c706b2)))) (q (q (q (w 0x1f6407440a1870a 0x175407087a8820b 0x130c0b787990f26 0x3860078a23095a) (w 0x130c42581051051 0x4160bb800f095a 0x4bc31a88c31015 0x130c00087b10996)) (q (w 0x2a1c3e541458222 0x1e1a0c8c1110307 0xd9c1d68261012a 0x18d43688199116a) (w 0x5140c884cb025e 0xaec2dd8297005a 0x1ab444b893d11d2 0x177c3a987470d96))) (q (q (w 0x5d408283331346 0x126c256815102d2 0x12c400c80c30222 0x20e204ac00f01c2) (w 0x4163ea882904ba 0x203c3fe81e70ffd 0x1fd4050884a828b 0x29143ec80b08143)) (q (w 0x175405085f903ce 0x446e8145020a 0x45c15684ad0986 0x25400780e10032) (w 0x60c2658112812b 0xaec2dd8299005a 0x1ab444b893d11d2 0x268c2ef87530e8e))))) (q (q (q (q (w 0x30c25880950666 0x3c24d811101c2 0x2042f040958032 0x125c1b68429091e) (w 0x132c451803905a2 0xa54007849b01a6 0x1d4c35c82cb000e 0x1d1c44b874911b6)) (q (w 0x20600c80950bbe 0x19e439f84f90339 0x197c32286370db2 0xb4197811b066e) (w 0x30c47b82b5091e 0x1d4435688db0102 0x1c3a987490e8e 0xb2c2ef8049052a))) (q (q (w 0x126c0008019012a 0x6a44794019801e 0xe4c1c680968093 0x2560f782f08103) (w 0x2134050c1770685 0x2c641d82f70ff2 0x23a069c0b902e1 0xfe402b846b04a2)) (q (w 0x13cc027887280af 0x27402b83e90fbe 0x32c3968041039e 0x123c1ed807102e2) (w 0x1d243a388db127a 0x440882f7129e 0x2ac0b840419076 0x5c574804f80e2)))) (q (q (q (w 0x1042ec89670e3a 0x1fe425684c301a6 0xbdc366894f0162 0x5d441d80011022) (w 0x5a43e48a2d0d12 0x3c44788770962 0x10200bc01910ca 0x177c09b8685087a)) (q (w 0x130c36d87cb01a6 0x12c4432849b095a 0x1b344a7800f10ee 0x440882f7111e) (w 0x5e00b80191076 0x124558839304e1 0xe1c28e8873036e 0x132c3e48aa30ff2))) (q (q (w 0x44088449089a 0x6444780171076 0x4bc4618966802f 0x1f243d584cb0962) (w 0x12b4261816902de 0x5c41388650936 0x4408888f0162 0x3a00bc00f0032)) (q (w 0x5e00b800f9446 0x24cc3a383cf1111 0x1f243c68a310bbe 0x5dc0b48175109a) (w 0xb2c000881102a2 0x3e0078019002e 0xfc422b84590c45 0x6610a82a6802f)))))))) (q (q (q (q (w 0x9c2020c4b914c1 0x181c2da808f8492 0x2c62b5847712fe 0x9c408685890b61) (w 0x18143038433067e 0x52a069c5f90ad6 0x63427e40e18212 0x3e00787ea820b)) (q (w 0x138c1fc805307e1 0x1654588411389aa 0x41c0a541178a2e 0x1e0c152801e825f) (w 0x7e030806d00d2 0x16ca0a2c3db0105 0x1eb20c1c47d0a8a 0x1c41fe83f90a7e))) (q (q (w 0x6760168a728323 0x1462006c2990019 0x163c4b041af836e 0x7be1fc846b09c6) (w 0x7d625f82331149 0x762108c01b0421 0xdec04b41d98036 0xa1c1e08aa70437)) (q (w 0x260a119c5eb068e 0x9cc486423587be 0x35426687b084ab 0x2b8c02386e10fd6) (w 0x1fec05c817701ea 0x12b4590425b8002 0x177c3a488db091a 0x1ffc336825b159a)))) (q (q (q (w 0xc6a12dc00f0002 0x87c1684095812a 0x5ac04a421f859e 0x18406c88d2812b) (w 0x183c12089ad0e22 0x32c00784cd02ee 0xa1212fc25f01a2 0x96c12f820d136e)) (q (w 0x4ba106c0010cda 0xeac3db412f81aa 0x2d1212fc00f099a 0x344386826181b2) (w 0x1edc0b4825f0196 0x4336825b041a 0x4ea106c00f099a 0x2e00583c904fe))) (q (q (w 0xd2c19e8391042d 0x1ecc412800b8016 0x8343e8892b102a 0x19b412d800f099a) (w 0xe0410d420d8002 0x83610687ea8437 0x7c40fc853b0369 0x3d40238af6836b)) (q (w 0x13343d8804782d2 0x12aa07ac001001e 0x1a643fe825b82d2 0x1b8426687b1092e) (w 0x1ae407a80cb01a2 0x1d1c45388970ea6 0x400786310bb2 0x1eb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024553),(2,3456759802112509794809503356645026060241616900),(3,1491011),(4,631416522539804527518534672546),(5,76471679362592998228754591),(6,15975119075657098887187),(7,69277353590888),(8,37887460549781589250162963966414004372),(9,631425893485965129097560735903),(10,119860593524869),(11,1148555360443359366),(12,77075810226505036154028182),(13,119860593524871),(14,119860593524883),(15,815244450481340432),(17,51510160965145066703652261021010149380),(20,138553096519884),(23,8117414157133615906949),(24,70124486754712069675851909),(25,945894393597824541485775437862),(26,139104060186781),(27,1139532214645030940),(28,32039965719552235623956508),(29,17614319630945720442027993338986151940),(31,16174858409),(32,76472712479359561232523328),(33,5152356005842302356558035986858036),(34,55617340025847822001799208),(35,6789217063027317309480),(36,1031427681043259561),(37,131407210479812),(38,15238406774648604123174),(39,8892357586301184450710),(40,74355948497810652570960040),(42,9076694401758298259591),(43,4016402431750763530291545036095623),(45,16913219793),(46,77078356138432821441503394),(47,33249297417062336535273510),(50,9150242661430939549736),(51,65893984233300869403254917),(59,2821343744180241810753128682455294829202047109),(62,389300641935232441916208542080817074249745),(63,2398324456702026702877),(64,860288145685758111),(65,16174842025),(66,11843381714603393605673),(67,402911936814837126715317183274801275387908),(68,911162558709727164256689332265),(69,51177427936563469212387987540404125700),(71,9335128965523971645602),(72,139652608172158),(73,1148524020670759074),(74,76471679362600695279927455),(75,102266259734690),(78,855785096552456327),(79,22952271903),(80,9334921797192467685538),(82,51680737902630),(83,188031857885353),(85,8892357586300177653896),(87,1878068121399910453),(88,76473782548157217379885218),(89,140204712583327),(90,9408979009255553384605),(93,1860015785242763283),(99,2555846082063858689647636998504477),(100,981897982156111924),(105,77078356138414129206861986),(111,100066162565253),(112,4503239691822622491081436701048980),(113,77075773324012988014968967),(116,9408979010358152192162),(120,999899183572713526),(122,455616644549008505735450714177),(127,20937491104262596397206989831781007364),(128,2150128559605231334346751075393563),(129,2596462900193605457090606491222064),(130,13134824933800324931682),(133,846783026910706635461615853589),(134,1085469776657326242),(135,1387141674270367764),(136,67),(137,9408843888071720231048),(138,139102919237789),(139,7261984090407296317691186540757028),(140,792301272474824569175759085589),(142,9408708775686396256418),(143,101167351980180),(145,9408979013656821596341),(146,626466575771410443310965522592),(148,9408830375070526111808),(150,72844643581776435227148424),(151,549711874340253389903805710483),(153,14765260945),(156,114362565566624),(157,869299742987010207),(161,945879886487989170331510620215),(162,16174620741),(165,4503239674595355770091976782954644),(167,32040223973969267557703684),(172,1139514621251829917),(173,1139532214645809216),(174,101167217795220),(175,869298643609600157),(176,16712007873),(178,38690312245655591641948215),(184,101166412382356),(188,16980361373),(189,16712007863),(190,1950094376470650911),(191,92919471194260),(192,14765645984),(193,132507124498601),(195,9408979010358152192181),(196,1148539963119689887),(200,8855504617357077479593),(203,13134550210374361489413),(204,11363649248705133256724),(206,841829452405496892750404141062),(207,631425893043112647148128452768),(211,9335137994714465509540),(215,1612380483202383970),(216,71335183677961894102401192),(217,1026915284316102788),(218,4888516330822665503396764843049092),(228,10846928735012546469894),(232,20737392660),(233,95668787273862),(236,981897982156128310),(242,13135613061535890161741),(243,1148557008100139191),(244,14130782456952109105200),(245,15238812103562534223890),(246,9335097462319832539309),(247,5172640920948847595801212901138568),(250,9408978983416090566804),(254,58337460022480482499559581),(256,139104999669917),(257,105015844151461),(258,13134550210374361653293),(261,1085492862978392118),(262,544993836007948340),(263,864795044384989340),(264,981897982156013608),(265,8412562077158187901096),(266,1148522920622260386),(267,7121271971551890391199),(269,869299743725289634),(270,500916914047738640329096488782097111679042),(271,124833028428545546453966898),(272,76472749260214831644762166),(273,8043721781722874298422),(278,69827109068831),(280,100616656650388),(281,626470504780306175907518029986),(282,2150185509078721687470102641000454),(284,402911936814849505511247127270235679277060),(285,14093889002893576904751),(286,10957937992465178337321),(287,8855261402083256827944),(288,76471679362599595768299680),(289,124825649438156246720233486),(294,42374274382317557781497373227616641172),(297,4503239691520612397101715515654184),(298,2596448044912912495935494509797393),(299,12544925484194662359108),(301,101167351980167),(302,77078355922229801415622816),(304,828755250907439239),(307,1139516821281816738),(312,1139514621721690274),(317,42374274364977330140280986519981015188),(318,1085473625552068770),(321,77078355922229802355146912),(324,2292182188181463838263381710028846),(326,15975173135897138167840),(328,14093889002892771729467),(337,631425892784853725417055871134),(338,125906229469331),(340,1148557009711145167),(341,15237560097918792671269),(343,77078355904215403845820578),(350,71335183677961894706487477),(358,1130533264413204676),(363,17614299407963284412084656890173530149),(367,855785096552431766),(369,77075810226509984157679766),(371,127556503273543),(372,1148557006153883817),(375,16711606453),(378,9408978994412817555618),(386,1139543212245295261),(389,1396151622304079903),(393,8892393620597372477639),(394,1144036359599423518),(395,9335043396581027332258),(396,262473514905490748570006470660),(397,58337607600940520563818656),(398,140202699489415),(401,101166412439700),(403,108314244595845),(412,1031430430090764457),(413,631425893670518123384370798754),(417,76471679362600695279927456),(418,631425893670518123384773476514),(420,631424986976153428354602909855),(440,14093889002891697938463),(443,11363433064927097757716),(444,5172640919437026175437630963179668),(446,76473450290564718738555040),(447,9335178522162974015650),(452,16175054993),(455,9408979019151762096290),(456,869296994543542434),(459,1603340847951945764),(460,9408839372927153725590),(462,631425891382860642867922354324),(463,981897982156251301),(468,594282856124500891624589729940),(469,101166412456084),(476,13355712633),(479,16712122561),(482,125359158239381),(485,846777347407683732),(489,1031424932129874068),(492,124804368744580),(496,1459221259950268420),(499,125358017388676),(504,13826056326),(509,824258248953725061),(516,1062977070777794597),(518,1067480670338154694),(520,15053020595190753755202),(524,932334193106534532),(526,12618906069084391374855),(536,8449455565305607004329),(542,122060555944081),(547,11400664334043095466032),(549,316951037510582239310199111718),(567,13208440776057900425257),(576,1612358493171130438),(578,1080994217999302828),(581,186930197921812),(584,8892393620597305114799),(594,8449437547608159887508),(595,8892393620597372231855),(597,101167351988359),(639,1139543212245516464),(641,16980517021),(663,32946918338680239438708780),(675,108310486261780),(690,1639370194458083372),(698,139654017376430),(705,38387490355314592152240172),(711,131957436039342),(712,139654017433774),(715,886454532365473789395949920292),(721,10804772892),(723,87970997764231),(734,11363649242107861958661),(755,136901547188393),(762,30225949706249592599789572),(788,140203706269886),(790,4685927888524717457449),(796,3481897),(798,1787965337157812228),(799,9335178530949804883988),(800,626470203840285489743847989396),(801,1823994134176776196),(802,1842008532686258180),(803,27985150020),(806,3514653),(807,97021019899522999416127536),(808,869298094524981415),(812,3481873),(814,1878028534149185555),(815,1932071729677631507),(816,1751958533056086060),(821,27807802878564067291856908),(822,101709120962600),(823,3547421),(825,3514655),(826,3547423),(835,3285287),(839,38486598369318),(840,3547433),(841,14352044320389790793794),(842,1783483730447679532),(845,9335178523264364986522),(847,14942340130748496445506),(848,229256362475570),(850,3416373),(851,160950945671151468505186172948),(854,3547445),(855,2548009),(857,3137847),(860,3547447),(867,4722911454162711871520),(869,3547457),(870,100617462030469),(872,262473514794756239832709087236),(873,3689767698989909770244),(874,3300664114626700120080608254662740416550551556),(879,3318109),(880,756685010740740136),(884,12544848947193273139292),(885,101712879058984),(887,3514709),(889,2810177),(891,3449175),(898,1026940575633997924),(904,138548264091780),(906,3416421),(907,3481957),(909,14905541226988472623148),(911,15975452360722967052326),(912,3481959),(920,819735405523927094),(923,3969686470582679748221268326546125840978395172),(924,3481969),(927,227057339220018),(928,846777897163571333),(929,881506399244266231986032812052),(930,864791743903596608),(933,1396185707164516383),(934,314470019275890163902958723110),(939,2398346975800010727444),(943,1134992872366907445),(944,14698152091),(952,10804772880),(953,262470491963666838497532100612),(954,51177427936563469212387987541813526534),(960,68915560935102388437680265),(974,71335183677961894706446504),(988,98966516703367),(989,711649014467035166),(1001,111225861422538290866487344),(1003,170427993604115),(1005,1144036915530023073),(1006,1117012568181407864),(1012,16175112325),(1013,8121024606),(1017,139100503318685),(1019,140202498187424),(1025,887309742778802308),(1035,16711606441),(1036,1116993323036344440),(1046,1396151622304153631),(1067,9335178533160573698252),(1069,8855301951524280041616),(1071,1116972980930379896),(1073,1031424932129947781),(1077,2150158270166358740993775751208999),(1089,626473526762809314453939830934),(1096,38688024574643933399998493),(1097,1080963974248079414),(1098,107901352276055761768742960),(1099,3383639),(1100,3383607),(1101,3456788386828252150479121295447848218536230916),(1102,1135012667871715449),(1103,4462669916623847844076646281920645),(1105,170428463505461),(1106,140204713017564),(1107,3383679),(1108,576530577600528439),(1109,576530575452987423),(1110,101712879157288),(1111,1067452075250319412),(1113,101165741293704),(1114,262470492037476332793191841836),(1115,140204712886460),(1116,16711614633),(1117,38690311993429820636045360),(1118,1121526062205304958),(1119,4501446939737518915604),(1122,136901546721392),(1124,306277763567206420),(1125,51681744683028),(1126,101716973256744),(1127,14093884495993535733819),(1128,1148557007965823149),(1131,2548021),(1133,3416405),(1134,101709120978984),(1135,140204713017532),(1136,2801671),(1138,16711590057),(1140,1387144422915194909),(1141,16712081592),(1142,1720445434923434075),(1143,833251697265803292),(1145,846777347407683748),(1146,16175038624),(1148,1139543212245614780),(1149,9408979020804116955332),(1150,10920940888539839766533),(1151,77078356138428975835119791),(1153,314468810017930061361778638892),(1155,1080983771162443888),(1161,101708449873960),(1162,833251696594714652),(1165,101712006660136),(1166,101716167950390),(1168,1535756613347213332),(1169,2924885),(1170,3837377684774584614932),(1174,1044936279962443912),(1175,262463237744544753136515039236),(1178,576527279736979476),(1179,66527433359380),(1180,70376864907284),(1181,1148557009375502556),(1182,3383655),(1184,17114800312),(1185,17114464415),(1186,139104999612573),(1189,9335137996364538290345),(1190,3383390),(1192,1139516820946288797),(1194,136901613240372),(1195,27716837426),(1196,23019094084),(1197,132506722009224),(1198,10921215642752396894246),(1199,576530579479601183),(1200,1148557009711120606),(1201,1044936280432255140),(1203,1144046255405473857),(1207,13134550210372281212969),(1208,3514711),(1209,16980222112),(1211,89464680070542517336350758),(1213,139101174407344),(1216,227052842532902),(1218,828761849185280148),(1219,9335097462319832473764),(1220,14093889002891697963059),(1221,11363487112520941248532),(1222,14093889002893577035807),(1223,1396151622304055327),(1224,1148557009711120574),(1225,70377267453983),(1226,66499000599473590939918484),(1227,15976740414958695014438),(1229,101166412464276),(1230,792320314938127972792055103505),(1231,115759370103550851404333104),(1234,945894393560854487196217425982),(1237,14093889002893577429086),(1238,139654889455711),(1239,572024230268092478),(1241,1144050652847792159),(1242,6308986900),(1245,616564566577233645694397759519),(1246,38387859353240413409640479),(1247,2793542),(1248,828761849185173637),(1252,12581165904211053658180),(1253,7221164273386175812283920135528516),(1254,9335137996365948010660),(1255,101165808402565),(1257,8744625989032852431008),(1258,7121289990349184565407),(1259,3514462),(1260,1139543212447015088),(1261,70376865202270),(1262,139104060407987),(1263,9408708773487305965734),(1264,1139548160853319868),(1268,1022420481855627428),(1269,1022418282630906004),(1271,132507124932784),(1272,9335115476717939490980),(1275,9408978989464948195503),(1276,3300654586387409448044185314602606844367224836),(1277,316951037621217649612093259808),(1278,38387564029692099004989471),(1279,9334903781686459678748),(1282,130870942632534542473625632),(1283,67102172214685994126139542),(1284,7121271975400382398614),(1285,132504440086664),(1286,14899970205),(1288,38387564029692099004981277),(1290,1135039057156775977),(1292,1139536064882180124),(1293,2547806),(1295,101165808377992),(1297,10738196573),(1299,77078097884006443725979810),(1301,631425893670432554441829171358),(1303,1080962875139153972),(1304,1144014365272825887),(1305,1396151622304178207),(1307,1396149973036736553),(1308,16712081589),(1312,76473671863186975331123381),(1313,27984953364),(1314,1148557009710989502),(1315,76472970796818191319736488),(1316,16711983288),(1317,1112492474403037348),(1318,1139532213973860380),(1321,170428463505427),(1322,139100838273117),(1330,1144034165945630846),(1331,7674638256169058181253),(1332,22818824212),(1333,49183586036968933593747454804640186372),(1334,86441664383096057816629265),(1335,96718751587136349269319728),(1337,102762384313306793491087364),(1339,267426484283635801780595769380),(1340,1139516820879220884),(1342,1603340298196131876),(1343,1139542110049312935),(1344,69827109388319),(1350,1139516820879220900),(1351,9335043396581295685780),(1352,77078356084380282144030774),(1355,76473671809121789301661864),(1358,1603340298196131908),(1359,14093889002892771704891),(1360,14831829012),(1362,1148557009375109293),(1366,1117025213370474616),(1367,1139543212245352635),(1368,855784545857093791),(1370,2941239),(1371,9372085538152712339582),(1372,1148557009912316094),(1373,139103052849180),(1374,101167352062111),(1376,9408965514404019552462),(1377,197366498385958),(1378,3383519),(1380,17114800360),(1381,1396151622304153647),(1387,14899863712),(1388,13892845727),(1389,66194592298161547586437254),(1390,210564664803378),(1391,77078245493997728173392031),(1392,14966907014),(1393,101167217770629),(1395,1139548159645024417),(1396,1139548160853319900),(1399,14899478621),(1401,2793566),(1402,14093889002892973293630),(1410,1148539963522293935),(1413,708130115659372115452030607389),(1416,1603343596999450660),(1417,16175055008),(1418,186923352809492),(1420,8590925894),(1424,14899970241),(1426,122060555944017),(1429,122060555935901),(1430,1396185707835744309),(1436,2039991),(1438,122060556329120),(1440,14765654111),(1442,101166412464278),(1446,70124671235665804878184584),(1447,1148557008569901229),(1449,188570405363762),(1452,132505916407953),(1453,1695903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229c44b8143092d 0x1d4c35c83650e8e 0x50e00786310bb2 0x97e0b484bf025d) (w 0x83407a81431225 0x26f43d840f58002 0xca4022804702a2 0x244c3fe82a10586)) (q (w 0x3c3188164808b 0xec419a8582808f 0x1ec41b581530c3a 0x1b84257842904b6) (w 0x34449a848f0f2a 0x11405c80cf0196 0x233c02389130ffa 0x1b2c000880101ea))) (q (q (w 0x229c3a488db0ea6 0x83431885d90e8e 0xeac3da4045801e 0x2060408ab0808f) (w 0x5c406b80dd0f75 0x261413881cb0102 0x57415083fb0796 0x183c02180470606)) (q (w 0x3c266820d0c62 0x7c2021c0450606 0x22ca023c271048e 0xc0c55e408180e2) (w 0x120419a856481eb 0x9cc1f483b30fa6 0x1dc43e1835b00ae 0x73c06e815102ea)))) (q (q (q (w 0x1c42558083013a 0xc0c31880f50f76 0x1cc40b4826080af 0x1cac01c80570f6a) (w 0x123c1ed84290d3e 0x2e406580d1126a 0x236c3a986cb0086 0x1ce43a3893d0e92)) (q (w 0x83431885d90e9e 0x3c26484c5099a 0x50c08880450606 0x83431889db041a) (w 0x17c401c4043801e 0x2af2022c3eb1356 0x204c00087fb1226 0x10c00784cd0f66))) (q (q (w 0x134c26b80c88087 0x18c402189da80af 0x8340a1800f041a 0x1f0c0bb837c8087) (w 0x3d63e387af0f6e 0x50e46e800b1051 0x8c20aec1690015 0x24dc05c80c30b46)) (q (w 0x59600784cd0086 0x1d242ec862f01e1 0x5a4511848911b6 0x13340b287b50986) (w 0x42412940f1801e 0x1e54097814b8296 0x122405c80c3095a 0x5a43a488db091e))))) (q (q (q (q (w 0x1ff43d885df01b6 0x10c00080f10f9a 0x3c600784cd0986 0xeba097c2f71579) (w 0x1c6c48181658476 0xb4368820d8332 0x23a415d85b9052e 0x1d1c36586ad114e)) (q (w 0x18bc19985d90ea6 0x20c59087c30f6e 0x10a434f812f0072 0x130c02184ad090e) (w 0x3c26484c5099a 0x8c607883cd07b6 0x3d6318862f01e9 0x2e406185a31335))) (q (q (w 0x8c409780f5126a 0xbdc00784cd0086 0x1dec0ab825481eb 0x18c4041843d106a) (w 0x5a41ed84c30086 0x12b407a84cd0f6a 0x131421484c90072 0x4be00780f1079a)) (q (w 0x50e0b487d50285 0x20bc1ee810b092d 0x24d43a38897014e 0x50c318812f0bb2) (w 0x407a87b51072 0x3c26284cd0086 0x166a053c0f107b6 0x8341f040f58afe)))) (q (q (q (w 0xaec2dc8297005a 0x1b2c35688a711d2 0xccc2ec87530e8e 0x1a7c24380430c62) (w 0x132421486930d9e 0x42e1e6800f098a 0xf0a097c4290071 0x1ffc503838304ce)) (q (w 0x36c0b487cd11ba 0x42c01c41438ffa 0x3c26484c50852 0x97c0a5410b879a) (w 0x2e40618795097e 0x203c0a1810b091a 0x5a406d874911b6 0x1f343fe87b10bbe))) (q (q (w 0x130c26680f1014e 0x1fac021800f0002 0x3c601f8846814f 0xb32085caf3091d) (w 0x50e574853b0ace 0x5fa0a5c22f012d 0x87c24b417f82de 0x3c14a87530d72)) (q (w 0x10c2ef8747112e 0x202a007c7eb014e 0x8cc43a404391ea 0x18c4317884310fa) (w 0x5ac120887c814f 0x1efc1b2884305fa 0x225c453809f0c32 0x154c3f385d90e8e)))))) (q (q (q (q (q (w 0x2a043df409f8a9e 0x21f417e824102d6 0x1f9c04f86311086 0x27e000800f100e) (w 0x72634381c90a31 0x185c2668abd0f7d 0x154c2ec8747114e 0xbb400088070a9e)) (q (w 0x3c40e809f1062 0x27c41882ed014e 0x207400088070fce 0x153c0d7409f801e) (w 0x61c43e40a78aa2 0x7ac0548935095a 0x1d1c350893d0392 0x7fc2a985d90e92))) (q (q (w 0x220400085510a9e 0x3c40e8831013e 0x88443e40a98986 0x1f9c00488430c6a) (w 0x2382004c8311102 0x17640548747112e 0x440384c30012 0x207441882ed013e)) (q (w 0x2a9443a4009801e 0x210c10a863510fa 0x17543f389df05c2 0x275c39140a98542) (w 0x244ed80a9014e 0x220440e883105da 0x1292004c00f013e 0x2a7424788690172)))) (q (q (q (w 0xb1408285f4814f 0x1812015c0b90056 0x12b404188d10322 0x21f42fc802b126a) (w 0x101c2a6849707d2 0x225c04f888110a6 0x29c1ed8009053a 0x15442a986a10526)) (q (w 0x201c3a488db0e2a 0x20742ec87470002 0x1d1c44b88e1001e 0x51405340098bb2) (w 0x236c38a86a10526 0x18d42ef88750e92 0x440385510aa6 0x210a015c00f103a))) (q (q (w 0x2443e802b05d2 0x220440e8001100e 0x201c181800f013e 0x26007881d0002) (w 0x2e406183230f41 0x3c0048001100e 0x166423284e68057 0x153c2a6808310ea)) (q (w 0x17643a787390986 0x123c25683db100e 0x236c000802b126a 0x276c00785d90e92) (w 0x154435082951236 0x242ec87490002 0x3a2015c00f0aa6 0x220443e809f897e))))) (q (q (q (q (w 0x57a053c7e70c62 0x5b418d81fd04ea 0x29e3f380a71086 0xa542ef89570e8d) (w 0x30c05387a08153 0x236c0a2848e814f 0x18d42ef88750e92 0x3c0158001100e)) (q (w 0x1efc04a887c820b 0x21f204ac7e7099a 0x210c04a888103ce 0x201c26180a7020a) (w 0x2a4418802b0002 0x62015c00f0012 0xac3f5409583ea 0x3c00480a91236))) (q (q (w 0x179c41140018002 0x7c411382148013 0x2062007c5d505c2 0x40b8802b8d9a) (w 0x242f380b9014f 0x206417140098002 0x41645c88228153 0xafc023415f8002)) (q (w 0xf6c0418a40808f 0x21bc0c684f3124a 0x222c023804911e6 0x18404e81cf05ca) (w 0xac06880cb10be 0xae00087f10542 0x12c41ee80750cd5 0x2401580a6813b)))) (q (q (q (w 0x2064071885e8013 0x1cda015c0d10196 0x16dc2f8857f0afa 0x262f38008814f) (w 0x25c4390876b0065 0x205c41140e38df2 0xaa004c0090002 0x2b416f402b8542)) (q (w 0x7cc0fb824700ca 0xf4c0ea853f0062 0x12413881cb0352 0xc63f8888b10de) (w 0x2417c82eb1045 0x36442f40098002 0x5a4571804981aa 0x2b600080658102))) (q (q (w 0x16c206ac3dd0071 0x9c430182790b16 0x61e26d87dc82db 0x15140c18a7f03f1) (w 0x1fc4138827900e2 0x22342f7895e8323 0x6be0c888b70c12 0x125437a81450c8d)) (q (w 0x9ec1e28082828b 0x51426184cd111a 0x12ec3ee847102da 0x1fc40d784ad096a) (w 0x5161d184f50002 0x1874135844f0201 0x1dac1d98141027e 0x1bf44b886cb0cea))))))) (q (q (q (q (q (q (w 0x6be0a984cd092a 0xecc0ba82730f11 0x125437e86cb12e6 0x215c21a84e70986) (w 0x6bc44685f90c0a 0x13d400384ad0962 0xca4442883706c6 0x54c3f88271046e)) (q (w 0x7263e283510f4e 0x6bc24a83dd12b1 0x1c408941cf899a 0x26d405c81711336) (w 0x10e421a84e70986 0x17e427a860510ae 0x1bf41398a0483d7 0xfa40ba84970f12))) (q (q (w 0x944235846309de 0x1f742c684d50c52 0x22340f584b50976 0x1e9c0a981c9039e) (w 0xca41388351046e 0x22141b187f1000e 0x441b87c5028a 0xe419a81ae8393)) (q (w 0x15f42bf81e5116a 0xdc430e85b7093a 0x236c38a876b131a 0x133424a86f512e2) (w 0x222c25688b7111a 0x63405340398002 0xb244c683710c3a 0x25c405c87150ed6)))) (q (q (q (w 0x133424a89b50dea 0x13541048a2a814f 0x12d425d87dd090a 0x223445b88df1482) (w 0x13d40038039014e 0x1f141b183a31116 0x7240008885106e 0x2b43e2888b028a)) (q (w 0x5dc12040398002 0xe442487f1014f 0xe600480011116 0x1e2400f827703e1) (w 0x267200fc86f0352 0xb540db801f02aa 0x1bf436586b906c6 0xd4406782c8803f))) (q (q (w 0x2b40d787c4828b 0x172411b8ae9110a 0xb24162832904e2 0x12c425683650fe2) (w 0x21bc0d481450f4e 0x69c44240ad8002 0x1dac2478af507b6 0x125437a897111b6)) (q (w 0x2e403287c5099a 0x21bc44581a9015a 0x1422056c3650002 0x12520a2c5670a76) (w 0x1943e284cd003e 0x9c41498145110a 0xb2416289eb0652 0x7e43781a90fe2))))) (q (q (q (q (w 0x26d426680650f89 0x222c056801f0172 0x15bc4ee401f8002 0x135426887dd0976) (w 0x2b60d482c5049a 0xc740f880471609 0x1814138856f039a 0x11e2fc81a9116e)) (q (w 0x11ac1f7853f07fd 0x11c25a84bb0fba 0x2b4068885f00c2 0x1c1d1801f111a) (w 0xa9444587f1106e 0x25ea00fc00110de 0x7c42483390722 0x4445886f0fe2))) (q (q (w 0x11e4c38096803f 0x260048039003d 0xf9c22b841509bd 0x20c01f847d09ce) (w 0x7c25d83e6803f 0x34c1f3401f8106 0x12ec24240398106 0x11a056c8b711be)) (q (w 0x914138843113d2 0x14fc023c1f703f6 0x17b2069c1a900e2 0x1f6c27341af8a86) (w 0x104c20a843509e2 0x95a0dbc8570c0a 0x11a0e4c9cb1246 0x27f2023c1a9125a)))) (q (q (q (w 0x2b7454f41cd84e6 0x2645c8008839f 0x70e2bd81c30a31 0x4120f2c9c90911) (w 0x60a004c0010012 0x43404b87dd0b16 0x18342fe85fb0ad6 0x11f44a587f10c12)) (q (w 0x9424741058a8a 0x4375800883e7 0x12fc595400983aa 0x1c843b589a483eb) (w 0x160424986f912e2 0xe720fdc3eb0992 0xae17587f10056 0xc403284f5003d))) (q (q (w 0x21244468633110a 0x222c36680a70056 0x441b87f105d6 0x7f659c883a8057) (w 0x239401541ff8c66 0x11c40b6402b8012 0x836065885e82db 0x4e210fc9bf0911)) (q (w 0x20c01f817708fa 0x1a403083d88443 0xa9429d8047028a 0xf140e440478352) (w 0xf6c4378191020a 0x222c0008083008e 0x37c19340618002 0x215c21a84e6820b)))))) (q (q (q (q (q (w 0xa320c8c5f90c0a 0x12543c486fd04e6 0xca44b984c302ea 0x12b445b88570322) (w 0x1f140a98363110a 0x17e44a287a700ca 0x222c3f8888d01a6 0x1c8408b41918002)) (q (w 0x125c37a86f90e2a 0x7c4231818d07d2 0x13cc42d824b04a2 0xd3c138858d0c52) (w 0x45e26a88850fe2 0x237c16081a10909 0xa8c2778175022e 0x12ec3ee84d508d6))) (q (q (w 0x21bc0c881eb096a 0xb2c032807101a6 0x18cc44683a30fe2 0x44458061110a) (w 0x184053884880c3 0x1fc401580091116 0x9e44f740098002 0x13543ee402b8b12)) (q (w 0x9c44f0406189a2 0x22015c5f90056 0x2600081d50dd6 0x18a2053c4dd030d) (w 0x4342c481f90496 0xc0c13d833f04e2 0x264728008822f 0x40ea86eb02bd)))) (q (q (q (w 0xfbc00d40098012 0x12d425d80c882bf 0x22c1b481648193 0x1ab415d81990336) (w 0x290c36287650de2 0x4445408b891e 0x3d613180f482cb 0xff4200845107e1)) (q (w 0x249415586e6830f 0x5bc3d24191891e 0x143a0ccc0b9047e 0x68629f81ab07ca) (w 0x61a083c10710bd 0x14fc40c80dd07ca 0x5fc3d340dd80e2 0x142a0bfc0b90186))) (q (q (w 0x13640c441878b82 0xfc09c80828313 0x13443ee413988fa 0x7ae1ad83ac8393) (w 0x594118c30f1171 0x8ce26c8b2a82cb 0x2c8211dc4d915bd 0x13ec2568713158a)) (q (w 0x1dca11fc4f303ca 0x1dac57a424187da 0x9161b584cd12e2 0x1e9c3c483330399) (w 0x12520e6c16f02ea 0x2af43e284cd048a 0x1e9a122c001110a 0x124474899b019a))))) (q (q (q (q (w 0x1ac43e286a502d2 0xa541b282cf1156 0x232a066c0dd106e 0x123a126c3e907b6) (w 0x236c15b8a73005a 0x299c3c442518d4a 0x20b2129c25904e6 0x12e403342559436)) (q (w 0x94c3c4847900ee 0x19e3f8825904e6 0x5203bc64f075d 0x11ac23a8329132a) (w 0x12fc03384e91176 0x30c0bf87a70092 0x19e0b480710172 0x23a424780d50919))) (q (q (w 0x8d206ac6a511b6 0xb4369423587ba 0x23a415b848f091a 0xb3c35886a511b6) (w 0x3843ee4253852a 0x95e5a9849481c3 0x16ec2dc81910115 0x3d2045c299046a)) (q (w 0x18f420886950abe 0xcac35685bd0c8a 0x123c46486f10662 0x4bc24640f5846a) (w 0x1cd407a412f891e 0x1e9a045c08b01aa 0x2406180d582f2 0x426180f582ca)))) (q (q (q (w 0xb7416d8a268323 0xf426681f7111a 0x20c40c87c51296 0x15140278abd08fa) (w 0x130c27a87f100e2 0xbdc122404f85ee 0x7de0008165009e 0x1f140a9809f0f4d)) (q (w 0x5940fb888d0312 0xbdc26180010fe2 0x1234256837e8313 0x175452283950bf2) (w 0x16ec15c42358fe2 0xb6c5a2425b924a 0x3e20f8c2f703e2 0x1b40f881a31032))) (q (q (w 0x964139878902ea 0x8d437886cb0766 0x85404f87a70666 0x22342ea8a4506b6) (w 0x13c442818903ee 0x1fc40b2800905ee 0x1b60c880010986 0x5a43778aef0919)) (q (w 0x23a40c4c7c50d56 0x5e43d383331122 0x6440368837052a 0x426181650012) (w 0x12d425d87dc80db 0x12d422a87dc8347 0x7c64b984eb09de 0x22340fbc5d512c2)))))))) (q (q (q (q (q (q (q (w 0x90a12fc0010c66 0x1ec09e8101038a 0x1ee42e819b0c8a 0xf6c24b83e903dd) (w 0x1044038807b04b6 0x5d43c48273013a 0x1ab444b821904be 0xe5410a83330cea)) (q (w 0x132c05d857706b6 0x1bc43738153098e 0x1f144b08a450f4e 0x2cc2ea809f046a) (w 0x13c4428633111a 0x1fc442e81650012 0x64403680010986 0x23a43ab8188809f))) (q (q (w 0xa540bc87a70666 0x240c8804f106e 0x13e00084c302ca 0x2c12e89b30f89) (w 0x75442488ad02ee 0x12d43ee406d8fe2 0x1ee4b984eb15b2 0x40b2804f00d9)) (q (w 0x71c1f6868e809f 0x3d600080f48177 0x1ae4596891d1335 0x2e444684950dfa) (w 0x2406187a702de 0x227c40c413d8002 0x1fc417b809501ae 0x95204ac16f097e)))) (q (q (q (w 0x25441b80d7852a 0x135426887c50fba 0x1e9c07a813d09b2 0x59400480b90186) (w 0x91204ac001009e 0xf6c04188850c66 0x2cb42478837123a 0x1bf437a86b911b6)) (q (w 0x24000888d092a 0x3d40fb816481eb 0x4f6000804f012a 0x1f433886f70929) (w 0x4f40ba8789013a 0x85419981530432 0x27c52287a706b6 0x17543f8885d0012))) (q (q (w 0x3d40b280b30f8a 0x1f6000804f012a 0xfe40b887b907e1 0x5bc08583db0226) (w 0x1f744b9807108ea 0xbdc03e84d509a2 0x3d40b28009055a 0x1f6000804f012a)) (q (w 0x1f1447484d901a9 0x1bf41b186ad013b 0x20dc14a849504ae 0x2404a80f500fa) (w 0x1f6000804f02ca 0x12fc1a682870c81 0x2e406187a712a2 0x17ec0db409582ee))))) (q (q (q (q (w 0x8844b981810fba 0x97404a89b5095a 0x1f442488ad02ee 0x1fc40b2800903aa) (w 0x13e000804f09ea 0x1f656c84d30fb9 0x135426885730fb9 0x6425f80e9114a)) (q (w 0x2d204ac7f105ee 0x3c46f409f897e 0x85416c82db0ae2 0x133444685d5148a) (w 0x20643e280690356 0x1fc441b891d01b6 0xd94129400f8986 0x112406340b5898a))) (q (q (w 0x1bbc24b8b15091a 0x23a435186ab112e 0x4dc0fa80c78f4e 0x3c14a84c310ba) (w 0x131c1b1825281d3 0x3d407487c481eb 0x3e437800f016a 0x3a6000891d1689)) (q (w 0x125c03980750481 0x19bc00688970256 0x12b424686f10dce 0x64522820706fe) (w 0x131c44685f90baa 0x1e243e28333099a 0x5bc0ba81690f4e 0x20dc48e80e902a2)))) (q (q (q (w 0x43f8885d0012 0x31a039c4c302ca 0x1f140b48399013e 0xa5405a80f5111a) (w 0x240c8800f00e6 0x59402787f110ba 0x1ea007c4c30002 0x171c0a2407382d2)) (q (w 0x2e407d407595d2 0x2bd203dc001123a 0x291204fc36b0c66 0x22342ea821500c2) (w 0x22142b78571013e 0x12b41ed807513e2 0x236c3f889b5091e 0x12544b8876b0dea))) (q (q (w 0x1ec0b787a680c3 0x1a40d580610186 0x20dc06d88190f8a 0x2af441b40618002) (w 0x5fa034c001123a 0x27c442407b8002 0x123c25683db0286 0x236c3b5807b136a)) (q (w 0x424a86f512e2 0x18140618aa080f7 0x6404a85710f4e 0x1f1403d888d0bf2) (w 0x20dc3f8806100d2 0x1e9a030c001123a 0x27444640698186 0x1bf41b283630d5a)))))) (q (q (q (q (q (w 0x1ee14a849504ae 0x5a4039897300f9 0x3c03d806080e7 0x594027886f0012) (w 0x9d418b400f8002 0x2c2a030c951069a 0x9044d2407b8242 0x1ec15c802d0af2)) (q (w 0x12bc1ed8143110a 0x344da848f0852 0x217403087a70186 0x2414a804f10de) (w 0x1ab433a888d06ea 0x1c8437a88db0dfa 0x12544b8876b0df2 0x2c3e28343106e))) (q (q (w 0x22b43f8817704ba 0x3c036884903aa 0x26d2005c00102ca 0x2c25684bf00d2) (w 0x594004800f00da 0x43424840098002 0xaea005c34102b2 0x1a9446d8a43033a)) (q (w 0xf8c1668604801f 0x79c446402d8ade 0x102027c4c3099a 0x5143f640418982) (w 0x4ec1e14061830a 0x75445688b880d3 0x24f42cb406d8bae 0x8f415b86a300fb)))) (q (q (q (w 0x226a04ec295032a 0x2ad401140b58326 0x18b411e81df0b2e 0x31e0df8295032a) (w 0x22d414483dd047d 0x17c42f9820507d6 0x1c5c15a84810386 0x1bb4356893d0e7e)) (q (w 0x30c24686f10dce 0x12b425f84f30f2a 0x292440581b7100a 0xa54307811111d6) (w 0xc62074c5e90b7e 0x944246848f0006 0x1ac41f584c511b6 0xb44085c68f014a))) (q (q (w 0xa54088809d0176 0xd2c10b4113837e 0x25441e487930f1e 0x133431c81e104b2) (w 0x16416880a50d6a 0x2e4061817701f6 0x1b407481bf0226 0x288c24640e9852a)) (q (w 0x1aac44b86ef092a 0xd3410041138d46 0x4de490848c8257 0x1aac01186ef03e5) (w 0x2d415b81dd03be 0x1ac43468a3706de 0x6fc14a811104a2 0xc340744023813a))))) (q (q (q (q (w 0x3a626180a4816b 0x1e6c01b816f09d6 0x1ffc0df82950186 0x1b4a01bc06d016a) (w 0xad4246848f0236 0x131435288db0cba 0xc3eb80a50d62 0xdc04e8023052a)) (q (w 0x2d43ff80bb037e 0x802001c06d052a 0x16fc2e9879913fe 0xc18680c30bd2) (w 0x2d629e882e806f 0x6dc242860313a5 0x23ac29e89730c7e 0x1ff405a819502ee))) (q (q (w 0x17b42f485bf0ba6 0x1b401b860f061a 0x2ce441440378006 0x1f2001c003006e) (w 0x13f438c87130d22 0xde14a84f3032a 0x121203ecb4f0125 0x16a4114853d0982)) (q (w 0x254445e85ed0c12 0x16fc2e887ab069a 0x4ee061830d077e 0xda09ec55d0e85) (w 0x50e0ca863f0aba 0x20ec2f6853d10e6 0x16fc2e885d31022 0x1b409d830d077e)))) (q (q (q (w 0x2264026413b8006 0x8dc3518695009b 0x237c19481590566 0x2ec2ae85610c7a) (w 0x6fc2798195006e 0x20a44208847052a 0x179417d853d0a82 0x5962e887d91282)) (q (w 0x17e4312845d1489 0x31405f816482f3 0x30c3cd806d0ffe 0x20a40a1884082cb) (w 0x25042f282fb0a7a 0x21340b285d10bf2 0x1b4001813b0ffe 0x59c1d040038222))) (q (q (w 0x82411483c90782 0x14f42a08485040e 0x1824303843b0bda 0x2b643d9413b861a) (w 0x5dc0db80c90e96 0x6fc23787250d72 0x1fec413881b1042 0x204c2f6853d0a82)) (q (w 0x16fc2e9813b068e 0xc036830d077e 0x50e25683168277 0x4ee09d85d1077d) (w 0x26ec3db815b036d 0x16fc2e98829037e 0x25042f485ed109a 0xc1c03687ff1492))))))) (q (q (q (q (q (q (w 0xc09d88151472 0x1b62dd89248007 0x13bc56c84b50445 0x12d4108413b89d6) (w 0x2b6406484ea82b7 0x95a02bc97300ae 0x1d0a0b2c4cd06ea 0x1bc437686ad0e2e)) (q (w 0x1ab438a813c82ff 0x12b437e86f50c1a 0xaea09ec9b5092a 0xca437e81898d5a) (w 0x6460ca813d092a 0x1a6a0cdc53d0bc9 0x210a0cec4d30ec2 0x12520d5c003077e))) (q (q (w 0x5ac27541c58dea 0x133424687bf095a 0x255c0e286e70986 0x154c14a80af0186) (w 0x5ac03440af8aa2 0x13341ba89ae80d3 0x181c11780690f7e 0x207418083471496)) (q (w 0x20c409587a1015e 0x16fc2e885d31102 0x154c2a788430356 0x1792001c0030fce) (w 0x582034c0030a42 0x2082057c0030a42 0x6bc423412b91d6 0x149c29187ff115a)))) (q (q (q (w 0x1e744f041618bae 0x14ac423856702d7 0x175c456830f060e 0x21042e085bf0a42) (w 0x5844208a4902c2 0xe03480af0006 0x1a606281d10b79 0x292057c4a30fb9)) (q (w 0x59c4ea4161837a 0x1e9c06181908357 0xf2410d8229006a 0x40bb87f10786) (w 0x6be14a8164806b 0x1a20a1c1431369 0x1a606283df00da 0xbcc036c1af106d))) (q (q (w 0x1fc41be806c838f 0x1cc3e281c702ee 0xe7c23685b480db 0x141c2fd827d07c6) (w 0x6bc3fe41d18a12 0x5dc1e441df8f62 0x14cc4e687e283cf 0x14840c2818b0f9a)) (q (w 0xa5408982b4830b 0xa1c0f341ef906a 0xe440fc41e78612 0x171c0e841f3925a) (w 0x7462b389e1155e 0x7de18482f51111 0x492100c0711259 0xc24100412582ee))))) (q (q (q (q (w 0x67e0bb819e840b 0x94415a811b0cbd 0x236c14a80c3091a 0x23f405f80c68237) (w 0xa540df809d0176 0xbcc4118837047a 0x21e4004880d05fe 0x31e0928822813b)) (q (w 0x21e4004809d00da 0x2763f881d110de 0x1ad431c87210b2d 0x1f12103c295032a) (w 0x81c168421780e6 0x20dc111c295037e 0x8a617f82f31046 0x21bc43c8009101a))) (q (q (w 0x8f63f881d1046b 0x8fe1c285d50689 0x88c4118a970675 0x223411e823f106e) (w 0x1fc40e8886f013a 0x27643c8009101a 0x8d604e85390469 0x88c446823f106d)) (q (w 0x2440687f100da 0x27429c886f10f2 0x14e411a80c7046a 0x27643c8009013a) (w 0xbfc41181c7042d 0x18a40bb81f0818f 0x1f4052c0a50986 0x2234114886f00fb)))) (q (q (q (w 0x20dc14a81bf018e 0x1fc417f82f31046 0x31e43c8009101a 0x22320e3c1af042d) (w 0xa5443781c700fa 0x20343f881bf0446 0x203203ec8790012 0x13c43c8009006a)) (q (w 0x20dc06381ab0f8a 0xf94401403580fa 0x171c2e4850d05ca 0x15c40e986070b7e) (w 0xdec10d83810406 0x5dc25583c30792 0x243f8803510de 0x1f441b80c710f2))) (q (q (w 0xdd42dd874c806b 0x1cc3e28165099a 0x21e4004880d037e 0x13e04e88850af2) (w 0x291c02a83c507f9 0xa8453c85491482 0x1944147405580c6 0xf041e182df02e6)) (q (w 0x217c02a81ad0436 0x2a3406880cb1032 0x49202ac7f114f2 0x20dc027888d033e) (w 0x31c01a882300aa 0x1fc443c8009013a 0x22140e8886e806b 0x14843f8852b0a4e)))))) (q (q (q (q (q (w 0x1f140d78822809f 0x223202ac7f102ba 0x1563f88055023a 0x34c02a80a1106d) (w 0x884442852310de 0xd4027880d115a 0xca01ac0030fe2 0x2012019c93d114e)) (q (w 0x13e3e6880b03a2 0x20840d780a11069 0x79c43687c301a6 0x7da02ac30902ba) (w 0x13c102805503ce 0x14a429280010a42 0xd601a80010a5a 0xa5415a89810d45))) (q (q (w 0x30c1798837037e 0x1a8c44c87d6809f 0xa5405d82b50046 0x36c5044023837e) (w 0x90428f405582ce 0x1c842dd8297125e 0x12bc1bb82b5001a 0x8437e86f90962)) (q (w 0x206424a89b50226 0x1f1426681771412 0x15e4011883700aa 0x30c088806d110a) (w 0x21e4004880d009e 0x6fc14a80a4801b 0x20dc0bb82828043 0x3444680930042)))) (q (q (q (w 0xca4004880d009e 0x1fc413388790696 0xd1c411834d0f4e 0x22b2006c003006a) (w 0xd343d38329009e 0xc01a83471046 0x14ac03688848043 0x92c0bb83c6809f)) (q (w 0x20341c8807103e6 0x13e29087f1009e 0x2214437827d11fd 0x14843f8852b0a4e) (w 0x15417a880c80ab 0x34010804f111a 0x208c3f88267067a 0x360018035068e))) (q (q (w 0x123425683090085 0x30c15a86ab0dde 0xef446e829511de 0x93c2d640218652) (w 0x2764402404383e6 0x7cc1278182809f 0x9f4027805580e2 0x224a036c0010a42)) (q (w 0x7cc3e181cb035e 0x1b4405807102ba 0x4290833d04ce 0x1f610087cc80db) (w 0xd41a6802100da 0x1494294852d0a42 0x202a010c00d0002 0xd41dd8309009e))))) (q (q (q (q (w 0x1494294852d0a42 0x2042027c00d0002 0x9f402a880511fe 0x4292852d0a42) (w 0x1540fb880a80ab 0x14a4296833d04ce 0x84027807d0002 0x42968521006a)) (q (w 0xe440214021801a 0x2084457807104ce 0x843e887fb0cda 0x148401a8347067a) (w 0x429285290a5a 0x171c374400d801a 0x159c47c89e1095a 0x123452a87428043))) (q (q (w 0xd635288db0e2a 0x123437889970dcd 0x13e29188848087 0x1fb202ac47d09fd) (w 0x1b629a81d5030a 0x203ec5251035 0x14a443640938a4a 0x2860b48138813b)) (q (w 0x1edc000852d0ffe 0xc4248815035e 0x14a442340a5801a 0x2abc0868054818f) (w 0x1f6442380931082 0x2124000852d0ffe 0x4294800d0006 0x44e00680031092)))) (q (q (q (w 0x3400180931091 0x9e40e581b4823b 0x16aa092c15906a6 0x164c078847d0aea) (w 0x20a446e8125041e 0x1f642b381a1014a 0x2104089860f0a42 0x14b43ff8071023a)) (q (w 0x3400188490002 0xc4248001018e 0x2c02040a5801a 0x8ac5a6400b8fb2) (w 0x20a446e87450032 0x123437886ad021e 0xca4005879b0186 0x159c4f084ad0342))) (q (q (w 0x1c429288410252 0x1ffc40a85210fb2 0x29442685f90a5a 0x3400188490002) (w 0x212400080c70b26 0x4b2005c003001a 0x16b42da8a7f07e6 0x2784138833f04f2)) (q (w 0x6a40d385090b8e 0x21042b3852d0ffe 0x429087d9023a 0x2c001800d1092) (w 0x344248001018e 0x15ac53240038006 0xc5430384d709a6 0x179441685bf0f92))))))))) (q (q (q (q (q (q (q (q (w 0x21cc41d8295040e 0x15040bd8ac90b26 0x1504564400b8006 0x2e0058827001b) (w 0x28da020c54102f5 0x5fa052c365040e 0x1e62063c48d0a4e 0x149c01b80f18a06)) (q (w 0x157425680c70186 0x28da063c6070c12 0xd94474810f91ae 0x31c4178a19052a) (w 0x15042f285bf0c12 0x2e00580030082 0xf6c58980ef12b5 0x12b406481e508ae))) (q (q (w 0x181c304855d081a 0x4ac2f2847d0b7e 0x206c2a0852709e6 0xe3a005c5930016) (w 0x31e0ac83530b12 0x1c5c077c527072d 0xaec31f86a90aba 0x162c2d54113832a)) (q (w 0x2b24111883a823b 0x15042f285d110e6 0x30c05280f0824b 0x46a078c0030226) (w 0x1ac435b879f0d4a 0xd9405d8a370a06 0x16fc078882f052a 0x1c09285410bca)))) (q (q (q (w 0x2c19480030082 0x23d456c80c88017 0x286c3a540f182d2 0x3c43d9811b899a) (w 0x204c0df800d104e 0x189a005c00b0082 0xe3c10a8587015e 0x237c304856d0ad6)) (q (w 0x362ea85f90fe2 0x49a020c5270279 0x139c32680ff095a 0x130c26586ab083a) (w 0x1a3437a83df07ba 0xd449280410576 0x1e9c061833302a6 0xc42e88790a06))) (q (q (w 0x11f42798527032a 0x10644680b30f8a 0x31c3d380c30225 0x22342fc80410652) (w 0x2c43788230fe2 0x1f1426681908083 0x1e9a057c52700e6 0x10405780c30a06)) (q (w 0x106005882310de 0xa54103882d042d 0x208c4378041106e 0x16d2005c0030016) (w 0x17040b54041844a 0x66c29b85670b7e 0xd7400240af8016 0x1ae451b8acb0fae))))) (q (q (q (q (w 0x4dc378818f0326 0x160df8295091a 0x2ab40d880410a11 0x183430384b90b8e) (w 0x68a020c5390ace 0x2ce49d85d50552 0x3c60d882250a11 0x89c22e83890515)) (q (w 0x3c42e389e10b22 0x11f42d582490166 0xe8c29c856700aa 0x2ce00580af0006) (w 0x12e4556811d0fb9 0x6c42e38ae90982 0x159c020835302b2 0x1f12020c5390fe2))) (q (q (w 0x30c19980730eae 0x2cc41b80410f4e 0x2bc411800b0006 0x17ec25c860a8017) (w 0x2b644b9815a8083 0x1ec40b488f5015f 0x174c40887fd035e 0x15043fd85e51592)) (q (w 0x2ada005c00b101a 0x17ec10840b38302 0x4764c5877481ff 0x222443288810da9) (w 0x237c2ae80ee824b 0x65415d832b024a 0x262c37687170d22 0x49e24686f10d5a)))) (q (q (q (w 0xa64093852700d1 0x20d2093c195026e 0xca40c441299672 0x65424681270de2) (w 0x4ae39a859a824f 0x2224298803703f9 0x1834304855d0bf2 0x2960528128806f)) (q (w 0x14c446f855d02fd 0xca419987a50f56 0x1bc435681950576 0x4e61118798825b) (w 0x17e445b83290225 0xda0aec889027b 0x15844974037897e 0xa6414b897701de))) (q (q (w 0x17bc39f86390e2e 0xaec08986a30d52 0x24941ef80370652 0x654432888109e6) (w 0xc25f815d0a62 0x25ca01bc4bf027a 0x3be2fc885702de 0xde25f803710e6)) (q (w 0x4aa09ec0a50005 0x14c430680350aba 0x23b453e82408257 0x229c38b82990902) (w 0x1a8c35488bf127a 0xca408982bb0bde 0xf341ef83dd0256 0x6542798579124a)))))) (q (q (q (q (q (w 0xc319853104de 0xdc25f813d0257 0x25cc269870482cf 0x5ae0b181f515b2) (w 0x6bc0b9cb39105d 0x59c0b5c16b0f7a 0x264201bc00b006e 0x2d0424a41678b1e)) (q (w 0xd42fd86f50122 0xd62568609116e 0xa6414b82190249 0x1aa445f83550c72) (w 0xaec2f785f90bfa 0x13cc01a83290226 0x123c1ef81950746 0x12b40ae8531025a))) (q (q (w 0x5ca01ac003024e 0x213c4348003000a 0x104c1bf81668123 0x12b445b8857041e) (w 0x21cc2fc85d10122 0xc1d180350fc6 0x25dc4b7892e806b 0x1a4438b854d0ac2)) (q (w 0x1bb40bf8299052e 0x123409b80690de2 0x4aa034c531032a 0xc09e8069095a) (w 0xccc011817280d3 0x21a4436879f0a56 0x2c01b803500d2 0x25cc05940238006)))) (q (q (q (w 0x3bc25f816f036e 0x2c4201ac4bf0016 0xa5c0e74037912a 0x1814497871b0bde) (w 0xdc2a6855d0ac2 0x15e402f81c10c86 0x9bc298863309e6 0x5ac0888195014a)) (q (w 0xc00584bf006a 0xd601180bf018a 0xd43cf8b390271 0x3ba011c0230186) (w 0x134c1084035897e 0x58c0fa89730302 0x2ce43fe4069897e 0x1a43d881af0123))) (q (q (w 0x8ea01ac0351022 0x1d5c3d880a582d2 0xccc2fc8b390ffa 0x135c27340b38006) (w 0x294c04540ef88d6 0x7ec35185f11132 0xd9405d88e9117e 0x18cc59c87fd052a)) (q (w 0x1e5419980b31022 0xc2798523006a 0x20144058801100e 0x60407f8856806b) (w 0x1e540b784bf12e6 0x2c01180350186 0xbec06d80f88047 0xadc14c8086806b))))) (q (q (q (q (w 0x18fa043c68b0d46 0xb42b784370812 0x22e2e8819a805b 0x174c0cd40b39112) (w 0x25740c340f99076 0x232435483db0c72 0x12b43048329056a 0x14ac00281bf052a)) (q (w 0x16fc2e8888101f2 0x9bc27a853d0bca 0x2c05981110006 0x130430240b38046) (w 0x6fc07440ff8ade 0xa5425f816f09d6 0x8c04580f90f56 0x2042059c0b30186))) (q (q (w 0x22e01180b30116 0x16fc2e98a4d0c11 0x262c1b487748167 0x58408540e9875e) (w 0xa541b281bf146e 0x44400188750252 0x12b455d800481f3 0xca419986090166)) (q (w 0x712002c5bf0006 0x38c249400f801e 0x2ce29581c107da 0xa6415a894d0d45) (w 0x3e431980b3001e 0x14f42f280050006 0x1f0a007c4f50222 0x4ea071c1ef02d2)))) (q (q (q (w 0x22ec07cc7b502d2 0x1334071826f0c66 0xb4002800f0986 0x14f42f285bf0ba6) (w 0x1608884f50006 0x22a007c3651151 0x160058023000a 0x5a456c819d0421)) (q (w 0xb43fe81af0f62 0x66c2df85c30ba6 0x22c01180050a7a 0x13ac2698906800b) (w 0x5bc07f87c301de 0x4a43d281af097e 0x38e29e85e50b7e 0x134c0818a310f69))) (q (q (w 0x60427881d908ca 0x12fc0b780ff09d6 0x183c3cc852b0af2 0x2bd2077c63304de) (w 0x3bc1b28a370d66 0x14f42f285d30b7e 0x3e2077c0030c66 0x1abc53540f992e6)) (q (w 0x14ac05d8a371576 0xac4198832b0c12 0xd9445d82950652 0x130c26685a301f2) (w 0x38c137863301de 0x14f42f285bf0ba6 0x2fc06280c30006 0x174c03481de8177))))))) (q (q (q (q (q (q (w 0x14f405d85e50f2a 0x8c00580050186 0x109c29740058116 0x772011c0890b36) (w 0x23840e181970076 0x13544a18a2a80d3 0x22dc10480c908d6 0x22e2e8819b015a)) (q (w 0x2943d98a1b131d 0x17e40018955037e 0xc7c51540a59282 0x13bc0b48b390116) (w 0x130c55c8ac108d6 0x209c2fc85d1014a 0x1fec00580030746 0x16ec38f408b800a))) (q (q (w 0x6fc30e844b0eda 0x18cc59c881306ca 0x2963fd852b0006 0x13343d9816900ad) (w 0x20840458a2f014a 0x262a002c0050016 0x5e40b340578d5a 0x1ce44c580228117)) (q (w 0x9bc37886ed0d5a 0x1324262812f0047 0x14bc38d8076814b 0x15c39e40778d3e) (w 0x15e137859f00ee 0x13ac4b987f70391 0x724275407782de 0x1de25f8076815b)))) (q (q (q (w 0x1e9c3c484bf0265 0x2ee0a8815302aa 0x1bc40bc86cb03d5 0x12d425d848d0fba) (w 0xdfc04540c9895a 0x17540648609041e 0x1e9c199807f106e 0x1cc3e280bb00ee)) (q (w 0x9bc41187f10746 0x2034001800b110a 0x1fe002888d0bf2 0x1e9a045c2b113f1) (w 0x223403f80c300ee 0xaea03bc0051046 0xa44435407f888e 0x24f4453848111da))) (q (q (w 0x15842af83df010e 0x17c01b89250382 0x217443c819509e6 0x208c001863304de) (w 0x22142bc880d0a56 0xde03b800b000a 0x17e00186330149 0x124c47683eb0045)) (q (w 0x18cc3738897114e 0x23b2043c5790a56 0x1c9c2598565133e 0xda438d86610dbe) (w 0x6ec0f040a58c66 0xfe439380590cc2 0x124c2cd83e90aca 0x119434886f70e72))))) (q (q (q (q (w 0x40c3b687670ed2 0xf6c21480a515ea 0x17c043848f091a 0x9bc19983310656) (w 0x15e429580030c66 0x229c0228492814b 0x1a8c0744045912e 0x123421480450d86)) (q (w 0x17c0598087091e 0x14ac001863304de 0xb5c03f40458af2 0x1bc3c4405f83f6) (w 0xfa4232815707f2 0x1b142498089076e 0x1aa435288970e72 0x17c1b4811d0d46))) (q (q (w 0x12341ed8429095e 0x21e40598087091e 0xc319826f10ba 0x15a02fc5790a56) (w 0x123421484ad164a 0x1f140118169091e 0x130c26684c9098a 0xdc052804500be)) (q (w 0x217443c852b0af2 0x1dc3198823101a 0xc0058005110a 0x78c4a6868a8047) (w 0x2e406d80f300b2 0x1a944c482b2806f 0xebc36186c5114e 0xde01b87c506d6)))) (q (q (q (w 0x11d423580db01c1 0x130c26684e90f8a 0x2e43f88037008b 0xde06187a702de) (w 0x15e41188bb106d 0x1cf42618b250111 0x24bc34586910066 0x9bc198832b0116)) (q (w 0xce2bc852b0c66 0x190c38d81e915e9 0x114319826f0166 0xcc02b8037031e) (w 0x1e9c25f816f0a56 0x2e406180c5017e 0x21e403b86330046 0x9bc41187f110ba))) (q (q (w 0x2034001800b110a 0x5e40e4400b800a 0x83c2b7837f0c4e 0x17e43f888b70c0a) (w 0xd9422382b48047 0x25343614033852a 0x1161508862806f 0x18202bc1750879)) (q (w 0xc0c06940598316 0x11e181804680bf 0xc2030c2a10545 0xc0c032403185d6) (w 0x1de2a6828880cb 0x250203fc0710155 0xbbc0024087860e 0x23840cb803a8113)))))) (q (q (q (q (q (w 0x13438b87d703ba 0x1bb435c8691112e 0x8dc24686f10dce 0x29040db8271095a) (w 0x164c13785e90b7e 0x13cc2938307118a 0x6fc44087f910e6 0xc1c524403b8006)) (q (w 0x204441d803b0117 0x1f5c034403b800e 0x225c49e804d0e2e 0x1b9c37686b90d22) (w 0x13627981bf0de2 0x1404480870075 0x159c15e89e08077 0x166c1af807680d3))) (q (q (w 0x229c39c83af11da 0x1b9c37684410d96 0x8dc24681d90de2 0x15e425684b50976) (w 0xca4138826f03fe 0x148405a8835036e 0x292447585bf152e 0x1f544aa85e90bda)) (q (w 0x1c30782ad0006 0x1de51c8004800f 0x11bc3e18b5b120d 0x1b9c35c893d0e96) (w 0x21e0df848d0de2 0x18cc4c98b5b0f79 0x12ec043886d0e0a 0x16fc0db84ad096a)))) (q (q (q (w 0xc183860f0bd2 0x22400380770116 0x6da003c0050076 0x17a42df8169015e) (w 0x28e4183860f1492 0x202c31989930f62 0xc00380911472 0xc3c003c03b000a)) (q (w 0x1cc003c0071172 0xfc12680828077 0x2c004804f00ef 0x1f1444684cd10f2) (w 0x1da027c0070076 0x1f14446800b099a 0x732043c0070076 0x24740668b450176))) (q (q (w 0xc4428633035e 0x13c4378087111a 0xec3e2800b1046 0x14c00c404f800e) (w 0x11f401f894b07e2 0x14843f885d50552 0xffa00cc91d106e 0x1ee401184e5002e)) (q (w 0x3740b88095168a 0x1484038852310de 0x20dc2ea891d0bf2 0x35200bc019110a) (w 0x1d5c06b83330986 0x243e2804f002e 0x21e4411800b0076 0x5e00183a3000e))))) (q (q (q (q (w 0x1e2413680370759 0x23d452381750652 0x1dc40689b5095a 0x1f14266836b02a6) (w 0xbb43f980730f4e 0x20dc446800309ea 0x7b200cc017000e 0x2abc4f080970b8e)) (q (w 0x14e42d5824904e2 0x6443780550ace 0x5c00387f108fa 0xb040d688828033) (w 0x22011c2a113c2 0x12ac106404f8a46 0x36c0b4811f139e 0x9bc4fd405385da))) (q (q (w 0xdac3198087901a 0x21e40278153111a 0x1e9c00c88850006 0x20dc02987c50fe6) (w 0x21a044c007002e 0x221431980890062 0x54c446836b0032 0x1fcc3d380530f8a)) (q (w 0xc0038017106e 0x5c02987c5099a 0x660038837111a 0xeb422782650201) (w 0x50403d861f0372 0x19d43b5874b027e 0x25c425886cb0d72 0x12544da85b90dfa)))) (q (q (q (w 0x1f14266815302ca 0x203428187a700e6 0x641b2885d10f2 0x1c442888d0006) (w 0x19426687c48063 0x2214018888d00ee 0x4c2018c007002e 0xd4401785a7020e)) (q (w 0xbe0b480cf097e 0x10423a846b0029 0xbc1d484e90092 0x1060b480cf097e) (w 0x484026c04d0919 0xebc19480410f4e 0x22a42618085076a 0x9bc29889930f8a))) (q (q (w 0x5c42e8879101a 0x164c27a801906ca 0x223400180310c66 0x21e4018804f000e) (w 0x9c40a14031800e 0x16ac3e28249099a 0x159c23e805500e6 0xc4437888d0a72)) (q (w 0x10600387f1002e 0x42403c8b3d0029 0x4d40988049028e 0x33c25f8351005e) (w 0x18cc007402f82d2 0x119410e400f910a 0x12b4258873909d2 0x14ac16980430d6a)))))))) (q (q (q (q (w 0x132426281bf0af2 0xd9442e800f0986 0x18cc4c987c502d2 0xbc3d3880d110a) (w 0x221431989930f8a 0xc4437805f0082 0xc00c80170fe2 0xe3a007c007111a)) (q (w 0x2a943f8800d00ba 0x142415f8378801b 0x21bc2b389e100d2 0x29c1a485c10a4e) (w 0x1fc429080b1154a 0x76c1d640198bf2 0x26d416987a700f6 0x1b2c35c8675128a))) (q (q (w 0x17e424a80bb0dfa 0x643e2800306c6 0x5c007800d106e 0x12b4245402f800e) (w 0x1ac449d88fb11b6 0x6fc293898f10de 0x643e2802f0986 0x3c00688370006)) (q (w 0x4a00cc007002e 0x75c11c401389b2 0x294c0de829b04ca 0x2ec4c7882d075a) (w 0xf7c00987c506c6 0x22dc574832910de 0x21e44da848f095a 0x642fc80030fe2)))) (q (q (q (w 0x1bf434886b90d96 0x20dc24a86f511b6 0x1c00b800f001a 0x139a009c007110a) (w 0x263c35888db14d2 0x6fc23e80730f8a 0x20dc00180130986 0x5c0078885001a)) (q (w 0x1dc406400d800e 0x4e0038885001a 0xac038807f022d 0xe8c3f880130986) (w 0x148400b800f110a 0xc006880d0012 0x52a006c00710f2 0xabc16088df0426))) (q (q (w 0x13d4009c2ed13ee 0x5c15080070fe2 0x6b41714019801e 0x11415788190582) (w 0x64437802b85da 0x5c15080070fe2 0x660038837001e 0x2ec1d6807b1369)) (q (w 0x19d403987c506c6 0x9bc24a86fd0d96 0x640068003101a 0x3c2fc89450f4e) (w 0x17c007002e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,2072640),(2,1139547607003365496),(3,139104932003860),(4,136350784110696),(5,139100301885560),(6,139096274894868),(7,139654956253204),(8,37887460549781589250162963966414004372),(9,631425893006174121354966925474),(10,119860593524869),(11,139100301492244),(12,1139503072754974740),(13,119860593524871),(14,119860593524883),(15,76776124683523115491508356),(16,12544925513334942113980),(17,5132046386040748148023339894718614),(20,138553096519884),(21,5172640921552904609676665399033976),(22,76473782507623171465060372),(23,1139503072755302420),(25,316951035850177090650483589140),(26,1121496923267915912),(27,2629726),(28,631425893485992129254042910852),(29,139098892206100),(31,16174858409),(34,125906363785349),(35,1139543212245295273),(37,131407210479812),(38,18777495633401980724633757078530629652),(40,74355948497810652570960040),(42,139104396026032),(43,14899970193),(44,1139536611148849264),(45,16913219793),(47,1139536611954204834),(48,77078356052838589461323934),(50,1116992224732897400),(51,23112760234898345183789706768178933011344200736789),(54,1139500324043431977),(57,139104865214584),(58,9335137994716076122276),(59,132502493315092),(62,1026919679208005684),(64,101166412456086),(65,16174842025),(69,16711983285),(71,9335128965523971645602),(73,991333),(75,102266259734690),(78,1080989263015518308),(79,14093884491595489222687),(80,16174620831),(84,5172628522808001532572920202690680),(86,77078171576398351235809400),(93,9335169459979681013791),(99,77078356138405333248000157),(107,423374102792151071),(111,100066162565253),(120,71335183677961894102442152),(122,30226650664503950088331284),(127,1139548160047816861),(130,887310293876850821),(134,1085469776657326242),(135,1391646373409366057),(138,139102919237789),(140,792301272474824569175759085589),(141,69822679662623),(143,101167351980180),(145,9408979013656821596341),(162,9335137994716478775460),(167,32040223973969267557703684),(172,1139514621251829917),(173,9335047910078071242792),(175,119860459266183),(178,69822679760927),(182,626470505813427430125217325218),(188,1148557009710866622),(190,1950094376470650911),(192,14765645984),(204,8855261375687729315861),(205,16712122597),(209,1139547059999326328),(217,1026915284316102788),(256,127555698237603),(259,1400675013140848681),(261,1085492862978392118),(264,981897982156013608),(266,1148522920622260386),(271,6174588996),(272,16174817449),(278,69827109068831),(280,2039977),(281,140202497794205),(312,1139514621721690274),(340,1148557009711145167),(371,127556503273543),(375,16711606453),(386,1139543212245295261),(389,1396151622304079903),(393,8892393620597372477639),(398,140202699489415),(452,16175054993),(455,9408979019151762096290),(476,13355712633),(485,846777347407683732),(492,124804368744580),(504,13826056326),(524,932334193106534532),(567,13208440776057900425257),(595,8892393620597372231855),(641,16980517021),(675,108310486261780),(698,139654017376430),(712,139654017433774),(723,87970997764231),(788,140203706269886),(790,4685927888524717457449),(796,3481897),(798,1787965337157812228),(812,3481873),(825,3514655),(842,1783483730447679532),(850,3416373),(851,160950945671151468505186172948),(854,3547445),(860,3547447),(867,4722911454162711871520),(869,3547457),(870,100617462030469),(889,2810177),(898,1026940575633997924),(904,138548264091780),(928,846777897163571333),(933,1396185707164516383),(943,1134992872366907445),(944,14698152091),(960,68915560935102388437680265),(988,98966516703367),(1012,16175112325),(1017,139100503318685),(1036,1116993323036344440),(1046,1396151622304153631),(1097,1080963974248079414),(1100,3383607),(1102,1135012667871715449),(1105,170428463505461),(1108,576530577600528439),(1113,101165741293704),(1115,140204712886460),(1116,16711614633),(1126,101716973256744),(1133,3416405),(1135,140204713017532),(1140,1387144422915194909),(1141,16712081592),(1146,16175038624),(1155,1080983771162443888),(1161,101708449873960),(1162,833251696594714652),(1166,101716167950390),(1180,70376864907284),(1181,1148557009375502556),(1184,17114800312),(1185,17114464415),(1186,139104999612573),(1189,9335137996364538290345),(1201,1044936280432255140),(1203,1144046255405473857),(1208,3514711),(1209,16980222112),(1218,828761849185280148),(1223,1396151622304055327),(1225,70377267453983),(1229,101166412464276),(1238,139654889455711),(1242,6308986900),(1248,828761849185173637),(1264,1139548160853319868),(1283,67102172214685994126139542),(1285,132504440086664),(1286,14899970205),(1288,38387564029692099004981277),(1290,1135039057156775977),(1295,101165808377992),(1299,77078097884006443725979810),(1305,1396151622304178207),(1316,16711983288),(1334,86441664383096057816629265),(1335,96718751587136349269319728),(1339,267426484283635801780595769380),(1351,9335043396581295685780),(1352,77078356084380282144030774),(1377,197366498385958),(1387,14899863712),(1388,13892845727),(1389,66194592298161547586437254),(1392,14966907014),(1393,101167217770629),(1395,1139548159645024417),(1417,16175055008),(1420,8590925894),(1430,1396185707835744309),(1436,2039991),(1452,132505916407953),(1453,1695903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x14c409184ad0099 0x1c42e887909ea 0x34001826f002e 0x5f43784031801e) (w 0x26432c86c88083 0x1e240138025075a 0x15c0a7832908ca 0x12b425888b709ce)) (q (w 0x130c018848d091e 0x2ec02084c706c6 0xec3e2802f0996 0x3c2fc89450f4e) (w 0x341378019002e 0x1c43c8003101a 0x17c291886e801f 0x3c00487f10033))) (q (q (w 0x3400b800710f2 0xe40828082800f 0x3e04785aa801b 0xfa41d686f30931) (w 0xf43c483f904da 0x2704162832902ea 0x203403580d10e82 0x68a00bc2ed0542)) (q (w 0xe245ac80a308be 0x9b43c4806f02ea 0x2b2012c47d04b2 0x135456b40278302) (w 0x9e4b980270346 0xb1a009c2a10025 0xbe0c682c101d6 0x6fc279852714ee)))) (q (q (q (w 0x2b9c46f80610aba 0x5d43c4826d0bf2 0xc2a018c1771092 0xca41d686c31132) (w 0xc61b180310073 0xae3f882a10055 0x1ad431c802f03b9 0x1840df852b131e)) (q (w 0x17e44f08ae7110a 0x5d43c4826d0f8a 0xac41b81771092 0xc4c1f8402b8072) (w 0x14fc505847d0ace 0x20c082801e805f 0xc0c02f800c8073 0x6fc561846e801b))) (q (q (w 0x1144c280a88077 0xf63f882ed0542 0x2a3c2fe822f0021 0x25141a881150c1a) (w 0x5a406f4011897e 0x261407d80f70366 0x17a42e28781058a 0x1c05c83071672)) (q (w 0x16002808b000a 0x10640d80c30f3d 0x2c00380b90021 0x1f140a880308023) (w 0x1cc0128031804e 0x20dc001886f101a 0x143f8800b0026 0x9bc03980308087))))) (q (q (q (q (w 0x4c41b8043110a 0x2c437880d0fe2 0x6ca009c003000a 0xa841628985002e) (w 0xcd41d6401785da 0x1bf431e86cb0d2a 0xa6c24a81bd0372 0x5c41b81650236)) (q (w 0x1f14266815306d6 0x2e4039847d004a 0x2c406885d10f2 0x443d380bd0182) (w 0x4c4468003000e 0xdc1da4017800a 0x1f14266815306d6 0x2214319826f00e6))) (q (q (w 0xc009888d002e 0x1400887a7101a 0x1b0c08c813e8023 0x54c35b88990ce6) (w 0x4c0df874a8027 0xdd4266880d004a 0x5e00280728027 0x161c2d882470c51)) (q (w 0x68c13884d508e2 0x159c3f8893b11be 0x9241388022804b 0x20dc2d5881905da) (w 0x14e402a87e908fa 0x1e9c2b387f10026 0x1c012888d060a 0x1400b87c50022)))) (q (q (q (w 0x9a009c0030016 0x54c3e283630056 0xf44a288370f4e 0x4400380b90bf2) (w 0x9bc00580170f8a 0x144068013110a 0xca450840118006 0xa843f982c30f4e)) (q (w 0x18cc4c9883705da 0x22141378011111a 0x1c05c80030026 0x1400b87c5101a) (w 0x2e11880058016 0x9c408681cb03f1 0x19a008c3cb067e 0xd943e288a90986))) (q (q (w 0x221444686331326 0x5bc0018503004e 0x1448e80c30f4e 0x5bc4cd800b000e) (w 0x2e441180c30f4e 0x4e0058005000e 0x5e00281d5119a 0x44006c00d0071)) (q (w 0x11c3f8806500e2 0x2405c8521002e 0x4c003800510f2 0x6444240078016) (w 0x140048013000e 0x1600587f110f2 0x1e29685251009 0x26294852d1015)))))) (q (q (q (q (q (w 0x1e00280070001 0x1f32005c52d1021 0xaa40ad401180da 0x244c48a80c3005a) (w 0x24ec4f080c70a5a 0x4429085f90baa 0xb2c0028001000e 0x12c06185468027)) (q (w 0x11f428185ab122a 0x2c318852d1226 0xc29082cb0026 0x1400080070ace) (w 0x9c42c485aa8027 0x159c2fc89e108fa 0x1540078020802f 0x17743a488db08fa))) (q (q (w 0xc4400b800b0c62 0x175c00385670026 0x4400183a30a42 0x2a42007c0050002) (w 0x4e48384d1096a 0x14000800f0011 0x12d426984ea801f 0x161c2968210802f)) (q (w 0x24ec2d584b50976 0x159c290800b08fa 0x2e00380050002 0xc84028814d0f69) (w 0x11741ad836b02a2 0x29bc2e085cd012e 0x164423083af0d8e 0x96407882270492)))) (q (q (q (w 0x148423e80550b56 0x1b2c30785670022 0xca431885dd0ea6 0x11f425380548033) (w 0x236c010801904e2 0x2c31885dd0e92 0xc29080070ace 0x3c00280010022)) (q (w 0x1e00280010012 0x12004c52510e5 0x284003400b8126 0x5640208076801f) (w 0x1c1425d856b0c1a 0x289c2c484c309a2 0x11f44a58215071e 0x175415485250fc6))) (q (q (w 0x400480070a42 0x140c0204009800a 0x1ef441780d701ea 0x1f400780090016) (w 0x2600280030002 0x3c005822d0f79 0x2600280030012 0x16ac13c8575007d)) (q (w 0x242b3847d00aa 0x140008521000e 0x1c40af802e8017 0x24ec25a84bb007e) (w 0x2600480070016 0x1400085250415 0x36c00f400b8596 0x3c040801e801f))))) (q (q (q (q (w 0xbac005860f0d9a 0x802005c009000e 0x284006400f8a42 0x2c181800f0606) (w 0x2400380050002 0x7400a83d88017 0x171c4f0816d0036 0x1d40a284b50976)) (q (w 0x2400581a900b2 0x272004c0070b26 0xf6c173400b8a4a 0x429089391632) (w 0x140058000801b 0x14a4410400b8012 0x1c038800c801f 0x14a40cc400d800a))) (q (q (w 0x4007800d0186 0x2400381d5000a 0x89c17b8962801b 0x8542b881a511be) (w 0xb2c016801302f2 0x2c3f685d50bf2 0x140008521000e 0x30c0cc40118012)) (q (w 0x259c31a88210022 0x7540028003001a 0x2222006c009000e 0x12fc1194011965a) (w 0x14a43d287c30022 0x224c14a88e9105a 0x1d4c35c86ad001e 0x3400480010bba)))) (q (q (q (w 0x241a007c0050006 0x460b48b5b002e 0x443e180f501ad 0x2c27a8521005a) (w 0x20d441089670bf2 0x3c31a8001001a 0x3600480050006 0x13ac0c084d1120d)) (q (w 0x1e9425f816f01fe 0x17e4410800d0186 0xc00789670c6a 0xe0058009000a) (w 0x1484181820100bd 0x2c00380050002 0xdd401d40038006 0x1e3198032800b))) (q (q (w 0x203a004c0031049 0x1494438400b861e 0xc2948886801b 0x22741dc400f8002) (w 0x3c0018221007e 0x44296880e8023 0x87a008c0030002 0x139c1f483db095a)) (q (w 0x4e23e803f0106 0x4c57083e30639 0x44447803f0106 0x4001852d101e) (w 0x34000400f801e 0x2832000c00f0006 0x23a4425400d896e 0xc1c2f4400f861a))))))) (q (q (q (q (q (w 0x1d8456d40118012 0x169a009c05b08fe 0xab40b480130f72 0x2c45c880e8027) (w 0x4c006805a8017 0x250c26c85d10022 0x13c425e87a88027 0x1ac4352805b11d2)) (q (w 0x20e442582951466 0x4417d830d01ca 0x135426880290ba2 0x55c35340159282) (w 0x1ea43af835b0186 0x1e2c50a81950c4e 0x11fc43885ff001a 0x13bc589819b00b6))) (q (q (w 0x250418680e51096 0x5e2e880110016 0x5c26c80150f8d 0x5e59c8838802b) (w 0x28cc0cd820710e1 0xbec18688391096 0x1744008800b1282 0x6400987c68033)) (q (w 0x43c0074013802a 0xa427884bd0f52 0x209414a800b00b6 0xbec41c8365060e) (w 0x4c447830d1096 0x28540618006802b 0x1ea43af847f110e 0x134c00684ef1626)))) (q (q (q (w 0x4c447800b002a 0xc3442582fb1072 0x5a456c8307104a 0x245718710800f) (w 0x287c459862d01b2 0x292450a83f510e2 0x1c23e847f0bda 0x5a4009888f0016)) (q (w 0x1ee404d808c8013 0x47c01a8a070292 0x20e406d82fb05de 0x134c00687610012) (w 0x260b4805b0836 0x130c41280c31369 0xa425e87a9095a 0x13c427784d309ae))) (q (q (w 0x1e02004c1690012 0x18c3888a490196 0x17144e0800b03aa 0x24156801102d2) (w 0x22cc06c8710801b 0x17144e0800d143e 0x5a400482ad0022 0x1400b4007800e)) (q (w 0x29244758871110e 0x1f1c009888f0016 0x3f45364005800e 0x18c20c878b016e) (w 0x137c07680e700de 0x170c2e284a307fe 0x2c4c47a87e908fa 0x21c4443819b0a7a))))) (q (q (w 0x5bc1f48207013e 0x1fd400787a90932 0x26b414a830d1096 0x25c433986b10d4a) (w 0x228c35c876d0d6e 0xdd40058307104a 0x1c3e38013111e 0x1600282fb1072)) (w 0xc00280011115 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u108 := (R u112 (R u100 (R u76 Z2267 76) 100) 112)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1053 21),(R (R u100 Z1870 100) u108 108),(R u121 Z3144 121)⟩,⟨⟨(R Z326 u5 5),Z4160,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1221,(R u100 Z2056 100),Z3495⟩,⟨Z621,Z1433,(R Z2567 u58 58),Z3745⟩,⟨(R u21 (R u1 Z847 1) 21),Z1584,(R u51 Z2823 51),Z3905⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,(R u21 Z1085 21),Z1905,Z3257⟩,⟨Z403,(R u121 Z1265 121),(R u37 Z2291 37),Z3560⟩,⟨Z687,(R u85 Z1481 85),Z2647,Z3789⟩,⟨Z920,Z1605,Z2885,Z3955⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R u21 Z1144 21),Z1958,Z3323⟩,⟨(R u42 Z477 42),(R Z1336 u122 122),Z2375,Z3613⟩,⟨(R Z749 u11 11),Z1536,(R u100 Z2690 100),Z3835⟩,⟨(R u51 Z946 51),(R Z1654 u128 128),(R u121 Z2936 121),Z3976⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4099 u62 62),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1190,(R u101 Z2000 101),Z3408⟩,⟨(R u76 Z592 76),Z1389,(R u112 Z2465 112),Z3670⟩,⟨Z806,Z1558,Z2766,Z3880⟩,⟨(R Z1014 u28 28),(R Z1735 u36 36),(R (R (R Z3077 u28 28) u44 44) u59 59),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u37 Z1878 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z343,Z4164,Z343,Z343⟩,Z1227,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3505⟩,⟨Z648,(R u76 Z1437 76),(R Z2589 u122 122),Z3752⟩,⟨(R u85 (R u65 Z873 65) 85),Z1588,Z2841,Z3915⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R Z3261 u128 128)⟩,⟨(R u1 Z414 1),(R u121 Z1277 121),(R u101 Z2322 101),Z3568⟩,⟨Z695,Z1500,(R u51 Z2652 51),Z3813⟩,⟨Z924,Z1621,Z2898,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z3331⟩,⟨(R u76 Z486 76),(R Z1340 u122 122),(R u43 Z2399 43),Z3617⟩,⟨Z772,Z1540,(R Z2695 u115 115),Z3859⟩,⟨Z957,(R Z1658 u128 128),(R u121 Z2941 121),Z3980⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4142,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1196,(R (R Z2033 u36 36) u48 48),Z3449⟩,⟨(R u76 Z602 76),Z1421,(R u112 (R Z2483 u108 108) 112),Z3708⟩,⟨(R u112 (R u76 Z810 76) 112),Z1562,Z2792,Z3884⟩,⟨Z1021,Z1765,(R (R (R Z3101 u108 108) u122 122) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4033,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),Z3225⟩,⟨Z353,Z1232,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3515⟩,⟨(R Z668 u69 69),Z1442,(R u51 Z2606 51),Z3763⟩,⟨Z896,Z1595,(R Z2858 u115 115),Z3941⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),(R u101 Z1932 101),Z3271⟩,⟨(R u65 Z443 65),Z1305,(R u42 Z2347 42),Z3574⟩,⟨Z720,Z1511,Z2660,Z3823⟩,⟨Z930,(R Z1629 u28 28),(R Z2909 u128 128),Z3963⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z3341⟩,⟨(R u76 Z499 76),(R (R (R Z1365 u11 11) u28 28) u59 59),(R u112 Z2411 112),Z3635⟩,⟨Z777,Z1545,(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨Z979,(R u37 (R u1 Z1678 1) 37),(R u121 Z3026 121),Z3984⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4146 u62 62),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1201,(R u112 Z2045 112),Z3463⟩,⟨(R u76 Z612 76),Z1425,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3715⟩,⟨(R u112 Z819 112),Z1569,Z2797,Z3897⟩,⟨Z1036,(R (R Z1817 u107 107) u115 115),(R u57 Z3117 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u101 Z1894 101),(R Z3233 u59 59)⟩,⟨Z379,(R u57 Z1245 57),(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3524⟩,⟨Z677,(R u21 Z1461 21),(R (R u51 Z2616 51) u59 59),Z3783⟩,⟨Z901,Z1599,Z2880,Z3945⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4063 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u101 Z1937 101),Z3318⟩,⟨Z459,(R Z1313 u58 58),Z2365,Z3579⟩,⟨Z734,Z1527,(R u100 Z2685 100),Z3829⟩,⟨Z941,Z1634,(R u57 Z2925 57),Z3967⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,Z1182,(R u101 Z1996 101),Z3395⟩,⟨(R u76 Z543 76),Z1379,(R u112 Z2418 112),Z3663⟩,⟨(R (R Z799 u12 12) u48 48),Z1551,(R u101 (R u85 Z2745 85) 101),Z3870⟩,⟨Z995,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3073 u44 44) u58 58) u59 59),Z3988⟩⟩,⟨⟨⟨Z291,Z4156,Z291,Z291⟩,Z1215,(R u100 Z2050 100),Z3488⟩,⟨(R (R u76 Z616 76) u108 108),Z1429,Z2551,Z3721⟩,⟨(R u112 Z823 112),Z1577,(R u51 Z2811 51),Z3901⟩,⟨Z1040,(R (R u100 Z1866 100) u108 108),(R u121 Z3132 121),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4021,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1057 21),(R u37 Z1873 37),Z3204⟩,⟨⟨Z331,Z4161,Z331,Z331⟩,Z1222,(R u112 Z2057 112),Z3496⟩,⟨Z622,(R u76 Z1434 76),Z2580,Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),Z1585,(R u51 Z2824 51),Z3910⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4047,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),(R u37 Z1906 37),(R Z3258 u128 128)⟩,⟨Z404,(R u121 Z1268 121),(R u101 Z2304 101),Z3563⟩,⟨Z690,(R u85 Z1487 85),(R u51 Z2648 51),Z3791⟩,⟨Z921,Z1606,Z2888,Z3956⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,(R u37 Z1959 37),Z3325⟩,⟨(R u42 Z478 42),(R Z1337 u122 122),Z2382,Z3614⟩,⟨Z753,Z1537,Z2691,Z3841⟩,⟨(R u51 Z954 51),(R Z1655 u128 128),(R u121 Z2937 121),Z3977⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4100 u62 62),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1191,Z2009,Z3410⟩,⟨(R u76 Z596 76),Z1390,(R u112 Z2470 112),Z3689⟩,⟨(R u112 Z807 112),Z1559,(R Z2777 u62 62),Z3881⟩,⟨(R Z1015 u28 28),(R u100 Z1750 100),Z3087,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4030,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1064 85),(R u37 Z1879 37),(R Z3209 u122 122)⟩,⟨⟨(R Z348 u69 69),(R Z4165 u62 62),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1229,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3508⟩,⟨Z650,Z1438,(R Z2591 u122 122),Z3754⟩,⟨(R u85 (R u65 Z875 65) 85),Z1589,Z2842,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R Z3262 u128 128)⟩,⟨(R (R Z429 u11 11) u41 41),Z1282,Z2325,Z3569⟩,⟨Z697,Z1501,(R u51 Z2654 51),Z3816⟩,⟨Z925,Z1626,(R Z2906 u128 128),Z3960⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4077 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z3333⟩,⟨(R u76 Z488 76),Z1341,(R u43 Z2400 43),Z3619⟩,⟨Z773,Z1541,Z2700,Z3860⟩,⟨Z967,Z1659,(R u121 Z2942 121),Z3981⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4143,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1197,(R u112 (R u100 Z2042 100) 112),Z3454⟩,⟨(R u76 Z603 76),Z1422,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3710⟩,⟨(R u112 Z813 112),Z1563,Z2793,Z3885⟩,⟨Z1022,(R u51 (R u43 Z1782 43) 51),(R (R Z3102 u108 108) u122 122),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),(R u101 Z1889 101),Z3227⟩,⟨Z370,Z1235,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3517⟩,⟨(R Z669 u69 69),(R u21 Z1449 21),(R u51 Z2610 51),Z3775⟩,⟨Z897,Z1596,Z2859,Z3942⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z3273⟩,⟨(R u65 Z447 65),(R (R Z1310 u28 28) u58 58),(R (R Z2353 u48 48) u62 62),Z3575⟩,⟨Z722,Z1512,Z2662,Z3826⟩,⟨Z932,Z1630,(R Z2910 u128 128),Z3964⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R u101 Z1986 101),Z3351⟩,⟨(R Z510 u106 106),(R (R (R Z1366 u11 11) u28 28) u59 59),(R u112 Z2412 112),Z3637⟩,⟨Z780,Z1546,(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨(R Z985 u115 115),(R u101 (R u65 Z1692 65) 101),(R u121 Z3029 121),Z3985⟩⟩,⟨⟨⟨Z258,Z4147,Z258,Z258⟩,Z1202,(R u112 Z2046 112),Z3465⟩,⟨(R (R u76 Z613 76) u108 108),(R u76 Z1426 76),(R u57 (R u51 Z2490 51) 57),Z3716⟩,⟨(R u76 Z820 76),Z1571,Z2799,Z3898⟩,⟨Z1037,(R u100 Z1857 100),(R u57 Z3118 57),(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u101 Z1895 101),(R Z3234 u59 59)⟩,⟨Z386,(R u57 Z1248 57),(R u37 Z2278 37),Z3525⟩,⟨Z681,(R u21 Z1462 21),(R (R u51 Z2618 51) u59 59),Z3784⟩,⟨Z903,Z1600,Z2881,Z3946⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u101 Z1939 101),Z3319⟩,⟨Z465,(R (R Z1314 u28 28) u58 58),(R u112 Z2369 112),Z3606⟩,⟨Z744,Z1529,Z2686,Z3830⟩,⟨(R u51 Z943 51),Z1643,(R u57 Z2927 57),Z3968⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4096,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1187,(R u101 Z1997 101),Z3399⟩,⟨(R u76 Z544 76),Z1384,Z2424,Z3665⟩,⟨(R (R Z800 u12 12) u48 48),Z1553,(R u101 (R u85 Z2746 85) 101),Z3871⟩,⟨Z996,Z1712,(R (R (R Z3074 u28 28) u58 58) u59 59),Z3989⟩⟩,⟨⟨⟨Z305,Z4157,Z305,Z305⟩,Z1216,(R u112 Z2051 112),Z3489⟩,⟨(R (R u76 Z617 76) u108 108),(R u76 Z1430 76),(R Z2562 u58 58),Z3722⟩,⟨Z830,Z1580,(R u51 Z2813 51),Z3902⟩,⟨Z1041,(R u100 Z1867 100),(R u121 Z3137 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4026,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,Z1223,(R (R Z2112 u106 106) u107 107),Z3501⟩,⟨(R Z642 u5 5),Z1435,Z2586,Z3747⟩,⟨(R u85 (R u65 Z862 65) 85),Z1586,Z2830,Z3913⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R Z3259 u128 128)⟩,⟨Z405,(R u121 Z1271 121),(R u101 Z2311 101),Z3564⟩,⟨Z692,(R u85 Z1490 85),(R u51 Z2649 51),Z3792⟩,⟨Z922,Z1610,Z2889,Z3957⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z3327⟩,⟨(R u42 Z479 42),(R Z1338 u122 122),(R u43 Z2394 43),Z3615⟩,⟨Z761,Z1538,(R u100 Z2692 100),Z3854⟩,⟨(R u51 Z955 51),(R Z1656 u128 128),(R u121 Z2938 121),Z3978⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4101,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1193,Z2011,Z3412⟩,⟨(R u76 Z597 76),Z1391,(R u112 Z2476 112),Z3690⟩,⟨(R u76 Z808 76),Z1560,(R Z2778 u62 62),Z3882⟩,⟨Z1016,(R u100 Z1754 100),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4031,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R u37 Z1882 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z349 u69 69),Z4166,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1230,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3509⟩,⟨(R Z665 u69 69),(R u76 Z1439 76),(R Z2592 u122 122),Z3756⟩,⟨Z883,Z1591,Z2852,Z3917⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),(R u37 Z1912 37),Z3263⟩,⟨(R u65 Z434 65),Z1288,Z2329,Z3570⟩,⟨Z698,Z1503,(R u51 Z2656 51),Z3818⟩,⟨Z927,(R Z1627 u28 28),(R Z2907 u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z3337⟩,⟨(R u76 Z496 76),(R (R Z1363 u28 28) u59 59),(R u43 Z2401 43),Z3620⟩,⟨Z774,Z1542,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨Z968,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z3982⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4144,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1199,(R u100 Z2043 100),Z3456⟩,⟨(R u76 Z605 76),(R u76 Z1423 76),(R (R u112 Z2485 112) u128 128),Z3712⟩,⟨(R u76 Z815 76),Z1565,Z2794,Z3886⟩,⟨Z1028,(R u51 (R u43 Z1785 43) 51),(R (R (R Z3104 u108 108) u122 122) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u101 Z1891 101),Z3231⟩,⟨Z376,(R u57 Z1239 57),(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3521⟩,⟨(R Z670 u69 69),(R u21 Z1452 21),(R u51 Z2613 51),Z3776⟩,⟨Z898,Z1597,Z2861,Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4061,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z3282⟩,⟨(R u65 Z449 65),(R (R Z1311 u28 28) u58 58),(R u112 Z2358 112),Z3577⟩,⟨Z723,Z1514,Z2665,Z3827⟩,⟨Z934,(R Z1631 u28 28),(R Z2911 u128 128),Z3965⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R u101 Z1987 101),Z3353⟩,⟨(R u76 Z539 76),(R (R Z1367 u11 11) u59 59),(R u112 Z2416 112),Z3641⟩,⟨Z785,Z1547,(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨Z989,(R u101 (R u65 Z1698 65) 101),(R u121 Z3038 121),Z3986⟩⟩,⟨⟨⟨Z262,Z4154,Z262,Z262⟩,Z1213,(R u112 (R u100 Z2048 100) 112),Z3467⟩,⟨(R (R u76 Z614 76) u108 108),Z1427,Z2541,Z3718⟩,⟨(R u112 (R u76 Z821 76) 112),Z1572,Z2802,Z3899⟩,⟨Z1038,(R u100 Z1863 100),(R u57 Z3124 57),(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u101 Z1901 101),(R Z3236 u59 59)⟩,⟨Z400,(R u57 Z1251 57),(R u37 Z2284 37),Z3536⟩,⟨Z683,(R u21 Z1464 21),(R (R u51 Z2619 51) u59 59),Z3786⟩,⟨Z906,Z1601,Z2882,Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u101 Z1940 101),Z3321⟩,⟨(R u42 Z466 42),Z1325,(R u112 Z2370 112),Z3609⟩,⟨(R Z745 u11 11),Z1530,(R u100 Z2687 100),Z3832⟩,⟨Z944,Z1644,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3973⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4097,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1188,(R u101 Z1998 101),Z3401⟩,⟨(R u76 Z546 76),Z1387,Z2428,Z3666⟩,⟨(R u76 Z804 76),Z1554,Z2753,Z3872⟩,⟨(R Z1011 u28 28),(R u42 Z1729 42),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3990⟩⟩,⟨⟨⟨Z308,(R Z4158 u62 62),Z308,Z308⟩,Z1217,(R u112 (R u100 Z2054 100) 112),Z3491⟩,⟨Z618,Z1431,(R Z2563 u58 58),Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),Z1582,Z2814,Z3903⟩,⟨(R u21 Z1049 21),(R (R u100 Z1868 100) u108 108),(R u121 Z3138 121),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1060 85),(R u37 Z1876 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z335,(R Z4163 u62 62),Z335,Z335⟩,Z1226,(R u42 Z2135 42),Z3503⟩,⟨Z645,(R u76 Z1436 76),(R Z2588 u122 122),Z3749⟩,⟨(R u85 (R u65 Z868 65) 85),Z1587,Z2840,Z3914⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4049,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R Z3260 u128 128)⟩,⟨Z406,(R u121 Z1274 121),(R u101 Z2317 101),Z3566⟩,⟨Z694,(R u85 Z1493 85),(R u51 Z2651 51),Z3810⟩,⟨Z923,Z1614,Z2897,Z3958⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u37 Z1961 37),Z3328⟩,⟨(R Z480 u12 12),(R Z1339 u122 122),(R u43 Z2395 43),Z3616⟩,⟨Z763,Z1539,(R u100 Z2693 100),Z3858⟩,⟨(R u51 Z956 51),(R Z1657 u128 128),(R u121 Z2939 121),(R Z3979 u62 62)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4102,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1194,(R (R Z2032 u36 36) u48 48),Z3415⟩,⟨(R u76 Z599 76),Z1392,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3707⟩,⟨(R u76 Z809 76),Z1561,Z2790,Z3883⟩,⟨Z1020,(R Z1763 u106 106),(R (R Z3100 u122 122) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4032 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u37 Z1885 37),Z3211⟩,⟨⟨(R Z350 u69 69),(R Z4167 u62 62),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1231,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3512⟩,⟨(R Z666 u69 69),(R u76 Z1440 76),(R Z2593 u122 122),Z3757⟩,⟨Z894,Z1592,(R Z2855 u115 115),Z3940⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4057,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z3269⟩,⟨(R u65 Z437 65),Z1293,(R u42 Z2336 42),Z3572⟩,⟨Z719,Z1506,Z2658,Z3822⟩,⟨Z929,(R Z1628 u28 28),Z2908,Z3962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z3339⟩,⟨(R u76 Z497 76),(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2406 u48 48),Z3632⟩,⟨Z775,Z1544,(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨Z970,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z3983⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4145,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1200,(R u100 Z2044 100),Z3458⟩,⟨(R u76 Z608 76),Z1424,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3713⟩,⟨(R u112 (R u76 Z816 76) 112),Z1566,Z2796,Z3896⟩,⟨Z1033,(R u100 Z1798 100),Z3105,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1892 101),(R Z3232 u59 59)⟩,⟨Z377,(R u57 Z1242 57),(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3522⟩,⟨Z671,(R u21 Z1458 21),(R (R u51 Z2615 51) u59 59),Z3780⟩,⟨Z899,Z1598,Z2863,Z3944⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u101 Z1936 101),Z3317⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),(R u112 Z2359 112),Z3578⟩,⟨Z724,Z1517,Z2684,Z3828⟩,⟨Z936,(R Z1632 u28 28),(R u57 Z2923 57),Z3966⟩⟩,⟨⟨⟨Z139,Z4094,Z139,Z139⟩,Z1180,(R u101 Z1995 101),Z3390⟩,⟨(R u76 Z541 76),Z1368,(R u112 Z2417 112),Z3661⟩,⟨Z791,Z1550,(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨Z990,(R u101 (R u65 Z1703 65) 101),Z3052,Z3987⟩⟩,⟨⟨⟨Z284,Z4155,Z284,Z284⟩,Z1214,(R u100 Z2049 100),Z3475⟩,⟨(R (R u76 Z615 76) u108 108),(R u76 Z1428 76),Z2547,Z3719⟩,⟨(R u112 (R u76 Z822 76) 112),Z1574,Z2806,Z3900⟩,⟨Z1039,(R (R u100 Z1865 100) u108 108),(R Z3129 u62 62),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R Z3237 u59 59)⟩,⟨Z402,Z1256,(R u37 Z2290 37),Z3559⟩,⟨Z684,(R u85 Z1475 85),(R (R u51 Z2620 51) u59 59),Z3787⟩,⟨Z908,Z1603,Z2884,Z3953⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,(R u21 Z1142 21),(R u101 Z1941 101),Z3322⟩,⟨(R u42 Z469 42),Z1331,(R u112 Z2371 112),Z3612⟩,⟨(R Z747 u11 11),Z1533,(R u100 Z2689 100),Z3833⟩,⟨(R u51 Z945 51),Z1646,(R u121 Z2935 121),Z3975⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4098,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1189,(R u101 Z1999 101),Z3403⟩,⟨(R Z564 u107 107),Z1388,(R Z2434 u107 107),Z3668⟩,⟨Z805,Z1557,Z2765,Z3875⟩,⟨(R Z1013 u28 28),(R u42 Z1732 42),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3991⟩⟩,⟨⟨⟨Z309,(R Z4159 u62 62),Z309,Z309⟩,Z1219,(R u112 (R u100 Z2055 100) 112),Z3493⟩,⟨Z619,(R u76 Z1432 76),(R Z2565 u58 58),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),Z1583,Z2815,Z3904⟩,⟨(R u21 Z1052 21),(R (R u100 Z1869 100) u108 108),(R u121 Z3143 121),Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
