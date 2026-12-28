import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2751149 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16040452239) (lf 69825498701903) (lf 3178833)) (node (lf 113810124972175) (lf 68723570810909) (lf 7584194637) (lf 3506559)) (node (lf 10330573015638421454868) (lf 1044949476249747592) (lf 2056315) (lf 10330573015638421454868)) (node (lf 88521223381137) (lf 132505178579089) (lf 3514795) (lf 88521223381137))) (node (node (lf 11074183301) (lf 12282405043) (lf 17114587295) (lf 3490145)) (node (lf 12013756563) (lf 69823216705567) (lf 69826438291535) (lf 126456051843126)) (node (lf 102815008792731) (lf 14832771277) (lf 1711436586065559612) (lf 102815008792731)) (node (lf 3691372583) (lf 1531274456747098180) (lf 3440925) (lf 3691372583))) (node (node (lf 13355901063) (lf 846777897163571364) (lf 1153045214564941984) (lf 3309933)) (node (lf 99516339658901) (lf 5167980613) (lf 1657386792662171728) (lf 99516339658901)) (node (lf 8117414155484147122316) (lf 14966989007) (lf 14093884494345342271550) (lf 8117414155484147122316)) (node (lf 162730942447624) (lf 1794139) (lf 3178801) (lf 162730942447624))) (node (node (lf 110511187435657) (lf 828762948696850582) (lf 13208400242012120989734) (lf 3252619)) (node (lf 100615985504407) (lf 13490512007) (lf 679987) (lf 100615985504407)) (node (lf 1318945) (lf 53331750363153) (lf 17249050849) (lf 1318945)) (node (lf 12684992653) (lf 8389369933) (lf 3350935) (lf 12684992653)))) (node (node (node (lf 9798992004) (lf 7583703057) (lf 12913288357382577569822) (lf 3391829)) (node (lf 44533509398537) (lf 139100906021045) (lf 8389501005) (lf 1179664)) (node (lf 88520954929301) (lf 745551) (lf 8523833435) (lf 88520954929301)) (node (lf 725166411895472272) (lf 8855378520966094717072) (lf 3326221) (lf 725166411895472272))) (node (node (lf 1105927) (lf 12282388627) (lf 53332690051105) (lf 3391845)) (node (lf 3556941843) (lf 69823216607263) (lf 13503584177088541343790) (lf 1966192)) (node (lf 981886983952621714) (lf 15906480325) (lf 141304224653501) (lf 981886983952621714)) (node (lf 6912532487) (lf 1531274456746983444) (lf 3375401) (lf 6912532487))) (node (node (lf 4899020807) (lf 846777897163456660) (lf 843875) (lf 3342703)) (node (lf 810733705035423890) (lf 565253) (lf 141303419363537) (lf 810733705035423890)) (node (lf 88521357615255) (lf 13893165199) (lf 141304358756543) (lf 88521357615255)) (node (lf 1532077) (lf 14967087323) (lf 3424565) (lf 1532077))) (node (node (lf 900803498022609028) (lf 12416639157) (lf 1071984270166999238) (lf 3375485)) (node (lf 10671546515) (lf 1035941177416278150) (lf 2056371) (lf 10671546515)) (node (lf 53328528793625) (lf 101553901350691461298487312) (lf 3162371) (lf 53328528793625)) (node (lf 3288719399) (lf 139103322218715) (lf 3342663) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 131953275027628) (lf 17114603743) (lf 3539285)) (node (lf 7674638247921714299016) (lf 139100905971869) (lf 139104396091565) (lf 126454038577176)) (node (lf 720660063086346376) (lf 1794255) (lf 16980599003) (lf 720660063086346376)) (node (lf 3557072901) (lf 1728595) (lf 3277079) (lf 3557072901))) (node (node (lf 4764917767) (lf 33538661834773) (lf 12986944728738600517664) (lf 3539301)) (node (lf 1677893637) (lf 140200551866527) (lf 140203907735727) (lf 131956831289446)) (node (lf 103914654638235) (lf 15906480269) (lf 1139548160517701820) (lf 103914654638235)) (node (lf 127005338427527) (lf 14899888326) (lf 3506473) (lf 127005338427527))) (node (node (lf 4899086345) (lf 11437512784544503578662) (lf 195720318304324) (lf 3457393)) (node (lf 30238247673875) (lf 1630279) (lf 974947) (lf 30238247673875)) (node (lf 122608365592731) (lf 1712209) (lf 1153061708313116862) (lf 122608365592731)) (node (lf 4094042157) (lf 1810525) (lf 3359031) (lf 4094042157))) (node (node (lf 95118293082253) (lf 4228358203) (lf 1071983720075411622) (lf 3473789)) (node (lf 12282159239) (lf 12101460473106039095304) (lf 8523800679) (lf 12282159239)) (node (lf 53328528777233) (lf 132506252353743) (lf 3252619) (lf 53328528777233)) (node (lf 11879702695) (lf 123709890863261) (lf 3457353) (lf 11879702695)))) (node (node (node (lf 10000343173) (lf 3557187603) (lf 17114587355) (lf 3375457)) (node (lf 10134659219) (lf 1135011022429847708) (lf 69826572574823) (lf 131951865233436)) (node (lf 828750302635262088) (lf 6241787981) (lf 1144052860663316666) (lf 828750302635262088)) (node (lf 99517413499013) (lf 1728659) (lf 3473689) (lf 99517413499013))) (node (node (lf 13355786375) (lf 11363464594523139899412) (lf 141302345490641) (lf 3457383)) (node (lf 86321931657363) (lf 140200551768223) (lf 1974385) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 6376005711) (lf 14093884496544902529118) (lf 6936696433977169445004)) (node (lf 3288653861) (lf 6510288969) (lf 3244331) (lf 3288653861))) (node (node (lf 110511187370119) (lf 105015777091735) (lf 1892455) (lf 3359091)) (node (lf 30238650327047) (lf 1468229558850871302) (lf 1007699) (lf 30238650327047)) (node (lf 8191210140627843104918) (lf 53331750395977) (lf 141304359002337) (lf 8191210140627843104918)) (node (lf 11879686309) (lf 6510321741) (lf 3522871) (lf 11879686309))) (node (node (lf 9961593105863934074886) (lf 12685107355) (lf 16175145161) (lf 3383707)) (node (lf 13745439023113) (lf 128106595147913) (lf 2097384) (lf 13745439023113)) (node (lf 123705863954589) (lf 132505178579145) (lf 3350935) (lf 123705863954589)) (node (lf 11745419407) (lf 1135028616763637916) (lf 3195211) (lf 11745419407))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 53332689936415) (lf 3293521)) (node (lf 927837191354310790) (lf 68723570745373) (lf 7584194605) (lf 3539327)) (node (lf 10330573011789929414664) (lf 1044949476249731208) (lf 8523849851) (lf 10330573011789929414664)) (node (lf 123705863938201) (lf 132506252353737) (lf 3547567) (lf 123705863938201))) (node (node (lf 13221666949) (lf 12550840499) (lf 9371954918371161129118) (lf 3514795)) (node (lf 7748434236364146507923) (lf 34638307647519) (lf 69826438291503) (lf 1638472)) (node (lf 120407194837147) (lf 15906513101) (lf 14020088513050138345532) (lf 120407194837147)) (node (lf 6912598055) (lf 1531274456747098132) (lf 3522845) (lf 6912598055))) (node (node (lf 13356032135) (lf 846777897163571348) (lf 1153045214564843680) (lf 3342701)) (node (lf 99516071190661) (lf 598085) (lf 1657386792662171696) (lf 99516071190661)) (node (lf 8117414157133615890572) (lf 16040730831) (lf 115457101795695841518534718) (lf 8117414157133615890572)) (node (lf 162730942431240) (lf 6376104027) (lf 3211569) (lf 162730942431240))) (node (node (lf 684626317392527492) (lf 855785096552431766) (lf 128108608413863) (lf 3449251)) (node (lf 10671562903) (lf 127007083520135) (lf 13651140118577370775602) (lf 10671562903)) (node (lf 18144022470681) (lf 62127843385361) (lf 141304224686305) (lf 18144022470681)) (node (lf 15906349229) (lf 6241755165) (lf 3547567) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 11216124826914795126800) (lf 15101321435) (lf 3424597)) (node (lf 82209907429036952849072136) (lf 139100906021021) (lf 8389500973) (lf 109960827043856)) (node (lf 101715094462613) (lf 181425459019852) (lf 8523833403) (lf 101715094462613)) (node (lf 1008894837821505680) (lf 8855446076609906966672) (lf 3244303) (lf 1008894837821505680))) (node (node (lf 4764803079) (lf 837769598330101906) (lf 53332689952801) (lf 3424613)) (node (lf 29139004497941) (lf 11732696719070832476190) (lf 140203907735783) (lf 2064508)) (node (lf 1286173) (lf 13758931085) (lf 1153060609606910172) (lf 1286173)) (node (lf 56628540203047) (lf 14967005383) (lf 3408169) (lf 56628540203047))) (node (node (lf 1677795333) (lf 1499191) (lf 1884387) (lf 3375473)) (node (lf 810733705035423876) (lf 112713432342661) (lf 9445818464107210014928) (lf 810733705035423876)) (node (lf 105014166282391) (lf 16040845519) (lf 1153061709118554334) (lf 105014166282391)) (node (lf 1532079) (lf 16846151899) (lf 3473717) (lf 1532079))) (node (node (lf 9887797121270329483268) (lf 12416639129) (lf 1071984270166999206) (lf 3391869)) (node (lf 12282159251) (lf 1646665) (lf 1859795) (lf 12282159251)) (node (lf 53328528793617) (lf 123709085573321) (lf 3187075) (lf 53328528793617)) (node (lf 4228259887) (lf 123709890977949) (lf 3375433) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 15101321375) (lf 3359067)) (node (lf 7674638256168252850316) (lf 139100905906333) (lf 139104127393965) (lf 86871887822876)) (node (lf 828750302635278484) (lf 14631420108) (lf 16980598971) (lf 828750302635278484)) (node (lf 434213) (lf 745555) (lf 3375385) (lf 434213))) (node (node (lf 4765048839) (lf 1387141674136125476) (lf 12986944728738600452128) (lf 3359079)) (node (lf 3556974613) (lf 105015642808479) (lf 140203773452495) (lf 138553901154406)) (node (lf 103914654638229) (lf 8707854109071898083468) (lf 1153060608667254972) (lf 103914654638229)) (node (lf 127005875298439) (lf 14899888278) (lf 3522857) (lf 127005875298439))) (node (node (lf 4899151881) (lf 11437512784544503578646) (lf 195720318304292) (lf 3482023)) (node (lf 17044108140551) (lf 56630151028807) (lf 974931) (lf 17044108140551)) (node (lf 122608365592719) (lf 53331750412361) (lf 1148555359906676926) (lf 122608365592719)) (node (lf 7315267629) (lf 6510321755) (lf 3408183) (lf 7315267629))) (node (node (lf 112710479126669) (lf 4094124083) (lf 16175145191) (lf 3506557)) (node (lf 6715326495144419672198) (lf 12101460473106039078920) (lf 8523800631) (lf 6715326495144419672198)) (node (lf 53328528744465) (lf 123709085573265) (lf 3260675) (lf 53328528744465)) (node (lf 11879702671) (lf 139103322218653) (lf 3490121) (lf 11879702671)))) (node (node (node (lf 11074084997) (lf 3959873587) (lf 14967070879) (lf 3408225)) (node (lf 12013707411) (lf 1564735) (lf 62129856897071) (lf 1294366)) (node (lf 50029725442067) (lf 7315529805) (lf 2072701) (lf 50029725442067)) (node (lf 12081004709) (lf 6241804309) (lf 3490073) (lf 12081004709))) (node (node (lf 11208351879) (lf 1387141674136010772) (lf 141302345490593) (lf 3506535)) (node (lf 99516071190675) (lf 860289795624386718) (lf 62129856946225) (lf 99516071190675)) (node (lf 8117288054694580748428) (lf 5436465167) (lf 14093884496544902529086) (lf 8117288054694580748428)) (node (lf 3288653833) (lf 6510288921) (lf 3260715) (lf 3288653833))) (node (node (lf 84122371432581) (lf 101717107859607) (lf 13208400242012121219142) (lf 3473779)) (node (lf 10256524826167014998022) (lf 13893181639) (lf 1007667) (lf 10256524826167014998022)) (node (lf 8191210140627843104910) (lf 62128917192781) (lf 17249067249) (lf 8191210140627843104910)) (node (lf 12684992677) (lf 8389402717) (lf 3178813) (lf 12684992677))) (node (node (lf 9961593105864873598982) (lf 1548349) (lf 131957033582792) (lf 3408255)) (node (lf 18143619768329) (lf 1044949476249747652) (lf 2097336) (lf 18143619768329)) (node (lf 88521357598865) (lf 114912724066449) (lf 3416479) (lf 88521357598865)) (node (lf 16040452263) (lf 1826911) (lf 3244363) (lf 16040452263))))) (node (node (node (node (lf 1204357) (lf 7583703087) (lf 69825498701855) (lf 3342673)) (node (lf 1187857) (lf 11658617006051033448476) (lf 68727060930637) (lf 85771570872336)) (node (lf 10330573015638421454856) (lf 647245) (lf 8389615707) (lf 10330573015638421454856)) (node (lf 123705863938193) (lf 123709085524113) (lf 3383707) (lf 123705863938193))) (node (node (lf 13221798021) (lf 12148170899) (lf 1843297) (lf 3539297)) (node (lf 1220629) (lf 69823216672815) (lf 69826438094895) (lf 1835104)) (node (lf 837756402579759250) (lf 14027432077) (lf 1711436585126035516) (lf 837756402579759250)) (node (lf 3691307015) (lf 1531272257321074708) (lf 3359007) (lf 3691307015))) (node (node (lf 1122313) (lf 828761849185206420) (lf 1153045214430625952) (lf 3285391)) (node (lf 99516339626117) (lf 4899512325) (lf 1657386792661942320) (lf 99516339626117)) (node (lf 1302559) (lf 14966972615) (lf 141304358985951) (lf 1302559)) (node (lf 163831125229612) (lf 6376087579) (lf 3375413) (lf 163831125229612))) (node (node (lf 900803497552822404) (lf 855784546461073558) (lf 127008828350631) (lf 3187075)) (node (lf 10268893319) (lf 15503843527) (lf 2056419) (lf 10268893319)) (node (lf 53328528793629) (lf 62128917192721) (lf 17248952545) (lf 53328528793629)) (node (lf 15906218125) (lf 8389369885) (lf 3211591) (lf 15906218125)))) (node (node (node (lf 1409359877) (lf 132503030849681) (lf 140202833862875) (lf 3473749)) (node (lf 82209907429036952849055752) (lf 103915996946589) (lf 13429788193594314162220) (lf 131951059927056)) (node (lf 101715631349911) (lf 1695949) (lf 8255135803) (lf 101715631349911)) (node (lf 1351717) (lf 8855446076609906933904) (lf 3293455) (lf 1351717))) (node (node (lf 2617368583) (lf 1482805) (lf 53332555735073) (lf 3457381)) (node (lf 1946361877) (lf 105015911309471) (lf 132507192058063) (lf 2080894)) (node (lf 85837127537679366701088780) (lf 15906611405) (lf 1153060609606910140) (lf 85837127537679366701088780)) (node (lf 100617059360903) (lf 14161600663) (lf 3424553) (lf 100617059360903))) (node (node (lf 1677860873) (lf 34638307581975) (lf 7315677221) (lf 3408241)) (node (lf 1237015) (lf 13691846853) (lf 8892402629997261095088) (lf 1237015)) (node (lf 122608365609119) (lf 16040714383) (lf 1153061709118554302) (lf 122608365609119)) (node (lf 12483674284) (lf 14967070875) (lf 3506485) (lf 12483674284))) (node (node (lf 9887797121271134789636) (lf 12416622745) (lf 1044962122311188646) (lf 3416479)) (node (lf 10671546503) (lf 12101460473106039095364) (lf 1728691) (lf 10671546503)) (node (lf 18143888220177) (lf 132505178595529) (lf 3195139) (lf 18143888220177)) (node (lf 7449485359) (lf 139103053766813) (lf 3408201) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 3691421747) (lf 140202833862863) (lf 3211615)) (node (lf 7674638256168252833928) (lf 851282596235411612) (lf 131957301805228) (lf 98966515908636)) (node (lf 828746454143238280) (lf 1679437) (lf 17114816731) (lf 828746454143238280)) (node (lf 303109) (lf 679955) (lf 3408153) (lf 303109))) (node (node (lf 10134560903) (lf 1387141674136125460) (lf 12986944728738332016672) (lf 3408231)) (node (lf 3557007381) (lf 140200551833775) (lf 1080995317645164718) (lf 138554572243056)) (node (lf 121506840682645) (lf 1695823) (lf 2089087) (lf 121506840682645)) (node (lf 100067236438150) (lf 14094483606) (lf 3162411) (lf 100067236438150))) (node (node (lf 84122371432583) (lf 11437512780695877238806) (lf 195719646969892) (lf 3506545)) (node (lf 30238650343447) (lf 56629748359175) (lf 974899) (lf 30238650343447)) (node (lf 7010483411371519295630) (lf 62127843434569) (lf 17249067261) (lf 7010483411371519295630)) (node (lf 7315234853) (lf 8389369947) (lf 3424567) (lf 7315234853))) (node (node (lf 112710479093893) (lf 8254890043) (lf 132506789404873) (lf 3539325)) (node (lf 1253401) (lf 128106595147973) (lf 7986798647) (lf 1253401)) (node (lf 88521357631641) (lf 132505178595473) (lf 3293443) (lf 88521357631641)) (node (lf 16040468655) (lf 139103053652125) (lf 3539273) (lf 16040468655)))) (node (node (node (lf 13221568645) (lf 3691405331) (lf 17114587343) (lf 3440993)) (node (lf 14161191059) (lf 34638576148511) (lf 69826572574799) (lf 1474612)) (node (lf 10404224882845128286226) (lf 7315497029) (lf 1711436586065690716) (lf 10404224882845128286226)) (node (lf 11544076420) (lf 6241853461) (lf 3522841) (lf 11544076420))) (node (node (lf 13355835527) (lf 103916265447603) (lf 1153045214564942032) (lf 3539303)) (node (lf 99516339626131) (lf 1144019321196232862) (lf 62129856716849) (lf 99516339626131)) (node (lf 8117414157133615939732) (lf 7449731143) (lf 14093884496544902398014) (lf 8117414157133615939732)) (node (lf 162730942447652) (lf 5973286937) (lf 3309867) (lf 162730942447652))) (node (node (lf 110510650499205) (lf 855785096552530086) (lf 13208400242012121219110) (lf 3506547)) (node (lf 87421443301523) (lf 127007486189767) (lf 811091) (lf 87421443301523)) (node (lf 8191210140627843072142) (lf 53331750395921) (lf 17249067233) (lf 8191210140627843072142)) (node (lf 11611185293) (lf 6510321693) (lf 3326269) (lf 11611185293))) (node (node (lf 87420906365063) (lf 68723570860085) (lf 1941613) (lf 3441023)) (node (lf 18143619751945) (lf 936859236700815496) (lf 1900728) (lf 18143619751945)) (node (lf 123705863954585) (lf 132506252353741) (lf 3449251) (lf 123705863954585)) (node (lf 12819226767) (lf 69825498701915) (lf 3293515) (lf 12819226767))))) (node (node (node (node (lf 1204359) (lf 7583703085) (lf 105785658228184424664121374) (lf 3375445)) (node (lf 26940249612297) (lf 103916399665309) (lf 68727060930605) (lf 86871082516496)) (node (lf 10330573015638421438472) (lf 745549) (lf 8389615675) (lf 10330573015638421438472)) (node (lf 123705863905425) (lf 132505178546321) (lf 3244301) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 12550856883) (lf 53332690051153) (lf 3375461)) (node (lf 1677893651) (lf 69823216672799) (lf 13503521126143398363182) (lf 1884262)) (node (lf 981886983818403986) (lf 14832738501) (lf 141304224768189) (lf 981886983818403986)) (node (lf 6912663591) (lf 1531274456344330260) (lf 3522847) (lf 6912663591))) (node (node (lf 1677795335) (lf 846776247694688404) (lf 1859683) (lf 3309935)) (node (lf 702645114753925252) (lf 630853) (lf 1657386792527724592) (lf 702645114753925252)) (node (lf 86441664369572614550765582) (lf 16040714439) (lf 141304358985919) (lf 86441664369572614550765582)) (node (lf 1433773) (lf 104576584825608357357961242) (lf 3391797) (lf 1433773))) (node (node (lf 900803498022609030) (lf 101717107974297) (lf 131407143297191) (lf 3219847)) (node (lf 12282175639) (lf 15503777927) (lf 2056403) (lf 12282175639)) (node (lf 18144022437905) (lf 101553901283135817486237712) (lf 1157564759124345056) (lf 18144022437905)) (node (lf 1433647) (lf 68725718491165) (lf 3227975) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 132503030833297) (lf 15101321423) (lf 3490133)) (node (lf 7674566190327676371080) (lf 139100905971885) (lf 139104396091597) (lf 1245208)) (node (lf 101715094462601) (lf 1794253) (lf 17114833147) (lf 101715094462601)) (node (lf 368677) (lf 8855446076609772716176) (lf 3522833) (lf 368677))) (node (node (lf 2617434119) (lf 33538661834789) (lf 12986944728738600517712) (lf 3506533)) (node (lf 29138736029701) (lf 140200551866551) (lf 140203907735759) (lf 139651399532616)) (node (lf 85837127663781805736280084) (lf 14832738445) (lf 1153060609606779068) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 14966907031) (lf 3457321) (lf 127005875364007))) (node (node (lf 40133852274697) (lf 11437260579116744491030) (lf 7315431461) (lf 3441009)) (node (lf 17044108140563) (lf 13691822212) (lf 1007735) (lf 17044108140563)) (node (lf 105014032031895) (lf 8781650092566125265038) (lf 1153061709118423230) (lf 105014032031895)) (node (lf 3288703013) (lf 9224371956933029675162) (lf 3522869) (lf 3288703013))) (node (node (lf 86321394720901) (lf 101717040857240) (lf 1071984270166769830) (lf 3441021)) (node (lf 12282224791) (lf 12101460469257547055112) (lf 137454121795762) (lf 12282224791)) (node (lf 53328528777241) (lf 114912858284177) (lf 3227907) (lf 53328528777241)) (node (lf 7449600047) (lf 139103322218701) (lf 3424585) (lf 7449600047)))) (node (node (node (lf 9463472261) (lf 3959857203) (lf 140202833862815) (lf 3318163)) (node (lf 1543675923) (lf 1135011022429913260) (lf 1957999) (lf 1277980)) (node (lf 828750302635278472) (lf 5436448837) (lf 17114816699) (lf 828750302635278472)) (node (lf 3557138469) (lf 1794259) (lf 3424537) (lf 3557138469))) (node (node (lf 11208302727) (lf 1387137825643986964) (lf 12986944727638820388896) (lf 3424615)) (node (lf 3556941829) (lf 140200551833759) (lf 1144046262788145326) (lf 139654083887216)) (node (lf 103914654638221) (lf 5436465223) (lf 69826438225983) (lf 103914654638221)) (node (lf 126455515504774) (lf 14899789974) (lf 3195179) (lf 126455515504774))) (node (node (lf 110510650499207) (lf 11437512784544503480342) (lf 195720318058532) (lf 3539313)) (node (lf 30238247673863) (lf 1468216364308684806) (lf 1007715) (lf 30238247673863)) (node (lf 8191075032088930599054) (lf 62128917192783) (lf 141304359002353) (lf 8191075032088930599054)) (node (lf 7315365933) (lf 6241869853) (lf 3473719) (lf 7315365933))) (node (node (lf 112711552966797) (lf 12819341499) (lf 15638257865) (lf 3359103)) (node (lf 18143619768341) (lf 128107132035271) (lf 17248886969) (lf 18143619768341)) (node (lf 88521357631633) (lf 123709085556937) (lf 3326211) (lf 88521357631633)) (node (lf 12819226791) (lf 1008927827197264028) (lf 3162443) (lf 12819226791)))) (node (node (node (lf 11074117765) (lf 3959840787) (lf 14966972575) (lf 3473761)) (node (lf 10403111059) (lf 69823216705591) (lf 69826572574767) (lf 1490998)) (node (lf 87421711769747) (lf 14027432133) (lf 1711436586065690684) (lf 87421711769747)) (node (lf 1368103) (lf 6241689621) (lf 3277083) (lf 1368103))) (node (node (lf 11208417415) (lf 103916265447589) (lf 1013431976714698912) (lf 3178861)) (node (lf 86321931657349) (lf 1613893) (lf 62129722499121) (lf 86321931657349)) (node (lf 8117414157133615939724) (lf 14027448519) (lf 14093884496544365527102) (lf 8117414157133615939724)) (node (lf 162730271342600) (lf 53332287234073) (lf 3326251) (lf 162730271342600))) (node (node (lf 110511187370117) (lf 855785096552530070) (lf 13208400238163494748198) (lf 3539315)) (node (lf 10268893331) (lf 15503794375) (lf 811059) (lf 10268893331)) (node (lf 8191210140077751713934) (lf 62128917192777) (lf 17249050865) (lf 8191210140077751713934)) (node (lf 15906218149) (lf 68725987057693) (lf 3277119) (lf 15906218149))) (node (node (lf 96217938927759) (lf 68723570810925) (lf 8389533805) (lf 3473791)) (node (lf 84628054144109948558278664) (lf 1044945627757707400) (lf 17181769912) (lf 84628054144109948558278664)) (node (lf 123705863954577) (lf 123709085556881) (lf 3482023) (lf 123705863954577)) (node (lf 16040583343) (lf 53332690034719) (lf 3342667) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae62cb86630c39 0x14f235dc22104bd 0x13cc15386bd8a06 0x147426c83a08d7f) (w 0x15f42bf866f0c1a 0xb0c22b862b0c5a 0x136429e46c188fe 0x19b431446c389a6)) (q (w 0x1b1e05982348d8b 0x1742364c41d0761 0x1b362c986cb8cf2 0x19aa367c4050d7d) (w 0x1b4e30d86d18cda 0x71415281a104a1 0x42b785710b72 0x139c2a546d589e6))) (q (q (w 0x50c13c81288daf 0x136c12946d98276 0x143c29546db8a7a 0x1b7e07183b28dbb) (w 0xeda370c6790ced 0x1b72371c40f05b6 0x158435246dd8aaa 0x1aaa373c6ab0dcb)) (q (w 0x1bae35686e98aaa 0x14ba376c6670bf1 0x19e430c46ef8a1e 0x196427146f18cee) (w 0x155427c46598b0a 0x1bd633185c88de7 0x115237bc6cb0b89 0xadc12f46f989ba)))) (q (q (q (w 0x1bf633686088df7 0x188c31046ff8c36 0xed2380c4330c43 0x198c305470385be) (w 0x1c1e20983b28e0b 0xeda384c50f0a59 0x1c36210870b85c2 0x1a6c08b81750d2d)) (q (w 0x1c4633c86688e1f 0x55a389c17502a9 0x1744128415782ea 0x1c5e33c864a8e2b) (w 0xc2c2de86170bf9 0xb840044719838a 0x15f430583a88e37 0x4b61ee812d0b42))) (q (q (w 0x16860e285790b7d 0x14ba2dfc4df08a9 0x108436f471d8522 0x10cc37886be8dbf) (w 0xbfc18f83008e3f 0x1c8e33685c68e43 0x1c961fa848f0a65 0x8dc30786230b99)) (q (w 0x1832394c3a50e4f 0xe94395c62d0ca6 0x1bfc21b472d88aa 0x1cc617083b48e5f) (w 0x90a399c50f0e39 0xabc0e647358522 0x8e427083a6855f 0x1cbe39783a88473))))) (q (q (q (q (w 0xed239bc6230c1d 0x60c352473989da 0x1cf623e85328e77 0x18ca39fc413076d) (w 0x1d0e31387418cf2 0x9823a2c5090a79 0x14441e7474789da 0x1d2e1f683128e93)) (q (w 0x19da2dec5bd0389 0x1d3629d87178e2e 0x1d3e07280df0011 0x19ba39ac2210e69) (w 0x198c33746f58dea 0x1d4e03081108ea3 0x72c1e585450a31 0x1b7c27385528797))) (q (q (w 0x64c0de45198842 0xb7c1dc86a28eab 0x1d6633685aa8eaf 0x198c2f7475b8b8e) (w 0xbc43afc61d0ebb 0x143c2a54761886a 0x19f433185d48ec7 0x1d9629e82510bab)) (q (w 0x16e43b3c6610add 0xa3c0e647698002 0x193c33185ac8ed7 0xa26144876a8b5b) (w 0xc2c00087670bf5 0x1dae36985208ecf 0x9123b6c2150465 0x19b42f6476f8442)))) (q (q (q (w 0xfb41e747718c12 0xb0c17643cf8246 0x18742be85ef0ee7 0x1dde10a82508eeb) (w 0xa2e14582930399 0x10da149c3f50e95 0x64c22a474b8eea 0x16142f587728ef3)) (q (w 0x15da3bdc2510ba2 0x137422845778af2 0x182431483a10af3 0x76c0e6477d8af6) (w 0x1aec1228243055a 0x10942b3477f8442 0x1e0e2f687728f03 0x50a39ac0c50e69))) (q (q (w 0x47c0398009018a 0x1e1620d81550626 0x9ba3c3c2c30741 0xa9c3b24789845a) (w 0x1e2e28184f3080a 0x13e2369c6d3086d 0xb0c351478d88c6 0x1e460fb81b48f1f)) (q (w 0x6d23b5c76b0861 0x145c0e6479383e2 0x1e5e31185f28f2b 0x160c2ce47998b62) (w 0x1e6e1b284348b3b 0x10da34ac0ad0d29 0x1c14337479d86a2 0x148426c83a28f3f)))))) (q (q (q (q (q (w 0x15f42c0866f0c1e 0x22e4c5c90b9a 0x1c522b7c5710ade 0x1d6430445718b0a) (w 0x1c5616183a9037e 0x5623acc4e10745 0xe441d941218242 0x10c41d080cd07f6)) (q (w 0x186c30587a1820a 0x19bc2bd857d0b2a 0x14c17747a38cd6 0x133430e879c8f4b) (w 0x14742f7847d0afa 0xb4402987a305de 0x168432444cd87b6 0x1e7623184fc8c93))) (q (q (w 0x16ca3d1c2210481 0x160c2ec45b38b06 0x15fc31687788bb3 0x1a7405983a90c1a) (w 0x8da3d4c4dd0f4f 0x1a7426f80b3089a 0x19bc2e6851d0f4e 0x182c307857d0b02)) (q (w 0x113628187a90742 0x1132178c35f05e1 0xf6c16f87570f1e 0x160e2c185ce889b) (w 0x1a3a305c7690389 0x9a43b7444d889a 0x1da63af84368c1f 0x1ab22e4c5c90469)))) (q (q (q (w 0xd7c176476f8ab6 0x18342bf85f10d46 0x1dbc3c786a90752 0xb4411680b3089a) (w 0xf6c16f868f0eae 0x16e40e247a78f1a 0x1ea626f82508b73 0x1eae128829b0aa5)) (q (w 0x1eb628e879f0745 0x14723d7c4cf09a6 0x181c33483a309b2 0x136c27087ac8f63) (w 0x1ed626b84508f67 0x18242bd85ed0f49 0x1e3c35183a90f6f 0xf6c16f875705a2))) (q (q (w 0x17ee2fd830a8f73 0x1e023dcc7b90d1d 0x13323c0c5350a36 0x6d412a81f101ee) (w 0x11540c6860f0d3e 0xe8426984dd09c2 0x15ec2e886090c52 0xbbc2f585ed0b0a)) (q (w 0x10c0cf82d100a6 0x1a8c3c780a507b6 0xa3414381cc899b 0x11342668780850f) (w 0x1d5c23384630a06 0x1a3c3dc878d05be 0x18a61438696889b 0x6d43c0c26909f9))))) (q (q (q (q (w 0x1e9435147bb8086 0x15ec2f682d10f1e 0x9ec1ed85210cd6 0xe8426c85208f7b) (w 0x1efe2bd86090cd6 0xb0c02982ef0bda 0x8f427747c18d5e 0x1f0e2a983ab09fa)) (q (w 0x1f043e185010f79 0xb4413d87bb03ee 0x194c32847bb87b6 0x131c3dec61f0ca3) (w 0x16643d047c1886e 0x15f42bf86090c3a 0x17b42f785f10af6 0x1e8602982c30f4a))) (q (q (w 0x6d427481f70aa5 0x10840c6860f048e 0x5a4354869b0d82 0xd7c3a547c387b6) (w 0x1a8c3e187a08e97 0x1ada3d0c3db0ab6 0x136428e847f099a 0x15ec304866b0742)) (q (w 0xb0c02982ef0bda 0xb443dd87a10d5e 0x119423384630086 0x2941ed82df0eae) (w 0x1e9c3dc844d0d3a 0x1ad2226c68f0f1a 0x91a266c5550ab6 0xd7c3b946af89d2)))) (q (q (q (w 0x1ade375878c8d6b 0x66a3d0c6c50bd9 0x6fa3d3c23f03b6 0x14c17885f50b66) (w 0x16aa3dcc6a30d52 0xb443dc47bb8d8a 0x1a3c16f8757033e 0x1e363c6855f031a)) (q (w 0x90a3e1c0210485 0x2cc11b47c583b6 0x10d41fd83b28f8f 0x1ad435147c989da) (w 0x1f2e32985f08d6b 0x1ad608386b50b32 0x8aa34ac0b30d29 0xd9434540a18142))) (q (q (w 0x1bc0a147cd86be 0x3343e482468f9f 0x1f2635a8105014a 0x9540628213048d) (w 0x57404f80cd0012 0x5840b4869b02b6 0x56e16882910f92 0x34406b829f0da9)) (q (w 0x8540c8810304a2 0x81c0ad869d0166 0x18742cc85b10382 0x15f42bf85810ba2) (w 0x17bc2f885f30b0a 0x1ee402982f10bd6 0xd7c25c82d109e6 0x5bc05686b482b7))))))) (q (q (q (q (q (q (w 0x56a0c8c69700a6 0x92c0da81f903ee 0xb440cf81910086 0x15fe13487a282b7) (w 0x9bc34d82910f09 0x13f4344816102d2 0xfec1d78209086a 0x6440ad81c10526)) (q (w 0x6d434f81f903ee 0x18741af8043033e 0x16042d885ef0afa 0xb4402982f10be6) (w 0x12e40c987b882b7 0x1e0434e419185a2 0x118c0cf815b0322 0x1adc17282df0eae))) (q (q (w 0x56e3c6868f089a 0x95a0c8c2690d75 0x1a8a2bec4f301aa 0x13e20adc2df02b6) (w 0x5bc34b45818abe 0x13e42af86a88be3 0x16520adc15b08c6 0xf641d046b58dfa)) (q (w 0x15ac2b480008d6f 0x15ae153857c8ad3 0x56e226815b0d55 0x1664226c6530b5d) (w 0x16be2c187c68afb 0x165a36ac0d70209 0x143c2a645978cc6 0x95c26a824e8a9b)))) (q (q (q (w 0x95e10a8254849f 0x147226ac4bd0869 0x6fa335c57b0cd6 0x15ec2d587818326) (w 0x16142e882548af7 0x24a3c2c0d50b0b 0x9b434e478d841e 0x118c27e815b0f73)) (q (w 0x1f2613584fc8f8f 0x1e760ad826b0f39 0x9ec119857b0b8d 0xc3c1e484950a62) (w 0x5540888423008a 0x84c11580a10136 0x64c116819f09de 0x1d5425d84568137))) (q (q (w 0x19f42d8862f0a72 0x17bc2f986630c46 0x1aa4279835f0ee6 0x64c351869f0f1e) (w 0x67c04d850102ab 0xeac1d783fb084a 0x7e40e581c705a2 0x26e02181b503ee)) (q (w 0x5542bdc4050d35 0x37c11584ef0a02 0x8b40cf83b301c6 0x13cc153877a82ab) (w 0x1aa434d835f042a 0xeb40ae86a30d3e 0x72c0fb809b02aa 0xb4402181b503f2))))) (q (q (q (q (w 0x15542af86eb033e 0x15ec21a409b89f2 0x198c34b861d02ea 0xbb43a585ef07ba) (w 0x1a8c3c786a906be 0xb4404d81610dd6 0x16a204dc4f90abe 0x8ae2e881558cf2)) (q (w 0x119423182e50135 0x1e743e3815b0eae 0x45a04dc6ab05be 0x2d42e4457b82f6) (w 0x5943b545b18502 0x11fc28e45c78502 0xe5c1cc81268b93 0x5740af81750766))) (q (q (w 0x6d40e581f903ee 0x1c4c34b41278086 0x13bc10980a10b62 0x1a6c09383ab0796) (w 0x6d40e581f903ee 0xf6c116851b0086 0x56c3ab84650f3a 0x38c34d40a18136)) (q (w 0x1e2a050c0a102b6 0x13f4135869f042a 0x56c231819f0142 0x1852050c6ad0136) (w 0x49e204830b0dda 0x4e20afc2810d2d 0x1a5c0e38075052e 0x1d3c2d881b50252)))) (q (q (q (w 0xc4c085810d01be 0x145428b84fd0766 0x146c28c855309ce 0x1e4434f8215045a) (w 0x10ba14bc3db0f92 0x1aa4351835f0eea 0xb941ed829707f6 0xb44050855b05be)) (q (w 0x1d5c23384630086 0x13f204dc09b02b6 0x56e34e80a184da 0x130a04dc09b0f8d) (w 0x13e214bc5390e2e 0xbba04dc4630136 0xb0c1de81c10f32 0xcfc21f43cb80a6))) (q (q (w 0x118e2d681c08813 0x189a232c3e50b61 0x38412f44678cf2 0x137c229451984d6) (w 0x18ac2e8c2370b63 0x19bc2f186630b9e 0xe7c11b45cf8cea 0x1474229845709be)) (q (w 0x64c33485c50c4e 0x7e404145f388fe 0x1bb602981c08107 0x14e2389c74d0985) (w 0xf941d147178932 0x119e23386768e9b 0x19f233bc6b501fd 0x72415e474f8cc6)))))) (q (q (q (q (q (w 0x1dc41794757838e 0x2b433b83a48eeb 0x1d44315467782c6 0x1dee22b851f0ea3) (w 0x15fa3c8c40f0761 0xec22bfc2210f86 0xed23ccc3970816 0x1a2a3cec0eb0732)) (q (w 0xe92345c053009a 0x1c4431947c38f1e 0x11fc22e851f0e23 0x19b431a47c78892) (w 0x10402182608cdb 0x1f4e0c682488fa3 0xbba3eac3f90879 0x128c38c47a18f42))) (q (q (w 0x11dc27e47d78942 0x1f6e331864e8fb3 0x6da3eec6370986 0x1f8612f87df83ee) (w 0x11723f1c4ed0e8e 0xdc08b47dd8fba 0x97c3e887de8fcb 0x1f7e07383b504c2)) (q (w 0x112424c847f0fb9 0xa041f282388fcf 0x198c3154239816a 0x1fa63a884528c57) (w 0x1142311c6230c5d 0x11f4296472b8e56 0x1d3e3a786368fd7 0x182231cc6530c71)))) (q (q (q (w 0x104c22146098cda 0xdc420784428cdb 0x102c1f584408fdb 0x5560aa86328fdf) (w 0x11c2319c47f0a3d 0x1dea3f8c49705a2 0x148a3bdc2c308fe 0x8e23f9c4570ea2)) (q (w 0x18b211cc60d0b96 0x64089462d8ca6 0x11cc27f4019822e 0x1f6c2f744ff8aca) (w 0x1441b182f3098e 0x194e0d7825c8bdf 0xbca3edc2bf08a9 0xc8c22247f586c6))) (q (q (w 0x15de2bb80008fef 0xbca3fcc411076d 0x6cc13047fb80a2 0x1ffe03f815c8ffb) (w 0xaba400c2770579 0x7dc13042af856a 0x11720fbc2210d76 0x7dc40048038892)) (q (w 0x1f1412248018d76 0x201620883b28f8b 0x201e0cf829b04c5 0x14c23e9c27b0fa5) (w 0x842404c47d0a02 0x1dfc40041d983b2 0x202e110824303ee 0x1152406c55d09f5))))) (q (q (q (q (w 0x3fc26e859b0c46 0x18da07fc1630cee 0x824354459b8cc6 0x1dea31bc6890c47) (w 0x178c2d346638a06 0x19de07081128b4f 0x15442a784b10f29 0x734158854e8963)) (q (w 0x7740ce42b18f2a 0xec041401f803e 0x20e076870c8077 0x1d2a0eec2690afd) (w 0x13cc3b2457f8772 0x171e1ef85c68e1b 0x1dfa2f7c2090bdd 0x2b407f474b83ee))) (q (q (w 0x15d62ba800081ff 0x22b6c56d0001 0x16d40e240018ae6 0x16d62db81c48ae7) (w 0xc2a0e2c5bb0389 0x17e418545b78bee 0x17de2fe830a8b77 0xf1a185c5ff0615)) (q (w 0x197c27143c78c26 0x17f632e84e28bf3 0x1692271c65b09c5 0x19e41e345a58cf2) (w 0x168e2f185a2878f 0x15ca2c7c5e30b1d 0x19942db45738cca 0x15b6333856c8b6f)))) (q (q (q (w 0x16ea2dac6670b69 0x19842f345bb8cce 0x632280008bc7 0x16320e2c6450389) (w 0x185c301458d8c2e 0x15d630b85748bcf 0x17722fbc6170bed 0x17842c445dd8bc2)) (q (w 0x178627887e68b13 0x115a2e8c1930ba1 0x16fc11945ff8326 0x6c0ce45bf8326) (w 0x16fa00dc2450f8a 0x8ca2dfc7230d8a 0x19bc2c1862b0b62 0x64c23f851f0cea))) (q (q (w 0x12540f1852e8b63 0x184e157825e8c07 0x11540e9831d0e31 0x180c295461788a6) (w 0x70c2d684c68c07 0x16b6104804d06ca 0x172c322c62d08a5 0x8cc32ec4d70cb7)) (q (w 0x136c23f81930b62 0x8412045b18b62 0x92400f81428cbf 0x114c26b851c8cc3) (w 0x1d9a332c6c50da2 0xea2333c3950726 0xd7c1794679815a 0x41c35a83a88ecb)))))))) (q (q (q (q (q (q (q (w 0x1dee1ee80ad0d6b 0x1f023b4c76905e5 0x11523bfc48106b6 0x29426e8249031a) (w 0x1bf436283a90742 0x68c0d4860a8493 0x6a6287854e8347 0x90c01081df0339)) (q (w 0x14cc29784e90482 0x1e56068856e8043 0x112424c81a708b9 0x203e1fe87448fcf) (w 0x20461ab835b0615 0x204e0e0824d0205 0x12f440885090a71 0x13a429848158856))) (q (q (w 0x1c40398247092a 0x130240bc143003e 0x14dc2fb88198902 0x2054217840107fa) (w 0x205614f85a10b7a 0x6e429e84010c2d 0x93c26d84df0436 0xf4440a880f04a6)) (q (w 0x12e405280f7102e 0xed240dc207040a 0x12f42a0481d89ce 0x6ec127481f8856) (w 0x69c40141bb8206 0x208e1ff84309043 0x2096082824d0381 0x654413c21b0c15)))) (q (q (q (w 0x10d2414c1bf04a2 0xe8a415c4c50a6e 0x10b41ab835b0cce 0xeec025804701fa) (w 0x694053860a905b 0x704409818f032a 0xe5c1e748138386 0x195a1e7c5110836)) (q (w 0x3a4051482f8b3a 0x2f408f82250732 0x16cc2ce88248147 0x189432b882a904b) (w 0x12043b34657904a 0xe82412c49d032a 0x113c0d2882b8cce 0x20c60e181c1032a))) (q (q (w 0x2c405380d70aed 0x402419c107020a 0x15da41ac0d1014e 0x20cc41bc04b008e) (w 0x10041854835906a 0x204421b843507b2 0x20ee1dd88351073 0xff440786f10861)) (q (w 0x127418546f187a6 0x194426384c50902 0x20d441d88110c3e 0x344129483d8776) (w 0x6842d085770436 0x7040ca818f034a 0x874129483f8386 0x20dc41f484181a2))))) (q (q (q (q (w 0x20e422688379082 0x16642cb86cb0c3a 0xe822cbc83d0b26 0xff4218461d87a6) (w 0xf4439e483d87a6 0xf4c411483f898e 0x29c06781009047 0x1252421c577019f)) (q (w 0x1b0c1d14845865a 0x186c30c86fd0dc2 0x134c12948478862 0x1bf436583a309c2) (w 0x35408085950b26 0x3140cc82469093 0x2940c682468333 0x127433383a49097))) (q (q (w 0x131c2628481089e 0x3c02380fd105a 0x3e1dd81bd0382 0x204207ec83d1071) (w 0x20b61dd88231086 0x20e634481770d2d 0x1124421c1a708bd 0xa9c2028540909b)) (q (w 0x17642d98836909f 0x1f9e27987e6906f 0x14ba41bc8370615 0xb6c364432d865a) (w 0x1264278845a90a3 0x205440f48538892 0x202429c4855885a 0x10a4185849d0982)))) (q (q (q (w 0x16841e883d907a6 0x202642a829f102a 0x1c6240ac4db04a1 0x10bc24e850b07b2) (w 0x203e40785410a7a 0x215602982c305e5 0x94c05881a5104d 0x6ee42081bb049e)) (q (w 0x209e037805d0129 0xea416382c90ccd 0x10da42bc0d70746 0xa8429e485986b6) (w 0x11c06981048543 0x1e5606b879481a7 0x213a42dc0ef0d35 0x1a9a26ac40509aa))) (q (q (w 0x354129485d85be 0x203c21483a890bf 0x81427988091036 0x206e0b083bb040e) (w 0x13cc06a82a70375 0x1c2e076870a90c3 0x1b6a431c6e10b25 0x189430c85d90dc2)) (q (w 0x100407b88568db7 0x81440781bb0852 0x1142407c81f040e 0x140c319481f88fe) (w 0x15cc2ed82848c67 0x204242bc2750bb7 0x10dc28282750b42 0x19922d0c5250a3a)))))) (q (q (q (q (q (w 0x15ba432c47f07b6 0x6940588867814e 0x141c12a83a30b72 0x176a434c4db09b2) (w 0x6ec434852104e2 0x10dc1e288108377 0xf74056812f0862 0x14dc1fe8836825f)) (q (w 0xf16262842f093a 0x9c415581c50bbd 0x149442b851c838b 0x168425f84368557) (w 0x16860768730897f 0x14822efc41f076d 0x5bc15547318a0e 0x7b429d44bf897e))) (q (q (w 0xbc0df483783d6 0x16cc2ce8047020a 0x16dc31f848c90af 0x21b60c681be90d7) (w 0x7ac0f48815106d 0x82c2b985c0902b 0xd9c2db86008b83 0x18060e9848c8b6f)) (q (w 0x93a41bc5570ec5 0x6ee0dd81eb03d2 0x6fc2e181e90415 0xea4164844f0ada) (w 0x3ec07b80d101ae 0x1df207bc1d30376 0x1ab207dc489058e 0x117a0ddc69b0842)))) (q (q (q (w 0x7a440140318062 0x2c408341e983da 0xb1c333444f8096 0xc2163c3a30752) (w 0x10842a74031805e 0x1ab434f850f056e 0xd9a437c6ab0d36 0x17ea183c309060e)) (q (w 0x3442b6430990ce 0x13a4297486781ae 0x219c12a4871848e 0x1704105821b0b86) (w 0x21ce16f846890cf 0x21d624581d10a3d 0xbca28fc7b50a3d 0x212c083487786c2))) (q (q (w 0x212e2ce804710ae 0x6fa36ac0470da9 0x12c0e140138026 0x3bc1324857832a) (w 0x21ee1fd83b690f3 0xc5e18b831b0ef9 0x95243dc2d110f5 0x1244384487d81aa)) (q (w 0xb941a7487f851e 0x107c0408375095a 0x220e2ab86ee9103 0x208c06980cf0ecd) (w 0xa7c1424823889e 0x1d7e3af82f2910b 0x3c41da4887886a 0xabc2a7488985c2))))) (q (q (q (q (w 0x155e287855710fe 0x212c083844f0611 0xe4c1d043098b3a 0x1504267853e9097) (w 0x20822a0c74f0a7f 0x5540e0488b89ea 0x16643e582f2911b 0x114c26b8522911f)) (q (w 0x1b140e981cf03a2 0x205410548918da2 0x17ac2ec88910dc2 0x82e27985f50bda) (w 0x69c22a87bb037d 0x5540df47bb8892 0x163432384a6902b 0x68426d80790a86))) (q (q (w 0x15ac129802d034e 0x169436586e1028e 0xa9c06a81050b26 0x1d44228402d89e6) (w 0x65440a845e80f3 0x34406b857705ae 0x2082253c1a70892 0x1b2c3a0824f0a6e)) (q (w 0x69c27981050b26 0xc2c2f184a68a6f 0xcf422f44a78bf6 0x69c27a84491042) (w 0x874151860a8a87 0x35443e824f0436 0x6f40e984528b1b 0x16cc362858d031e)))) (q (q (q (w 0x163631e86350bb2 0xa8c254818f0c91 0x93c41081bf0436 0x1b2c3a0844d10fa) (w 0x13d406a85930b32 0x17a416b44a9834e 0x20d42a185a588be 0x189430c859d0e82)) (q (w 0x117a323c1a70892 0x16dc16b83170c6a 0x181418385e90892 0x165437e82c6860f) (w 0xc1c2bb8835014e 0xc1e16883b6858f 0x1b342b54317819a 0x7ec0e645b7820a))) (q (q (w 0x1394289846d08d2 0x1816299852f0922 0x1b522dbc0d50b6d 0x192631286470b3a) (w 0x205623a82df0601 0x21f62b585d50d9d 0x3ec3be80f71061 0x13ea418c6d10dfa)) (q (w 0x13d416348918abe 0x7fc15842c7834e 0x21fe43f81a90ec6 0x15bc41a86cd1081) (w 0x1a8a420c5fb0616 0x29435a489380a6 0xa440ce87a2912b 0x7740ce48978e6a))))))) (q (q (q (q (q (q (w 0x13ea44cc2690f46 0x11f43be489b84d2 0x41c2be81be913b 0x3ca44fc0a5031a) (w 0x22861d983b10082 0x34c067844f0add 0x17d41ec8308819f 0x221c20088550ed2)) (q (w 0x1134436860e8613 0x4140048599018a 0x33407880eb033e 0x9a411086bb04ba) (w 0x1014281876a889f 0x1f1413d82af0d5a 0xf6c35a80a50486 0x1d5c44b42af8442))) (q (q (w 0x1a6c15786ab0aae 0x227a2abc77b0d2e 0x9843a587a3033e 0x155c15980ef0c52) (w 0x1e3c3bd8697089e 0x224c34f822104d2 0x9a42ad84fa8aaf 0x20043ab88988ed7)) (q (w 0x225c35548018322 0x1a5c34d8757055e 0xf4409f42af8ef6 0x73405280770d6a) (w 0x5443a583130c52 0x107c15982ad029a 0x113c15780ef0836 0x1dac3c7877b0d2e)))) (q (q (q (w 0x224c2ab869f04d2 0x152c272846a80ef 0x4fe239855b0956 0x26c2a584e508d1) (w 0x156c239813f0956 0x5462ec863c827f 0xa3414382b90961 0x10041fe85f6855f)) (q (w 0x414366824e889f 0x10041fe85fa8aaf 0x11540c788288bef 0x137c2ec85b30d8a) (w 0x14f438686830cf6 0x2b442346cd89e6 0xe4c30e476b87ba 0x15c62b885a88c3b))) (q (q (w 0xd4c1ac80b11081 0x13cc37887690d6a 0xf6c44a82469053 0x12c435584e9051a) (w 0x1dec34b81a90a9e 0x84c32c86068963 0x210412383a10a0a 0xd4c1ac80a50cce)) (q (w 0x1aac1ed87690d6a 0x35c34d887f055e 0x12c414d855701aa 0x13d43dd818d032a) (w 0x156c09f86a70892 0xf1a157c77b0d2e 0xc2c2fb8607023a 0x15dc2b783a10b3e))))) (q (q (q (q (w 0x70208ec6670002 0x113424583c790ce 0x164c2cc877d0d96 0x2c408e86d50b2a) (w 0xd841a98359014e 0xf6c28187690d6a 0xa7c2db84f30ef6 0xf443b4411d854a)) (q (w 0xb94344860506c2 0x12c62af84731102 0x1b2c2268361078d 0x14dc2c98599110e) (w 0x63c2dc8795020a 0x12c435387bb032a 0xa441e787250626 0xa9408e86ab0abe))) (q (q (w 0x1dec34b84b9053e 0x4762db869b09e6 0x73421381e70d99 0x13a428085130612) (w 0xa44299871d0922 0xf441ed86ab0abe 0x1bc406880d71052 0x1ab4279811d0aae)) (q (w 0x3463bd8697055e 0x111c2da818f08a9 0xb4416c846d0bca 0x1f2c42a82ef06a6) (w 0x4142ca85990d8a 0x69c0cf829f049a 0xc4a08ec1a50342 0x1c94302851105ca)))) (q (q (q (w 0x1aac2af82910e3a 0x93623983d107b6 0x4fc356811d1052 0x69c0d286a708e6) (w 0x1e3c3bd869701a2 0x34603b88930d46 0x156c08ec47309f1 0x93444e84ca855f)) (q (w 0x12a435384730956 0xbbc179833706a2 0x4142ca85990f96 0x1ab40dd855b01aa) (w 0x9363bd86970972 0xc262af82910e49 0x167437e86d51055 0x1ad4312861b0162))) (q (q (w 0xc2435583db0862 0x1a6c20d841f0626 0xd841a98359005a 0x1a5c1fd84b9110e) (w 0x107c189402d8ef6 0xb412643c78836 0x1dc06886a30f1e 0x223422f402d9126)) (q (w 0x1de22484f5034e 0x1bea016c3bb0059 0x155438440d181de 0x88413480d0849b) (w 0x7dc3148242884f 0x41408380cd014a 0x21543bd85f50b3a 0xd7c11082690f1e)))))) (q (q (q (q (q (w 0x224c35486a30d3e 0x15540d444a9805a 0x11f41e8877c8957 0x12c6287824d0a5e) (w 0x1ab435586eb0e65 0x1da407e83d107b6 0xd7c17987cb0c3e 0x1a5c2fa859d1066)) (q (w 0x1e3c1af877b05e6 0x12a435188930d52 0x10da016c3bb005a 0x129c32383d906ba) (w 0x10041fe853701ae 0x13d432440fd89ea 0xd7407e843086bb 0x8743c2859281fb))) (q (q (w 0x17942f4856d106a 0x16342a1845f05ae 0x13d4224804b008e 0x31c1224047834e) (w 0x129e35c843487fb 0x20c2254c2e70769 0x17b42ec859d0b66 0x10ac20082f30bea)) (q (w 0x14c1df817302de 0x10ba265c4f307b6 0x82c3d245378ebe 0x69416885c30796) (w 0xe4c33383b10b76 0xea41d080b10722 0x122c2e088128417 0x14f428e829f054a)))) (q (q (q (w 0x16742d986e10cde 0x82c30886070e0a 0x132c29b835306b2 0x8b4134869f09e6) (w 0x12e402983bf02e6 0x156c356850307b6 0x922105c55f0d56 0x17b407781f70c52)) (q (w 0x10ac26582f30d3e 0x5a434d816f045a 0xf2e1ed8053077e 0x2943d1818d0e29) (w 0x9843a58629033e 0x10ae11080ef03ee 0x63c24581d10fe5 0xa7c15288130b82))) (q (q (w 0x16542d5867b0a7a 0x1efa2b6c4f30a06 0x1a7c2b6824904f6 0x5cc0b783cb0856) (w 0x14c1df81690d36 0x221438643cb87b6 0x199c18581a50bba 0x122c05884e10726)) (q (w 0x1df41a983a90742 0xc5437e830b8f7e 0xfec1e3856d0a6e 0xf2c134820b0d3e) (w 0x1aac35683db0a06 0x8b425c855f0ab6 0x5a434d817302de 0x1df2105c053077e))))) (q (q (q (q (w 0xf121e5c3db08fe 0x134c134869f1036 0x1df41d082490902 0x1bf42ec81730d12) (w 0xf2c35582910d8a 0x209422a43c58be2 0xe54014853908a2 0x2426984d909ba)) (q (w 0x205c05280c5074a 0xf141e8842907a6 0xf2c35586eb0522 0x1b14370861f0c9e) (w 0x17ac3e5875d0dfa 0xd7c17985f50bda 0x28c3c7820b0d52 0x1a6c34483bf00a6))) (q (q (w 0x5a40b085f10d46 0x702014c02d02e6 0x1bf4368877d01ee 0x17b42ec859d0b66) (w 0x7b443340f78bea 0x16cc3a081c11042 0x184430381ed8bb2 0xd6416a86670742)) (q (w 0x3dc42a87a506a6 0xf6c1df817302de 0x63c0ca81a709ea 0x3de16180530f76) (w 0x7b62fa81ed0bd5 0x1aac07b84270d3d 0x6ec09f887f0d4e 0x5a434d822d0d5a)))) (q (q (q (w 0x3ec18540f78972 0x132c2b685370dfa 0x5cc0b783db0a06 0x4fe02983bf0586) (w 0x21ac2f686c508a1 0x10b41e983d910aa 0x7b2105c3bf0586 0x182441041ed834e)) (q (w 0xd3c33384970742 0x1e941ac82d105aa 0x63c10581ed10aa 0x1a9c22487bb032a) (w 0xcd404083751102 0xf3c18483c70626 0x8b4279813f0d56 0x1a240b4869b0be2))) (q (q (w 0x14c1df82c302e6 0x84355413f8972 0x10ac31483d107b6 0x7b613480ef03ee) (w 0xf1207bc13f01ed 0x12c4356881b107e 0x187c32786ab0522 0x1bf436283cb0dc2)) (q (w 0x17ac3e5875d0bb2 0xd7c42a85f50bda 0x7b434f80f70d52 0x1a2416183bf00a6) (w 0x5bc2f886a30d36 0xb4014817302d2 0xb616d83128053 0x4e207bc4f51085))))))))) (q (q (q (q (q (q (q (q (w 0x16f209fc247003e 0x122c19d83670bce 0x1474219821b0912 0x1b443108253028e) (w 0x19ec34085d90b4e 0x21f435f81a10d06 0xa9c06a84050a06 0x51e17583db09e6)) (q (w 0x1aaa0f6c2d11099 0x1dbc34f84b9028e 0xa434d82690abe 0x19d42ce80ce828f) (w 0x208a105c2ab0b72 0x21941ab85950c36 0x81c0c7877f0f82 0xc2e23f83db0776))) (q (q (w 0x82e14e82a30415 0x1884069882d086d 0xeec33a86730b3a 0x1f042ee881081a7) (w 0x141413a8205050a 0x34c292851d0556 0xc2c10588490162 0x1aa41dd83db08fe)) (q (w 0x82e2aa869f0d56 0x1bc426a88631075 0x9d615383bb09e6 0x18942ec859d10c1) (w 0xeec102820704ea 0x13cc378859684eb 0x1aa413a82858776 0x9d6356869f054e)))) (q (q (q (w 0x9a411681470416 0x13cc36d41478d36 0x1b44434851c8677 0xa8c36585950dfa) (w 0x21243d787b10202 0x11fc18583bb015a 0x35435586a907be 0xa8e2ad85550d3e)) (q (w 0x1a7c15383bb0ed5 0xa8c13a876f080a 0x51e134869b028e 0xc2e1bd82cb0605) (w 0xce42ce86d5058d 0x117c21884370c7a 0x11241ae84f5034e 0xbac16882df0d62))) (q (q (w 0xdbc18942c78776 0x1c841acc397069f 0x17416383b10602 0xf6c05180090016) (w 0x156c34c868d099a 0xb1e01480830842 0x209c15583510da5 0x80e1018205040e)) (q (w 0xc4c31481230271 0x23c16d82cb00fe 0x1f041a883010606 0x174062806f0406) (w 0x11fc1dd83db0012 0x1a5c35588390146 0x1a7c11682c70d12 0x20c2aa826909ee))))) (q (q (q (q (w 0x1aa2101c029028e 0x20d409742ab8ab6 0x19cc2ce85a30c42 0xeec1ef85250cea) (w 0xb1e16f83b6825f 0x200c12a86a7019a 0x7160e281a103de 0x3340d3885d076d)) (q (w 0xa0c0e2825304a2 0x1ecc3658741025e 0xeec05687af0f62 0xaac355847f07be) (w 0x10842aa869f0406 0x51413480290a6a 0x88c123412f828e 0x80e02b8300838b))) (q (q (w 0xc4c16d836f0601 0x174062881707ea 0xb3c17f42238522 0xaae02b82838e42) (w 0x221b3c2690d3d 0x109e1da83c581d2 0x10ae1c3805d0601 0x11b423481fb0369)) (q (w 0x242158688885b 0x18a40e281cc8913 0xc0c03f820f004a 0x314037808f012a) (w 0x1a5c41c838700ba 0x71600480258d12 0x714107c0a30d2d 0x88a0e2c4250ace)))) (q (q (q (w 0x1a2434b8839079e 0xc2e02e830a8447 0x157c10782230011 0xc020e2c4f7038a) (w 0x1a22107c057070e 0xc170828300ae 0x109e1cc84268917 0x12262458489000a)) (q (w 0xafc18183790625 0x1bf408383a9008a 0x10c4312861b0b3a 0x3a41d983fb0836) (w 0xc4a258c3bb0732 0xfec1d984cb872e 0x186c0808431019a 0xea430886fd0b3a))) (q (q (w 0x1741858303057e 0x2434483bb070e 0xb6c1ee80ad0962 0x22244c48b0912) (w 0x2b43974427884e 0xd4415f83bb07ba 0x109c02e830105fe 0xc0c1bd83c6884f)) (q (w 0x41c1d48045057e 0x189430d859d0dfa 0xeec1ee80ad0862 0xe6407483b307f6) (w 0x167441d43038012 0x1f9c1ae863d0963 0x1aa418986a70782 0xc0c18583bb0d5a)))))) (q (q (q (q (q (w 0x1a2421382df05b6 0xd9c24581c50912 0xa41758147025e 0x1c841c5412f89ee) (w 0xd0418041478602 0x18c1414147828e 0xc0400e82fa838b 0xe5c211836d0607)) (q (w 0x1407983b5076e 0x69c43e438b838a 0x1a6c35586ad0d4e 0xb3c17d442785be) (w 0x108c186836d0913 0xd41da83b7072e 0x109c1c580030506 0x109407a855f0ab6))) (q (q (w 0xa8c34d438b810a 0xeec1ed87c08547 0x1a6a213c36508fe 0x1a6a105c2a30416) (w 0xd9c1c5820b04ea 0x13dc1348029045a 0xe5c1d84275825e 0xdb41bc83c70626)) (q (w 0x21407a81c50606 0xf6c1dd80fc8547 0x3f635586ad0d4e 0xa0c275803708da) (w 0xbac15180030b42 0xb7c07e4283809a 0xbac2af855b0506 0x8243e040fd809a)))) (q (q (q (w 0x1aa423f83db0776 0x71418183510d56 0x7162aa808501ea 0x1dc35884270d65) (w 0x71416882df009a 0x71631180830aaa 0xeec1b286570509 0x188c02686ad0d52)) (q (w 0x9d41b380fd038a 0x3f601484f7025e 0x4be1db85490321 0x774069827b0a49) (w 0x241ed847f0016 0x3c434d86ab0d52 0x13f423c879d025e 0x88406885550052))) (q (q (w 0xeb43f1400b81fa 0x1aa423f85ac81a7 0x183c0c686890d56 0xa6403a80c50122) (w 0x71c0f881dd0626 0x3ac0db803b0012 0x151c28a83b304ba 0x34c27785450a2e)) (q (w 0xb6c17082f905ee 0x11e42aa80d10016 0x3f427e84770896 0x22005c2210052) (w 0xee277852703ba 0x1d63ce82211112 0x2b421886ff0745 0x1a5c20283bb07ba))))) (q (q (q (q (w 0x2439a869b0d5a 0x112c3ce80750722 0x11e4212856708ee 0x1d640080f109fa) (w 0x1d407583ad0075 0x11dc225880101e2 0x11e421285670442 0xa44063403b89fa)) (q (w 0x14c203ac60f0f46 0x77c18980c707ea 0x1d40ce81db0f8a 0xedc2738397083e) (w 0x10c00380031112 0x3bc0fb8261036e 0x88400585670076 0x11dc23c842501ea))) (q (q (w 0x2e01480fd09fa 0x13f423c822d0415 0xee005802901fa 0x169203ac65f0485) (w 0x16743a086d5106a 0x141428e86750cd2 0x10c41ab835b024e 0x69c224835d086e)) (q (w 0xf6c23f83bb09ea 0x1a7c35586a90d4e 0x14d42aa803b028a 0x13f423b847905d6) (w 0xee005802901fa 0x6741fa81df0a61 0x31e1218241018e 0xa3c148819d07f9)))) (q (q (q (w 0x20f425840c7818e 0xeec3f3835d0c7a 0x34635686a90d4e 0x11dc005803b0d3e) (w 0xbac07e84fd08f2 0x7fc25a400b8052 0x34e0d487630077 0x13ea07ec32d0499)) (q (w 0x208a097c00b06ce 0x3a431e869b0b3a 0x104168800908be 0xd6c1fd83b30762) (w 0xd7421b843106ae 0xf6c27a81a70892 0x1aac35486a70776 0x13e423b847905d6))) (q (q (w 0x64609780290016 0x49c31a85050cd5 0x2284168814508be 0xd5c1ad83fb0762) (w 0x11241ae84370862 0xeec1ed84f5034e 0x1aac35486a708fe 0xbac07a8191000a)) (q (w 0x11dc23c84fb04d2 0xa4005853509f2 0x1c4425f4127825e 0x1f744108205040e) (w 0x10c41fd86d7092e 0x13d40d3844906ba 0x1a9c23f83bb07b6 0x8b409386ab0d52))))))) (q (q (q (q (q (q (w 0x13e423b847905d6 0x49e09780290016 0x8f420c80fd0625 0x13ec42884ef01a6) (w 0x143c27c847708f2 0x180c0cc83f68323 0xae418682890562 0xb2c1bd82fc8333)) (q (w 0x125c40141c580ba 0x164c14d87410a9a 0x35402381050aae 0x22023c1a709ea) (w 0x20c0d480d30332 0xeec023869b0376 0x13b41cc83970d4e 0x4bc093850f0322))) (q (q (w 0x11e417584250a6a 0x2c27c84770896 0x9ec3f540478052 0x11c068812e824f) (w 0x2c27c847908ee 0x130a005c02905d6 0x194422988030372 0xb8407883b6808f)) (q (w 0x4be1cc800881a3 0xbf20c8c59d0c79 0xd641d84199859e 0x11dc16f83030616) (w 0x13bc11e81388377 0x214418985150246 0xdbc1814139818a 0x4e41cb831305b6)))) (q (q (q (w 0x2403784fd0616 0x76209cc0a30106 0x9c413808f03e6 0x17403782f505ee) (w 0x6343f4852483b3 0x13b403a824504f6 0x11fc27b81d90762 0x1124062855b0d52)) (q (w 0x4fa0edc1bb0d4e 0x4fe15c814f0c52 0x153c35583db03b5 0x139c276813f0956) (w 0x11e40ec83b1076e 0x3140dd844b0272 0x28c21080830012 0x10ac10780088107))) (q (q (w 0x88c15580088273 0x28c34481390ace 0x9411185668273 0x13e409c82e10012) (w 0x31c1e340258146 0x168438584e709da 0xf1c1d840c78012 0x205c0ec84ed07ea)) (q (w 0xa4406380c500ea 0x11e405184f70ace 0x14e4214851c80eb 0x203a063c50308fe) (w 0x3c10282071012 0x31c35582910776 0x1b44310864b0cfe 0x17642ce85b30dfa))))) (q (q (q (q (w 0x18d431d87410c72 0x1a7c3f381a70c7a 0x13c403a84fb04d2 0x11dc35486a70932) (w 0x20c356802508f2 0x3d42f8869b0d12 0x5a40b78161084a 0x2e014800b02e6)) (q (w 0x3e106807f0125 0x1b02012c55b09f1 0x17a416c402987b6 0x1fe027887680eb) (w 0x10d2019c03305ad 0x10641d840838806 0x4e61a382e8818f 0xa5a09fc36b0885))) (q (q (w 0x53e27884990a06 0x1c4a0b7c56109f5 0x4620ddc47f0a06 0x4620ecc05f0186) (w 0x1cdc1d3401b8036 0x39c1d941db8c5e 0x82e02d811883e3 0x83607387470769)) (q (w 0xba2107c365098d 0xe641da83b3068a 0x8f624c853e8447 0x462120c7510a49) (w 0x44a126c113006a 0x26c235425d81c6 0xb0c33c427588d2 0xa1627887168507)))) (q (q (q (w 0xbea147c449103d 0x13c3fa429785be 0xa8e3a7853a8533 0xea2141c3bd0505) (w 0x114a155c3b90586 0xe0c22142b18892 0xb3e1c1843c8573 0x102216bc2dd08d1)) (q (w 0x10542a842e1881e 0xbde05a823485eb 0x44217cc3030911 0xbee05f805b01c6) (w 0x2fc0a180170221 0xd162df85ec865b 0x110a1acc26d09f5 0x160c318435d86e6))) (q (q (w 0xdb60bd875286cf 0x13e2012c4790049 0x16ac0e1437388ee 0xb7c23b872086f3) (w 0xe2e2ae84f88707 0x110a1fac56509f1 0x1041d943fd82fe 0xd2c25b44098762)) (q (w 0x6c623684690362 0xed41db83410995 0xdc01f83010e42 0xedc1fa81b0884f) (w 0xb9c236803f0ff2 0x10ae0c184408853 0x112e2a5803b0a9d 0x1022244c1690861)))))) (q (q (q (q (q (w 0x1fdc299448b89ce 0x12fe1bb843e8963 0xff2263c40b0e91 0x13ac1d843fd882e) (w 0x132e1cc8702882f 0xb7c216842708d9 0xe5c1d9442788ee 0x135602c8116899b)) (q (w 0x452277c55509f5 0x832011c01d0046 0x108a01bc0370072 0xb9c0974039861e) (w 0x12da097c3b70766 0xa9438c430f83ea 0x1c7434e4517853e 0x149e05680b30d2e))) (q (q (w 0x1efa29bc2910d2d 0xe5c263454587b6 0xddc18944c787d2 0x7322a6c36b0a8f) (w 0x14ac0f1855784ee 0xe5c06341e38a5e 0x15b613f8520818f 0xd36100834d0969)) (q (w 0x114a218c4050861 0xb0c22a458d88fe 0x167e02681068b2f 0x11722d0c4ed0489) (w 0x175429d45418a82 0x16961fd82848b47 0x12522d3c27b0e79 0x21620f2c33103ca)))) (q (q (q (w 0x9ac0b7433187b2 0x16d62c1863c8b5b 0x132a1a0c3410889 0xfbc25844cb81be) (w 0x170e3a782848963 0x3ea2eec4f3109d 0xefc03f40fb87c2 0x88e003822280ff)) (q (w 0xa207ec50f01f9 0x9a440040298772 0x19c0018068877f 0xe3c186838c80cf) (w 0x32400280ca80d3 0x32e2aa80fc8193 0x150207ec3bd10a9 0x11243bc438d89e2))) (q (q (w 0x150642d869e871f 0x14cc0f2c1e50285 0x25c018860a8bcb 0x8dc11981eb04e2) (w 0x160c3bb8255037a 0x13d410a85d90b66 0x74411941eb834e 0x16cc2c181eb037a)) (q (w 0x6f20e8c1a7042a 0x13d40f481ef0ae2 0x15d20f4c88b034e 0x95400a8031012e) (w 0x1b14365823708aa 0x8542d585a90e46 0x69c0c984f50892 0x7440068236802b))))) (q (q (q (q (w 0x17e2018c2150b06 0x18042ba8505072a 0x185c008831d0976 0xc4318845508a6) (w 0x540df81bd0056 0x150c2de85730c7e 0x112427a81a708be 0x222c0c9821503d2)) (q (w 0x141c33385f8802b 0x17e204bc31d10d6 0x5404b850d0726 0x115422984bb03a6) (w 0x222c2a180310c62 0x117c0df802b037a 0xae22484f5034e 0x1d8a04bc7750741))) (q (q (w 0x5e409441d18ab2 0x6740a08143000a 0x14cc2488129803e 0x14442898291048e) (w 0x2b4293869709d2 0xfcc34b4141814a 0x1a3c056814103d3 0x1c720a0c6a506b2)) (q (w 0x199a0f5c51107da 0x1f0c1d482d50632 0x1cdc052845f01fa 0x18bc43887410f2e) (w 0x11440c681950c4e 0x11f422481a70f76 0x1a8c029878f0a66 0x11e435386a3077a)))) (q (q (q (w 0x1a7c279858108e6 0xcd413682690d1e 0x8444186ad0abe 0x1a3a010c2910abe) (w 0x1a942af83590016 0xc24189802107e6 0x1902010c55f03d6 0x63c24683690bce)) (q (w 0x3f422a84510636 0x1ad43e5862d02da 0xef414180530c1a 0xc261ac868e83df) (w 0xfdc212814103de 0x146c1868311066a 0x8434b855f0972 0x11cc35384490d46))) (q (q (w 0x7be1e884790f1e 0x17c403f806b0259 0x16241f7811b0d4a 0x18fc32183130ad2) (w 0x63c435848d0782 0xc6c19b82d5032a 0x3f43d2845508a2 0x2b430687cb0c5a)) (q (w 0xd6434783bd0506 0x12e428d83d103de 0x1a8c01086970abe 0x1e3c23986a70892) (w 0x87c2fe406b88f2 0x1ab40f384f10ae6 0x140428782890ad2 0x199c29585330c7e)))))))) (q (q (q (q (q (q (q (w 0x6540c7847d091a 0x114418d833705aa 0x18b407e87a508aa 0xa0c30687370f96) (w 0x146c1ac868f077a 0x128422d407f8892 0xb4c28786ad09e2 0x63c23e886b0a56)) (q (w 0x18b431c845508a2 0xc2208dc4490a36 0x1c1c34d412d877a 0x40c34f80cd01aa) (w 0x13ec347826900a6 0x4b43e1839106b2 0x50408d860d0b32 0xf5c1ee83e30d4a))) (q (q (w 0x12e43c7806b00fe 0x1a9c01086970abe 0x8623c86a308e6 0xfd4035c00b0d49) (w 0x157c1ac80210d1e 0x8dc1b384548043 0x14843cf874c80ff 0x94208dc4db09c2)) (q (w 0x1172096c27104e6 0x185420341418f52 0x30c10541e78b76 0x37c05d811283df) (w 0x87e12082b08417 0x1d8a120c3410881 0xfcc29842d38aaa 0xc6636285d08613)))) (q (q (q (w 0x4f40fe81e10aad 0x55e0ac81570276 0x94c128802f01b5 0x104c074812e81b7) (w 0x120c38c40e9800a 0x56622a8453063a 0x6620f0c2df0f31 0xe320ccc00300ae)) (q (w 0x8da0fec4490932 0xd7c262431b8326 0x95426f845c863b 0x168c3bb42558e82) (w 0xcd60d584a3054a 0xd061cc80eb0765 0x7da1b4c7a108a1 0xce426041f784ce))) (q (q (w 0x71c0e582948673 0xa5616087668397 0x11c2014c1930051 0x69c3bb438d833e) (w 0xc1e18384608783 0x521ebc4870e31 0xf04119829f03ae 0x1b2c39184f1042a)) (q (w 0x1b1422985a90e82 0x75e22481930b56 0x1d6c11941bd837a 0xfb60c982150386) (w 0x6d2203c04d0381 0xfc3f241b5807e 0x121e3a383b288e3 0x6f60d381930379))))) (q (q (q (q (w 0x68a248c0610601 0xe3a0d1c2170432 0x9ac27d42198586 0x12ee02981c28943) (w 0x5563aa81551005 0x64c15887430029 0x11fc2d8827f04fa 0x1d0431580468a0f)) (q (w 0x1124334866f0ce2 0x120c2408718808f 0x14743cf87868903 0x38c00c812e8a1b) (w 0x64c119452782fa 0xf601e82e88a87 0x2b416183bd0d69 0x11240c9858c8aaf))) (q (q (w 0x85e10b82328ad3 0x15c616183d51095 0x11522b9c5730c7d 0x10fa2bac1950592) (w 0x6942b74589870a 0xf0c28e458d8b72 0x140c14243c38a0a 0x168e26b845c8a0b)) (q (w 0x1642142c499050a 0x6fa000c0db0002 0xc60c984490062 0x15ba06dc2c30df1) (w 0x15640d44591816e 0xfac1f883128353 0x70e02681c28b77 0x179e29885010a71)))) (q (q (q (w 0x220dcc1b91005 0x6cc236405980b2 0x4e00680128be3 0xcf619b833d0981) (w 0x16e2150c50b0541 0x1a922dcc207040a 0x9f410b41e983d2 0x17e60d38460842f)) (q (w 0x145c38c829d03cd 0xa76224845483cf 0x17f60ba817b0d09 0x17f434981810d0d) (w 0x180623f84568bfb 0x18162ac828b0ddd 0x1a6a304c1750d35 0x60c34b460b82f2))) (q (q (w 0xacc15681cc8c2b 0x55e08f8156855b 0x2f605e80c50011 0x13120cbc1970465) (w 0x3740ab42338936 0x55e162829481bb 0x29e05380b10aed 0x48615681210399)) (q (w 0x1bba0e6c1830225 0x1ed42e442958aaa 0x126e37f8786858b 0xf5a0e7c1cf0985) (w 0x1cac1d043d7890a 0x56626b8158890b 0x7422bbc88f0209 0xb0c24246178966)))))) (q (q (q (q (q (w 0xfa41f78312890b 0xa8e15188028c3f 0x14ea314c7d10011 0xacc13245178a2e) (w 0x18fe1b284c48567 0x1812320c16b0f35 0x1ef421a460587e6 0x1d0401544c18982)) (q (w 0x1fc2e282c90c87 0x64c22481d7046e 0x1c9c1d14237842a 0x126c21746478326) (w 0x19261b087fa8937 0x18c431385b30c85 0x854224819308a6 0x5ce0b9859e8c87))) (q (q (w 0x18342c1862d0ba1 0x169c2e8459f8c22 0x7c35745d18476 0x86010869c803f) (w 0x14f424f849d02b1 0x11b20acc2a10a7e 0x186c217403f807e 0x18e42ba802a8543)) (q (w 0x174c2eb86c5089a 0x15d610a81930892 0x193e3a086e10509 0xac216bc4ad05ad) (w 0x67c23746518c5a 0x197e156815c8caf 0x842335c64d0985 0x25604a808f03e6)))) (q (q (q (w 0x38613580e1022d 0x8f20f9c26b0ced 0x180a108c3c10baa 0x60c22243238646) (w 0xc8e191852a8bab 0x1f3a178c04905e1 0x11d416b4673817e 0xf0627a83c085af)) (q (w 0x190223ac4f50bf1 0xf9408d45f9880a 0xcd627983348237 0x193a293c4130a4d) (w 0x13c4142464189e2 0xae0c9802a850b 0x372108c4f30421 0x15841b940dd8172))) (q (q (w 0x9b613687d88c9f 0x46233ac2c30749 0x19442e546778302 0x1d04226802a8ca3) (w 0xc9e193852a8cf3 0x48615687ff0241 0x4fa295c5850b25 0x125c4454585882a)) (q (w 0x1a1e02d81108d0b 0x21c428981df0251 0x4ea094c1eb0a66 0x4a438e41df879a) (w 0xc22094c29107e6 0xfcc0f28143003e 0x7e09485630522 0x1742094c55f0239))))) (q (q (q (q (w 0x7960c987230d8a 0x19ac0f5c7230631 0xc66040815c8613 0x1dda1e6c60b0d2d) (w 0x23a289c2a50342 0x9ec2df407d80fa 0x14ce13d8542811f 0x7260e381c90575)) (q (w 0x16cc2c180130635 0x64c32182b10c62 0x150a009c1a7042a 0x49e10a8013024e) (w 0xde22b1c36b0879 0x64c2e8c209009a 0x105430b460b83ca 0x16cc0d380308c2f))) (q (q (w 0x14de29b869c8063 0x14fa321c1a70c81 0x6142c442a98552 0x70e10481c28b13) (w 0x5621bcc05106f1 0xa7c29e41598e8a 0xb0c1e5466b8a16 0x1a3620883b08797)) (q (w 0xb0c03f84e10e59 0xfec29f46938326 0x1a6613184870536 0x4061dd80b30201) (w 0x10ca357c47708d1 0x6842c644038806 0x130e23f84c28b1b 0x13cc15281ab0545)))) (q (q (q (w 0x8d437a85228357 0x8d614080b507ca 0x492069c55901a5 0x52404f82790262) (w 0x110428884cd0a5e 0x40a04fc4c707d2 0x59c3444125819a 0x10c13241318d36)) (q (w 0x52616d83b08087 0xc6a0b3c40f0ac5 0x103c0a442798cb6 0x4fe207813e8293) (w 0xd72151c33f0625 0x3642b742a5881e 0x27e205809e81b3 0xd76200849d0a7d))) (q (q (w 0x127607880eb0011 0x114a0d4c4110351 0x19f4362859b0372 0x141424c814f0cf6) (w 0x65a0a7c47f0892 0x13b41d8419784fe 0x9fe2b2811c8373 0x19d21adc35b1031)) (q (w 0xc4a263c69309ba 0x1a32282c41d0832 0x74229fc4110dae 0xfc425f41d18822) (w 0x2a405b8000897f 0x2a42c84001842a 0x15be1a4815c8ac7 0xa822c8c33f05d1))))))) (q (q (q (q (q (q (w 0x196e1af83db0796 0x116a263c0b3098d 0x1912019c45d0066 0x19e42e5464589ae) (w 0x131a33cc2150b8a 0xa9c10844c7877a 0x1ac619084408423 0x199a359c5150895)) (q (w 0x3bc090435586aa 0x1ad6071873e8243 0x12da32dc3b90cb5 0x11a6236846903f6) (w 0xe8c3d686450c19 0xd7c1e5878288db 0x102620584088797 0x121626c84d70909))) (q (q (w 0x10342a346458a3a 0x15742208241088a 0x1f602b807c8a8f 0xb7623b82dd05f1) (w 0x1bf436280db0741 0x95e0d3825681b7 0xeda1d0c41b0999 0x10ba35cc3470696)) (q (w 0x10b2176c2ed10f6 0xb943c8403f807e 0x1b06224807e8d7f 0x2ae05582810475) (w 0x1b0206ec17501b9 0x102c26646c18326 0xdc42b2843c8d9b 0x160623c858086e3)))) (q (q (q (w 0xb72369c0df0769 0x1abc234830d0686 0x1b6e3dc84fa8d5f 0x22377c0bf0221) (w 0x45c01bc0b9006e 0x52c22146f1839a 0xb4439c82648df3 0x117622e845b033e)) (q (w 0xf1609780ed0789 0x1dcc3b2804905b1 0x166c0a046fb86be 0x3bc13741418bb2) (w 0xdf4189459b81c6 0x1bfe0bf866c86fb 0x14aa10dc21b0b19 0x138436a80d7034a))) (q (q (w 0x121428640d789a6 0x101e1048406890b 0x14ec34181410cf9 0x137403c414189e6) (w 0x1436202871e80f3 0xd0c19f86d70d91 0x133607184cc867f 0x21ac24684a50ae5)) (q (w 0xd7424f8480891b 0x114422a81d5091a 0xd76071836c83ab 0x13741d882d108b5) (w 0xe141fe436d8722 0x34e20880d287fb 0xeac17e8329064d 0xe61868038864f))))) (q (q (q (q (w 0xca6257841d106d 0x482160c2c10d6d 0xd4c217412182ee 0x3ac13043538802) (w 0x101424444558452 0x8f4403828488b7 0x78c0ff8762847b 0x10fa142c50f0a9e)) (q (w 0x1b4428f4481830a 0x15e433a44898d8a 0x1b1437e82c308fe 0x1fe41cc80f2891b) (w 0x1f2079c4110762 0xb9c2f8407d86f6 0x12960628026893f 0x202a28fc0f10ff9))) (q (q (w 0x14ae11087c50c26 0x46e23280b50235 0x1332232c55d1135 0x604339441b8836) (w 0x15ce279866a899b 0x1b4a204c3970811 0x107419f45798732 0xf2e1dc83ca867f)) (q (w 0x46a160c3b90581 0x854015411b8502 0xb7618682dc8057 0xdb206dc2c301b5) (w 0x139c193436d89a6 0x48e0918312864f 0x16002800700c9 0x22032c5030b91)))) (q (q (q (w 0x9c412944d381ca 0x1cc03e427184e6 0x9ce1f5842a80fb 0x19e4008800d00fd) (w 0x69c0eb876d037e 0x360c98449042a 0x4602580b10205 0x12e20986b10cd9)) (q (w 0x122c1d8837705d1 0x2c6273830d087a 0x110a081c47907e9 0xc8422143eb867e) (w 0x13ac25443218882 0x17c37743f58852 0x69c24c814080bf 0x1bb4115824e8853))) (q (q (w 0xc6c057802a8457 0x18e422685d30e46 0x137c2d740af8bae 0x64c26386930c22) (w 0x1cb2215c3bd0166 0xff2226c72909be 0x12fc01643fd8aba 0x69c27a8154897f)) (q (w 0x131e164867882ab 0x222d7c35f0935 0x16e02d805580aa 0x18a22e4c2df0921) (w 0x17c611080c30176 0xe8c1c9839502ad 0x39426a41578752 0xe5611082608727)))))) (q (q (q (q (w 0x87a26ac2a710bd 0x90c122827b031a 0x29c03a421f88fe 0x91626e878680eb) (w 0x186436286e102b1 0x80a2fcc5f90c36 0x11dc14b420385c6 0x10842b384f8852f)) (q (w 0x1edc3c342e3876e 0xecc1db839105a2 0x1c6038878c8c23 0xbcc2f4833705b1) (w 0x29e07c80a705de 0x21ca07cc0bf0d0d 0xc4435942d9882e 0x38c2b7861e85e7))) (q (q (w 0xf61a4803c882f 0x153a1a4c3610a19 0xb7c16c43618a2a 0x2342c785f485b3) (w 0x13e02783630532 0x86a046c4a90011 0x131c360421b843a 0x170210ec2150636)) (q (w 0x74c289812d009a 0x75c057800d037e 0x13c40c98013037a 0x1472057c1a7042a) (w 0x1bd42b6412d8b9e 0x16408841d3832e 0xe4c004405980be 0x1f7a02fc1d90416)))) (q (q (q (w 0x2411484cb0732 0x76607383930032 0x3c420486e30625 0xb3e20582ce8727) (w 0xed2205c04102b9 0x158404f425b84b6 0xd862068360898f 0x1212286c79f0c89)) (q (w 0xe441d8448588fe 0x111228ac2d107f6 0x43c0a3451d86fe 0xb7c27583b1076a) (w 0x1404a4147884e 0x50c209828d0db2 0xdfc03983f1087e 0x13ac01f4005830a))) (q (q (w 0xb9420786bf076e 0x14541ed8484807f 0x12a204ac65b0796 0x9ac347428d81da) (w 0x1a5c00c86f08797 0x8e2254c0e70c2a 0x8e60c985ff0c5a 0x8e434e8465077d)) (w 0x39c3ec878f0952 0xf2c23f868f0a4e 0x2398d3e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287839149721668765750658886443014),(2,39881403955512119769153516879410790545),(5,12147499033),(6,572013781551865909),(7,72845455265533977341075596),(8,1261056275853262853),(9,59380540563509),(10,13208332659427186745388),(12,828750302635278469),(13,6789217068524942598292),(15,9335065910729732497556),(16,16980516916),(17,887310291930628229),(18,17114734793),(20,563012082338439221),(21,13209201878894280876036),(22,119860459282631),(24,1950255458145460277),(25,886463599936557923091402571848),(27,55617339917753183869411460),(28,1144037465621373086),(29,1080995317645164735),(30,126457260597391),(31,1044962122244153526),(33,7342659925882862485639),(35,14056950471052497879143),(37,1153045213423599775),(39,2292130184724958166185804556279820),(42,689131017068421252),(44,60754426100887967289737362),(45,84122438606985),(47,905324692319240345),(50,1711437685778686044),(51,109961364504713),(52,1080987069898621072),(53,15033868313),(56,72845455256526777952116878),(58,3763487110842024108038),(59,463909248217513992),(60,209464213528644),(62,61964864567030738534408327),(63,3615868112362147184660),(65,106389051190798420002734111),(70,1040446972711026820),(71,229260858523701),(74,563012082338562121),(75,27808540847432598708322312),(77,127006949040225),(79,140754468741339),(80,15570739353),(81,99516473909395),(83,6652882916364823679045901381443590),(85,11363757328497979400217),(87,4685977454509031858201),(88,77380513756812893629415629),(94,99516339626118),(99,17114554566),(100,98966516727957),(101,140204712763580),(103,14647975850801707081753),(104,122059281064071),(105,9408979020254428274894),(107,3247000785980670287879),(108,14646962509548863242244),(109,1878051628054552612),(110,8191345248066774179987),(112,824246703410585736),(116,127008693805203),(121,77077322927078571567677574),(123,1612345298024710199),(124,5903665252851260727429),(125,229256563720269),(126,180325276262425),(127,217897999981465577918348574728),(128,10330613559580409667606),(129,16175079625),(141,68725382750237),(142,17181843687),(144,8191178622027521302673),(145,927853684095951003),(146,10330856773201271357448),(147,93096733982840337333674037),(148,16980517095),(150,37783433354950487688118292),(151,127008492404868),(152,86871082541081),(156,1076486768202145926),(159,1153045213558153376),(160,38387896273771049448300582),(163,4868352778878360447609992362795152),(164,123709152682185),(167,4686036009554417606750),(168,2941239),(170,495452587551006768),(171,102762089264512695468720134),(172,7748761920290658006027889019224095),(173,15570509876),(175,85770296074293),(179,1153045214430617801),(183,16980385976),(185,10330613578821393350673),(200,2941209),(203,1387177408264028205),(204,7674764379501364387975),(209,3800267998004917886980),(212,140204712927422),(213,4686022494356817502255),(216,628946084066479763374172848263),(218,100067236438167),(220,14899790003),(221,38388006990269789503995952),(222,572013781216305200),(225,1333127614524760081),(226,923348437818286213),(228,105015575683230),(229,103915929854108),(230,8301863581822666064020),(231,13577312605488510509093),(232,140204713033953),(233,4612235508163019161645),(234,4259926916113854163133997308006021921193312314),(235,1337638915230064693),(236,905324692453458073),(237,1607835650009628692),(238,103366375415941),(239,67405731997284298554245260),(240,127008694296777),(241,9445872513898734149806),(242,15385737618081358192660),(243,1947346557761733558664032065798188),(244,139103052759068),(245,229255422582804),(246,1612398075925291063),(247,6789217058628868120709),(248,122059885043865),(249,824246703410585748),(251,824258249356419222),(254,4685981958111276548134),(257,8560329696077853892743),(261,828761847977156755),(262,891813893571395737),(263,13577312604388260708369),(264,38387564200847577012674591),(267,1387177408666705956),(268,195719982555189),(269,247726020004995076),(270,56628540252180),(271,455616644918064994845545259100),(273,126457260195987),(277,22065183851956492757573654),(281,13577312601638340788271),(282,4612235516959112183837),(283,572013781216305172),(284,8523409140697031688216),(286,7748766889280406320438368174661726),(288,1153045214430617760),(290,1531278305306280009),(292,126037453499358649667747908),(294,828750302635262087),(295,1396149973036613654),(298,1022632168554671294810721402902),(299,11437512807084491972630),(301,945864785815593127),(302,828750303037956244),(310,127007083372697),(312,11437512783995016241174),(313,9445746397715937599641),(314,1071984270166999137),(316,3984938101825159331860),(319,16175128801),(321,1531274455740031001),(322,1153061709319749852),(323,103915996954781),(324,139100905971886),(325,139100905914525),(326,127007687172231),(327,1603350194404778052),(329,139103053660317),(330,140204712886460),(331,127007553298628),(332,99136086568917154631196689),(334,195719982514212),(336,15348127970173423124560),(337,119860794851527),(338,1153045213557817489),(340,14093884489946221633567),(341,1531277205794529300),(342,105015642783903),(343,17114734823),(344,195720318345252),(345,6752310067929776644246),(348,9445818456959444656288),(352,1531277205123473481),(354,114861087508182335874629700),(355,127008492822678),(359,9445818456959310586057),(361,140204713033950),(363,1085494518957596873),(364,1071984270166966473),(366,127007553347785),(368,1013430876330582176),(369,76171182117835290732388502),(374,7140220314489456516968209581678660),(376,99136086609457797950652423),(377,9445881515601102094555),(378,9445881514501254799550),(379,1387141674136125469),(380,1044949476451098822),(381,5903674262249740050565),(385,1044949476249747589),(387,108207051885482860851552294),(388,4169459615994554482708),(389,1044947826981871749),(391,1144046262788145329),(395,14898749463),(396,67103020796430335752716433),(397,169328347856916),(398,13577312605487772540976),(400,1153045214564819104),(401,9445872513900076564689),(403,633901772900403556802455216264),(404,140204713058511),(406,66497856775238581711192197),(408,12987016787981637361696),(410,4686022490505305563183),(412,13577312605488510918735),(413,13023973324872827199510),(414,1657386792527716423),(415,140754602827983),(416,14899667091),(418,180874226663477),(420,2576175533993429144267357254049809),(422,131957436235919),(423,981899631423725713),(425,106390158035981836896297033),(426,34155216928462866128879620),(428,17181352089),(429,1657386792662081613),(430,905310946544746641),(432,1153061707440677054),(435,2924853),(436,32644613087790338870378504),(438,1612410719772139603),(440,1085491220154384591),(441,17181761737),(444,1873537580382060561),(446,1085491219885859022),(449,127007351971976),(453,17114661089),(454,1071983720075411495),(455,195719982514229),(457,1013422079834775687),(458,828762948898177174),(464,14698143894),(480,1396172513494884405),(481,1711436585126060123),(482,127008492478596),(483,14966947999),(485,12416639000),(486,123705862897692),(487,139102919057565),(491,37783101318059662709833774),(501,9445881507354227892384),(502,270246217769156616),(506,1044962122243686535),(510,1148541613527785617),(513,106389051208812818512216095),(515,1333127614658977809),(516,15101288583),(517,67102725648525156399825031),(523,5132006769845088384195648189358233),(525,14698143897),(531,127008761258166),(532,4686022496006085001271),(533,4899381273),(534,8560329705973257519238),(536,106390158035981836895911967),(549,77380661420845722727334094),(550,3246996289529277874196),(551,1824027674583752780),(554,101167352037523),(557,106390158035981836895903769),(558,886422498856947907513941811298),(561,202863116861448),(563,3137893),(564,76775645027646455489872070),(566,37782916774056632705646612),(568,828754151395762311),(570,1612349146650951735),(576,8302034753246813462673),(578,4612194975768721899593),(579,999900284628287638),(580,1878069771338547260),(581,16846143623),(582,15385147569555500507156),(584,8560226109437932413073),(589,29319919527920164615618633),(590,12282159236),(591,1044962122311065735),(592,17181368473),(594,59244043621148172366184581),(595,10367507070271575687200),(597,140204712902846),(600,9445872500153832145056),(605,1333105625097601049),(607,68010268689586851159474333),(608,279807698323468965197577322528),(609,1657393389933281328),(611,16980386011),(613,127007083143315),(614,8117414155484079988869),(617,84122774159492),(618,93696437024583479221018649),(625,15643388478538002350130),(631,17114833080),(639,132506655137976),(642,17114587340),(643,563012082740944949),(646,12581242467603138150473),(649,11437553347727475515439),(651,63473212966842433649301110133958828076),(652,855784546461016217),(654,9445746396615486472337),(655,1040432681274720391),(659,1040455221330043033),(661,828762948898046100),(665,169337474687026),(667,139100904914972),(671,1153061708313141446),(672,10133880862),(673,169328817643570),(674,15385147560759407444028),(675,1148541614803198112),(678,123709689569481),(683,3394529689929487949832),(689,218256615055366),(692,1603350194404778037),(693,11437553313091718209561),(696,1531292598890332233),(697,1720444882952609847),(698,170980970782773),(699,217901628124150118095859662856),(700,13288808595),(701,6789117975588573945992),(702,2433305),(703,4169401060404648001568),(704,16980517065),(705,3547445),(706,9445881507353221210272),(708,8302034753246343700625),(710,2140070034721686568964),(711,3547409),(712,1035942826683719814),(715,195719647010852),(717,101716906467479),(718,3547417),(719,187473980727316),(720,950360688592978068),(721,13208422764408774385702),(722,14094316844858177626215),(723,1153060607592603709),(726,139103321907353),(727,34155733495852522252419145),(728,68727060529205),(729,3547433),(730,2941237),(731,314463368375831114154378469384),(732,217710886076465),(733,123709890871453),(734,222105241501740),(735,229252738285621),(736,4132331908230449299472),(737,13245334269153927553118),(739,309521885637935051961304080413),(740,8560329696077853958289),(743,1715930835213123604),(744,1873559569809219601),(746,9445746396615687774361),(748,3547447),(749,2250764014361342476316),(750,14093884489946423025695),(751,113812742332566),(752,4686036006804966998054),(753,3252551),(754,633901773527633376707089768596),(755,7748506937589557275769059312255070),(759,4169450597801525805073),(760,7342632904285299613845),(761,1855551774141587509),(763,1783495277937418316),(764,21103888037222539177463796454171861009),(765,217709342736460),(766,725163654659670032),(767,195720318058549),(768,1603350194404491300),(769,9445872513900076564684),(770,1148557008301310109),(772,88521223381022),(773,633901772789281654372483366929),(775,100617461989524),(776,67100917426213581190889497),(778,123705863905308),(779,1148557008704381135),(782,1531277205727543364),(783,139103322218702),(784,3514721),(785,16106528785),(789,3449189),(790,3481957),(793,1711437685778686012),(795,16107307057),(796,3481959),(799,13577312605487772336145),(800,15237582624166085640230),(801,15237582624166085640247),(803,3394597271413300019220),(804,12101501009900731924497),(807,139103724904649),(808,169881795092516),(809,8523251547150365376687),(811,1071984270166769703),(812,15237560108916392214578),(814,169882801766436),(815,67102135271650004401569934),(816,66497856883338167377436820),(817,4686036006802953830436),(818,1878069771338743844),(819,373841655125557252),(826,1531272257321115668),(827,6789108968389184987272),(828,1391668913397735428),(834,196828621234231),(837,109960826658825),(838,140202833756358),(841,441401146893312020),(842,98966515687445),(844,115459204999266212640710766),(855,76775645027646455489831110),(858,123708346982553),(860,16040714390),(861,855785096552554646),(862,14093884498194169839678),(863,127008694223055),(864,463908148571684884),(865,1720444882952806462),(866,3416421),(867,1387141674136125465),(868,140201827098822),(869,3383607),(870,15101288598),(871,14093884498192760234015),(872,3416445),(874,10330573028283274960903),(875,1153061708313116883),(877,17181122612),(878,140204713017564),(879,140201826705561),(880,3383679),(881,123708951306390),(882,17249050720),(883,17247993952),(884,17249067132),(885,17248010364),(886,1333105625097617433),(889,17114833128),(891,2548021),(892,77379554490082915784056983),(893,6653437521059279943795791186436164),(894,3416405),(895,1153045213624918161),(896,15827743316089871400992),(897,127007687516310),(898,3449173),(902,38387896201690914952200230),(903,6789090952340601815068),(908,3320765255823988736044),(909,110514274451588),(913,3416373),(920,1711436584052031547),(923,3514709),(925,88521223381088),(928,3383655),(931,950360688727212182),(937,7416311777694326096017),(938,162731278073894),(939,139650795937950),(940,1531274456746844180),(944,240188780625112002195978715144),(946,99136086609457797950636040),(952,2793801),(953,1477229061658452038),(960,162731277991944),(963,1531274456747098185),(964,101717040627765),(965,38388006895662307465281567),(967,1638469),(969,100067437764742),(970,1787959290313760772),(971,3514697),(972,15101288646),(974,13289054355),(977,846777897297813668),(978,12101460469257547055129),(979,12685090981),(981,6288178402118698751321247771410470),(988,12416393268),(995,309521886412783883548008874022),(996,15570755737),(997,3481929),(998,900799097895395409),(1001,828761847171096613),(1002,633901470742785174533660311708),(1003,38387490413869084560539692),(1004,15503794360),(1005,195726290993188),(1008,69520023853916902212681862),(1011,1612358493171146807),(1014,1153054010859184288),(1015,1153045214363123869),(1016,1040455769877504071),(1025,1612353545167495206),(1026,140202833756310),(1029,9371774752393350267028),(1030,17114603704),(1034,1085494517749588104),(1038,16845947030),(1041,7140101456227085906117660854444057),(1047,3023129),(1058,131957301944492),(1065,1612358493171146822),(1067,162730942341125),(1074,1878069771674329124),(1079,1152990782161338398),(1082,1711436586065207341),(1084,855784546461073567),(1092,115462211297415),(1093,196819964190775),(1096,16980517048),(1101,17181368501),(1104,8191300224714951295122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751149,get4 s2751149 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751149 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e0c180c10035 0x80c181879d0011 0x1a2423b838505be 0x7ac2d581c30d46) (w 0x2cc34f81930856 0x1ab20c1c23908fe 0x194c15a86a30cc6 0x90c0c6827b050e)) (q (w 0x9a43ec82210c1e 0x70c28f80bc8387 0x60c34e82690442 0xef428641838d3e) (w 0x1a5c23f83e50506 0x60c11c86a30387 0x80e34f82690fb2 0x2ac2e7865d0a45))) (q (q (w 0xa0423f819307ca 0x80c34e86950d2e 0x1a8a055c2390306 0x193c34e81838856) (w 0x1aac34f85ad0d1e 0x9a40b742038156 0x2ac355869f0406 0x9142cb40ab8d52)) (q (w 0x172c31683db0772 0x232101c5cd0e6e 0x604089408d893a 0x90e16885788473) (w 0x91623b82df0d5d 0x402143c3cb0d3d 0xc0c0b48351094e 0x234066854107f6)))) (q (q (q (w 0x91427587030762 0x11dc16f86f30f3a 0x1a7421583bb0d46 0x406143869f04d2) (w 0xf6c09684d908d9 0x64c1dd80b308fe 0x1a7435482458d56 0x1a7c080828704d2)) (q (w 0x13b404d83b48203 0xad6073851904c6 0xe162bc809b08a9 0x23400481b30e8d) (w 0x1a8c1dc849a811b 0xf441fb81810f9a 0xe413b84950a62 0x152415e87570ace))) (q (q (w 0xe5c1fd84fb04be 0x20741db84ed0722 0x1f640d7809b076a 0x6be1c2808d0032) (w 0x11435183b90ec1 0x4cc0c080270f9a 0x125429881cb026e 0x108c3ab83c90336)) (q (w 0x152415e85670072 0xb4417283fb09f6 0x98c24384e9044e 0x6bc1ca8261041a) (w 0x23400c802302c2 0x1aa4055869f070a 0x1a3c08087d9028a 0x8c073868e8047))))) (q (q (q (q (w 0x26c1db40238d3e 0xad2099c0e7090e 0x6434d8133029a 0x8c0738385011a) (w 0x8e347869f0202 0x10ac046c00b0d39 0x4043ec80230d46 0x1a4c26e844c8047)) (q (w 0xee406d82a08203 0x2ac01186a48267 0x2ae27587028047 0x386030817b01c1) (w 0x8a09bc1830d1d 0x96a0cdc6a504fe 0x26e34f819b0136 0x40616181930201))) (q (q (w 0x23208ec11d0045 0xbac07a819b026e 0x241658296835f 0x127c16b83130992) (w 0x11cc275839704ea 0x1e74011811d0336 0x11ba0cdc69f05be 0xc0c26484fd0136)) (q (w 0x1e740cd88890012 0x47434f847305be 0x26e0d786a30046 0x11cc04d87c90d1d) (w 0x152011c0230d3e 0x180202ac11101f2 0x26e0c9831b06ce 0x11fc36286d10589)))) (q (q (q (w 0x9440178000823b 0x94a000c21504a6 0x2dc00085fb01b2 0xea42b883530152) (w 0x176437e80fb0c42 0x14ec341867b0d02 0x140c27983db042a 0x16e2000c2c30772)) (q (w 0x1e043aa80490ac6 0x160c0cb82170b1a 0x2a405b86310b66 0x85423f809b08ae) (w 0xfb2017c1930586 0x86c12740498502 0x105c220409b84a6 0x1b940be86b50826))) (q (q (w 0xbc35440d98d4a 0x1ee416f827f0d46 0x36435585270d6a 0x1ab415386a50d36) (w 0xc8206cc29b0046 0x3ee2ae83130822 0x1220cbc4b305e9 0x13ec35187b900a2)) (q (w 0x8c25586ab06e6 0xabc35482090aba 0x61c30a86890822 0x15740cb836101f6) (w 0x1a3c06c86a50536 0x11fc16184888093 0xfbc191843c81b3 0xecc17284e70626)))))) (q (q (q (q (q (w 0x134c0974187876e 0xc8419f8312825f 0x1a5c30a82730886 0x160c2a18281032f) (w 0x11fc0c984530c62 0x157415784110d52 0x1344279819b8d5a 0x1a8a0d7c023042a)) (q (w 0x16ec1b581b3805e 0x185434b84410886 0x105420680fa8397 0x157401186150396) (w 0x1a940118215046a 0x17ca07dc47f0d1e 0x11dc16c41cb8dc2 0x125c011802f0d46))) (q (q (w 0x72c35e853b07f6 0x6bc02480fb0d5a 0x1aa2017c68f0d4a 0xbe352802f04fe) (w 0xbc26b85030335 0x1a3c3528023042a 0x2942d083b2805f 0x137404d83a7019a)) (q (w 0xfec0c68195031e 0x18ac29e845708a2 0x19bc2e9867b0e0a 0xb0c23f8065023a) (w 0x174a07dc50309e6 0x84c13d825301b2 0x73400d8661019a 0xf9434b86150182)))) (q (q (q (w 0x1ab427980fb07a2 0x1f6440686a90d46 0xbc34e87b909fe 0x1a3c35280490046) (w 0x16fc10483788037 0x12c41bf827b0d12 0xc8c28883130f1e 0x1a5c30a85d50482)) (q (w 0x64c35486a303d2 0x61c1fd853c805f 0x1b2c3708253019a 0x1fc26385c509ae) (w 0x193c3c780b50636 0x13cc0c982150252 0x187c142407f8046 0x1ab4208861701f7))) (q (q (w 0x4a436d802f00fe 0x6c35586e70c9e 0x6e34780490d4a 0xb4c14284b30525) (w 0x150c1b385fe805f 0x32c36e827b08fa 0x107420c83130526 0xbe0118215005e)) (q (w 0x11413d83450ec9 0x166c0ba81110bca 0xb941a5838c8093 0x139428084230e1a) (w 0xe415386030a22 0x4cc1e880490d36 0x64c10a842507f6 0x1a5c05286a906be))))) (q (q (q (q (w 0x1fe1dc8101016a 0x172c33d862d02b1 0x179413d85430b7e 0xa9c2fc86890302) (w 0x1aa4024869b080a 0x1262798193042a 0x10141db859b0d35 0xf44149813305ca)) (q (w 0xbc356807f0092 0x40405280b50d2e 0x13ec1ac878f0772 0x1a8c1af81930046) (w 0x1b6c354801b06e6 0x1f6c17f402f8d56 0x1c0c16f8447021e 0x1a8c23b87d9084e))) (q (q (w 0x173431687370556 0x64c05a831b0b96 0xf74011824b042a 0xa9c19d40498036) (w 0x38c1fd869b085e 0x1fe1da83b1019a 0x82c34481ef0011 0xb9c2bf816102e2)) (q (w 0xee403f83dd05a2 0x1ee413686a306be 0x1aa401180490d3a 0xbb2024c01b07ba) (w 0x1a6c3e5861b01c6 0x1e1c202860d0dfa 0x1e3c1af83b90b5e 0xe4427584270d46)))) (q (q (q (w 0x8c12583dd0092 0x1a22024c6a90036 0x4bc34d85fd05f6 0x25c1fd840500a2) (w 0x1aa41af86970b5e 0x23c3dc40978772 0x1bec089832d0bda 0x18242f180bf01c6)) (q (w 0x10142fb812f0d36 0x1aa422c83fb0802 0x5c199408f8772 0x14a40348313003a) (w 0xcb407c82e50222 0x5e09783b7017e 0x2943b287710ce9 0x13dc3878113008a))) (q (q (w 0x5c1d5841f08d2 0x1554212814502ea 0xe5c1cc84eb0722 0x135c0ea40178772) (w 0x1b842b985dd0a7a 0x13cc2f685eb0d8a 0x13dc0d8401d854e 0x3e41db81170012)) (q (w 0x1a2402282d10302 0x7432487650ee6 0x155401180170d36 0xee4354835f09d6) (w 0x25c1ec808f07a6 0x1a5c1cc86a30722 0x19da00bc6eb0d56 0x19243b28689008a))))))) (q (q (q (q (q (q (w 0x1a6c05f84f7003a 0x38c1d68009085a 0xf4c047801701ca 0x1e3c1dc809707b2) (w 0x13ac1cc84270d46 0x6c011824b0722 0x1bac02486970d52 0x1e9c0134017805e)) (q (w 0x2fc266806f0232 0x39401c8009059a 0xb440c083b50762 0x1d943b98689008a) (w 0xd7c3c784250c92 0x72013c6a30772 0x1b8430e86c30582 0xee42f685eb0dfa))) (q (q (w 0x9a00ec2a7080a 0x1a6c00e87730486 0x1a8c1dc835f0f1e 0x4f410a8532803b) (w 0x28c05c811f0d3a 0x16fc29b402782ea 0x9c004832d04f6 0x1dcc2fa85ed0b06)) (q (w 0x5d414683b505a2 0xd7c1dc801d01c6 0x1a5c35586a30f1e 0x1bc0ef8422803b) (w 0x12441d8800906de 0x51c086810b01ca 0x1c0c16f84cb0b36 0x7423b826d0fb2)))) (q (q (q (w 0x92c0248697002e 0x1aa400d84250046 0xbc37586ab0aaa 0xb741b78146802f) (w 0x1094011824b0526 0x763ec84770036 0x7600e80490d2d 0x15e404b839100fd)) (q (w 0xa4c3c783b905ca 0x1a8c1af80490d2e 0x1bac00b83d1003a 0x1aa400d8023005e) (w 0xb7c0d940178d56 0x1b3c34d80e305c6 0xd6434e86a90396 0x109428d85350ace))) (q (q (w 0x8c00d80170a06 0x11dc01486a2803b 0xd6434e86a9003a 0x109428d85350ace) (w 0x25200ec01b002e 0x1aa400b80278772 0xdec18940178036 0x13ac36480c70922)) (q (w 0x1f6421382df028e 0x1ab400b86a308ee 0x1094011824b003a 0x144c2e040178036) (w 0x16342e985ab0eaa 0x2dc06d81d3042e 0x140c10184f30152 0x1ab41dc810107b6))))) (q (q (q (q (w 0x4a415786a30d56 0x21423984b90b92 0x6c0c98023042a 0x7600b8381002e) (w 0x7400b847302b5 0x13ac08783b4803b 0x92c21382df0706 0x36c2f640298046)) (q (w 0x1e3c1dc802f8c92 0x1aac1ed80290d46 0x1a24239812909fa 0x64c00d8017003a) (w 0x7600b847302b6 0x20543c584c90cad 0xed41e3810f0d36 0x1f6427583b106e6))) (q (q (w 0x6c125842705be 0x1ab409486ab003a 0x28434e8215055e 0xa6011801708e6) (w 0xf1c0cf878b0d35 0x1b3a01cc3b108de 0x106c34d859708ce 0x1a8c01182e50626)) (q (w 0x1a6c15380008093 0xe41e384970003 0x111c0c980490762 0x1a7410a801d09d6) (w 0x1aac01184730142 0xabc356801b0252 0xe601486a3002e 0x12b4189841b0001)))) (q (q (q (w 0x1a8c01c8275092e 0x1a7435586ad0052 0x740508129055e 0x6c011801708e6) (w 0x5e07185de8003 0x1492000c0010d1d 0x11fc36888650fa6 0x2ac213401b87b6)) (q (w 0x151200ec0230496 0xa61ed824904f6 0xc0a01cc5550509 0x11dc17c40498a9a) (w 0x1fe005800080d3 0xc3c25b82010125 0x1e4c0fc8092810b 0x18c042846f036a))) (q (q (w 0xc04034832b006a 0x10e421d8049052e 0x9fc1c581e1007e 0x13ac1d8807f0d4a) (w 0x92c21382df003a 0xdcc00080f50046 0x1a7200ec69d08ee 0x215a01ac00100d6)) (q (w 0x1472008c0110afa 0xa941894049830a 0x18e0c280490fde 0x1ea034c37f0901) (w 0x161c2c5806d060a 0x22c06a8795015a 0xd8c082804f020e 0xa642fa858f0b3a)))))) (q (q (q (q (q (w 0x11fc2f7404f877a 0xf14062801f0d56 0x5b409886970826 0x6840c7804f02c2) (w 0x1bb425d8857034a 0x188c14c85f50b66 0xef435480230d12 0x18a00fc00100a6)) (q (w 0x1afa027c2a50b76 0xf442dd84850722 0x19403c848480db 0x193419e407988fe) (w 0xe6c3338369091a 0x1ee1f0847f09ba 0x1fe228862d09c5 0x1e941d2833d00e9))) (q (q (w 0x1b143cb87370c9a 0x130a042c3bd0c5e 0x17b432687a50fe2 0x9ec05286608117) (w 0x22c047c0d9091a 0x1e403d807f088e 0x11fc279850300da 0x157427b86e70d5a)) (q (w 0xef43548425009e 0x6940cf801f00a6 0x215c25d818f0436 0xc4a03fc0230002) (w 0x1b9c26382a50096 0x492025c4250d56 0xf9424686110b2a 0x58c34d84130096)))) (q (q (q (w 0x402983bd015a 0x1fc376404b82c2 0x1b9c036808f0b56 0x1a5c02784f7084a) (w 0xef40b0801f0096 0x145a03fc6a90002 0x1e9419e8207097a 0xf541f0807f01fa)) (q (w 0x1e42f6864d0cf6 0x1b42798503011e 0x13dc37386ad08fe 0x12c34b804f0aba) (w 0x1aa4212802302c2 0x12e00f8001077a 0x41436a80a7020d 0x14c1de85950bda))) (q (q (w 0x1b9c036808e80ff 0x1aa4212804f09ee 0x3f2027c001077a 0x1b9c3e5844506a2) (w 0x41c24683d10b32 0x13c34b80ad0506 0x14c1de86a9084a 0xd52027c6fd0002)) (q (w 0xf8c2bb819501ae 0xa0c06a80ff074a 0x5fc34b869b015a 0x1fc37e804f030a) (w 0xef4029801f0096 0x116435186a90f1e 0x8c34e8001003a 0x70c354404b806a))))) (q (q (q (q (w 0xe22027c0010d56 0x1b6091813b00de 0x19c0a1823f0949 0x1b4034831f064a) (w 0x16ec05e8179087e 0x92c01f8413009e 0x13f400080f50046 0x3b400480030d46)) (q (w 0x400586a501d2 0x111c04284508007 0x69424b846b00f6 0x8ac00881bb033e) (w 0x11fc02984f308b2 0x9c2008c3bd00f2 0x18042ed86310bb2 0x14ea033c4f30cc6))) (q (q (w 0x1f2c34180fd097a 0x65404d85d70bb2 0x44102820700ce 0x1aa43c7869b054e) (w 0x13cc281812b0006 0x1a941c586ad009e 0x8c00586ab019a 0x7402586a30002)) (q (w 0x2f400240038d3a 0xfd400f804f0626 0x1a943c7803f0d9a 0x8c125800b01ea) (w 0x7400186a30002 0xd2001c69d0096 0x12c00184f90ac2 0x413f806a8007)))) (q (q (q (w 0x1f62001c69d0006 0x60c001400584de 0x92c002400b8002 0xc11680f50046) (w 0x1742000c00b0002 0x16142dd400383d6 0x1ae2002c55d0a8e 0x34c0e8833f0df2)) (q (w 0xd0c3ea400b8822 0xbcc225854b061a 0x761f880488023 0x7e000840d05e5) (w 0x114a00bc2db002d 0xd62011c483039e 0x103c1b840358aba 0x6240cc80f2807f))) (q (q (w 0x12e10f869c8093 0x1a72027c0c10d39 0x77434e4067844a 0x27404c880480d3) (w 0x1b635d869c80d7 0x1a72037c2690d39 0x2ec34e4079848e 0x1fe061869c80f7)) (q (w 0x1a72042c2670d39 0xa4434e408b8442 0x24e3d1869c811f 0x1a7204ac2890d39) (w 0x8b4064409783de 0x26e0fb869c8133 0x1a7204ec80b0d39 0x14ac34e40a19136)))))))) (q (q (q (q (q (q (q (w 0x29e1ca869c8147 0x1a72054c5f10d39 0x6c34e405f80be 0xa6014869c8037) (w 0xbda01ac0350d39 0x126401940ab842a 0x11c40db40338892 0x181402440ad84c2)) (q (w 0xc341b5813f068e 0x34c00581d103fe 0x964371400b8352 0x5bc00081a901a6) (w 0x42ae86ab0016 0x99402e849c8017 0x12d40fa81fb0122 0xeca01dc34d0076))) (q (q (w 0x139c01d855104b2 0x4008880d09d2 0xfe41bb832f061a 0xee2ae851b003e) (w 0x154425a81fb10f1 0xec1868189056e 0x13a421e844307f2 0x1534000851b0022)) (q (w 0xee208855d003e 0xec2ae878909f5 0x63413d80788093 0x1b1436882b10a46) (w 0x11fc224845f0c6a 0x1a9c34f84f5034e 0x104421e83d10002 0x1aa42ae801f0a9a)))) (q (q (q (w 0x13a4280868d05a2 0x124208801109ce 0xec2ae80010a36 0x1a1429f403b8016) (w 0x70416885a90e82 0xa024c1a700ee 0x1a7c05080b30326 0x18dc23f804d0092)) (q (w 0x435386a90d12 0xec00281850aba 0xbca001c00b0d1e 0x110c15c854d03c2) (w 0x133c2d1400b8822 0x12632186188077 0xb2026c08500d9 0x1b6a036c3e907de))) (q (q (w 0x10441f540778aca 0x101415381fc80f3 0x2e60b284308123 0x175c0a086390075) (w 0x2ee316829c8077 0xee0d3803b0781 0x10a05ec2050465 0x153421e40418082)) (q (w 0x9ec363808e8087 0x23e29c85e709b6 0x2fe3cc840905d1 0xec421e80b10545) (w 0xc4405f40b189ce 0x16941b640bf8002 0x10a060c49909b2 0x142ae8135003e))))) (q (q (q (q (w 0xc5c23040058006 0x30e2e188528087 0xaac16180bb0c19 0x14b4422852e8177) (w 0x3c40d682b2818b 0x3260cf81fc818f 0xd940b9882f0989 0x35e0bd83188197)) (q (w 0x26a06cc15101ed 0xb0c017409b81ce 0xaa017c1930772 0x75c31380b70e82) (w 0x88a015c219046e 0x7a06fc00101be 0x5dc03e401f8aba 0x3a6000844a80fb))) (q (q (w 0x2a2076c4f1029d 0xf7c05c40a9810a 0x3c625181aa8173 0x1a8a02ac18100a9) (w 0x3ce35486ab0b02 0xe8c27084dd04f1 0x1a9a07ac1930b3e 0xd5c20140f98002)) (q (w 0xae405f831281fb 0x3fe2b283210fda 0x39c08b80370225 0x3440db40198032) (w 0x125c26f87aa806f 0x1b2c3a0847501ee 0x196207bc1a709ea 0x13c43a086e10182)))) (q (q (q (w 0xfec0cf83068203 0x1d04370823d0d32 0xf40ae41078932 0x16a40e0410b876e) (w 0x44e23d87c8821f 0x8a407587e108a9 0xab40a9807081d7 0x43e320810e8233)) (q (w 0xaec0e482770189 0x14c41458696818b 0xec208ec3d107ba 0x1544273848b0272) (w 0x123c189411f8a9e 0x20e1ab80828247 0x3ea013c0270d45 0xbc207dc4110ab2))) (q (q (w 0xb4407b412585aa 0x3de1d983b709ce 0x154c13281fb036d 0x33407b41298082) (w 0x1e406940f784ae 0x13b409440798ab2 0xcc4041882281a7 0x7c406983b68107)) (q (w 0x1ae407d40d381ce 0x39c02640fb83a2 0x4a613e8730809b 0xf601e840b05d1) (w 0x4ae34b81650d35 0x204038841f0cbd 0x1c60bb80ef06ea 0x1c62040c19301b5)))))) (q (q (q (q (q (w 0x23a06dc7d70552 0x186423e85830dc2 0xd5c21a84c10c4a 0x126427883bb0802) (w 0xe420c8122811f 0x6201cc3290dba 0x8ea00cc0e704d6 0x138422641238ca2)) (q (w 0x2fa097c1930d82 0x4ce1be8565059e 0xfe01f85650baa 0x10f419f80b101d1) (w 0x7e2ae801f0822 0xd04114811910f1 0x1f400781b70012 0x5dc18980730616))) (q (q (w 0x3bc1d0838700e2 0x3aa007c4790002 0x7a003c001000e 0x31c0f1401f8002) (w 0x139c27685910082 0x10f41d983b70a9a 0x1584000841301de 0xdc40994041898e)) (q (w 0x1574208801f087a 0x1c62c08136803f 0x1f635283db0d55 0xbac09b407180e2) (w 0x1a2431b80ca8163 0x18d422e40c78d52 0x11f424981eb055a 0x3bc039837b0666)))) (q (q (q (w 0xca039c449078e 0x17ec2f180cf0322 0xce34d8169011e 0x1a7c09782bf00e6) (w 0x2cc1dd821d018e 0x1aa4351849909e2 0x472039c0010d4e 0x71c01684e70926)) (q (w 0x3bc09083b70766 0xcc1ee8697079e 0xf4410e80c70d3e 0x2cc1dd83d907a6) (w 0xf7434b849909e2 0x2c403986a90d46 0x4353868f07a2 0xf7434b83d907a6))) (q (q (w 0x169c006402d8d4a 0x1c401640338026 0x2cc091402d80fa 0xa5423e827b0326) (w 0x435686a70dba 0xb403e868f07a2 0xed402b8326805b 0x1e740e2849d0012)) (q (w 0x62431a885305a2 0xc4c21e844503ca 0x2cc09b81670a9a 0x1a9c347801f0d5a) (w 0x131c37386a90002 0x1aac0b787890082 0x2cc3054041884a 0x1b9c02080630d12))))) (q (q (q (q (w 0x1aa434784250d56 0x15e1f286968083 0x162431b847f0611 0x1ab400086a70932) (w 0x1aa402080b3003e 0xfec07640638d1e 0x10402b813700c6 0x435686a70d52)) (q (w 0x15e1e8802d003e 0xb402b8103026d 0x15e2028210805b 0x18e35283dd0d2d) (w 0x192c073826b020d 0x126402b84c50d3e 0x3e435486ad09e2 0x11f4009869e80e3))) (q (q (w 0x3e427786dd04d6 0x18dc1b280708027 0x1aa430481810d12 0x18dc32a84c480e3) (w 0xd7c3b280550f2e 0x11435480df0d46 0xfec08740558222 0x1643a980dd0c6e)) (q (w 0xe7c088804500aa 0x12641e880a5073a 0x6434f81a70d52 0x1a6c10e80e301f2) (w 0x1c400c869f00ae 0x3e435480130d5a 0xcc34f401387a2 0x157c35684a10067)))) (q (q (q (w 0x18c03e80130072 0xb407c83d10d4a 0x1b9c2d680328027 0x109407c83e50d56) (w 0x1a5c1e8801f0d5a 0xb8425f803c8067 0x1a6c20986b50836 0x126401d829b054e)) (q (w 0xfc00c86a90d3e 0x7c35680330e76 0x407c8013084a 0xc6a009c3d1005a) (w 0xb639186fd0eb2 0xce059845b0c36 0xe637186cd0625 0x12640d384630639))) (q (q (w 0x116024842e807f 0x34a024c5b50635 0x108415b86df09ce 0x144104803e80ab) (w 0x10cc1ff83d6807f 0xd9410780fd017a 0xe3a028c16b0412 0x1aaa02cc2bf03b6)) (q (w 0x11ec3794027804e 0x7fc0a580c480c7 0x1e40d481d101f6 0x403140718a1e) (w 0xfec1dc804480c7 0x1a24071817b0216 0xec01f869b0536 0xd7c135869f00ae))))))) (q (q (q (q (q (q (w 0x1ce00086a70932 0x5ec1db80d70079 0xa6c34483fb01c6 0xec01f80450d36) (w 0x1a9c24c835f00ae 0x1a6c05281f2807b 0x10dc202815702c2 0x1864092842f06a6)) (q (w 0x39c08385eb0c0e 0x1cc1dc803d0d3e 0x435686a709e2 0x60400c403d86be) (w 0xf601e86a4807f 0x38c209817d0215 0xec14d82a70d36 0x185400c40458d4e))) (q (q (w 0x140c290828102be 0x16b408386ab0cd2 0x11434f80e704d6 0x4353849909e2) (w 0x4c09b803d0d5a 0x141c35540198d52 0xf600086a700c6 0x1a7c13584ef004d)) (q (w 0x3ea013c6a5007a 0x65a01ec079021a 0x1bdc05540458822 0x1a7c02283c10502) (w 0xa6c01e86ab0d4e 0x157408f84fb0942 0x9e00080270822 0x1aa201ec0010225)))) (q (q (q (w 0x1a8c09b8019004e 0x19408086688033 0x222a013c5030892 0x87407c40458092) (w 0x85402240498166 0x126024868e808b 0x200c06081a30c8d 0x18d433d84830592)) (q (w 0xeec01680f5025e 0x2cc07c849909e2 0x4b202bc6ad0d52 0x1a3a031c19308fe) (w 0x16417e405780ae 0x3bc0c4839100ba 0xe409f81490012 0x2cc2a6879d0726))) (q (q (w 0x1b41f983ef0c3e 0x1a7c3528041013e 0x15c35586e701f2 0x1aa405980628073) (w 0x1a3c01c86ad0a06 0xe600c80130092 0x20a020c78909dd 0x5a401685950c36)) (q (w 0x92c43780b30776 0x14d428d85550082 0x10635482450d52 0x157400581350131) (w 0x1043528003003e 0x6400980390d1e 0x8c411785ce8017 0x9c03285b108fe))))) (q (q (q (q (w 0x9e35486ad01f2 0xa9c052835d0d35 0x55401d80450c6e 0x18fa01cc6a90932) (w 0x36a01dc6890c6e 0x18e4284850b0cfe 0xbf416888530186 0x101407e843306a2)) (q (w 0xec03080e10d36 0xe3c011835b057e 0x41c30c86270c96 0x126427885ad0d4a) (w 0x58407384490d52 0xe434f826b03b2 0x1aaa011c0f90d5a 0x19e2011c023004e))) (q (q (w 0x1a7c10e8127016e 0x1aac27d850f04d6 0x1a22013c0f90dd2 0x14940af80510302) (w 0x199430d864d0252 0x18b4338847f0326 0x203434d86a50ad2 0x1a7c135805503b2)) (q (w 0x3e401180270a0e 0x6400580010d52 0x5cc344400b8026 0xb434f8595001e) (w 0xcc34b869b015e 0x4c05983bb0236 0x3cc35680010d4e 0x4dc175800b0972)))) (q (q (q (w 0x6608186a4801f 0x1a3c0058137001e 0x3e0058137004a 0x1a8c000802b0d4d) (w 0x2940bd81f28047 0x64c01780bb0d12 0x1a9c35180230d3e 0x15d412840238002)) (q (w 0x13c410a81a7054e 0x1a5a013c0010d4e 0x1a242e380a50472 0xbc28180bb0772) (w 0x9ac44886ab0326 0x1014013869f01ce 0x1a9c35680230d36 0x1a7a011c0010d46))) (q (q (w 0x1a942b2802b0942 0x435186a70d5a 0xfc34f40238046 0x18d405a80310d2e) (w 0x20434480bb0c62 0xee401781930432 0xae00086a30d4e 0x15d427a80f70c4d)) (q (w 0x1a9434f82190822 0x128401586a30d4e 0x8e00080230ab6 0x22431d844f0e01) (w 0x6fc00a85bd010e 0x6f40eb827d0b82 0xc4c18a8193001a 0x74c34d80170836)))))) (q (q (q (q (q (w 0x85401381a7066a 0x1ab428180010d4e 0x8c17584b901e6 0x5623c87c8801b) (w 0x8c00a800d0d3d 0x8c01280230032 0x2e009800b001e 0x1a5a006c64d041d)) (q (w 0xdec1a7400f82c6 0x5636582548027 0x2438d80e50769 0x93404b8008802f) (w 0x66005804f0302 0x38c344805b022d 0x58434b812b02e2 0x1a240b5869a8047))) (q (q (w 0x8c027801904ba 0x2c0b087b901be 0x9e005807a8047 0x19a015c00b00fd) (w 0x2c045402d8016 0xc60058092805f 0x56a019c00b00d1 0x2c04a40398016)) (q (w 0x106005808c807f 0x82022c00b0db5 0x2c04e40218016 0x14600585da8093) (w 0x28a02ac00b0141 0x2c05340578016 0x12e005804a80b3 0x17a02ec00b0151)))) (q (q (q (w 0x2c00d405f8016 0xa600580288037 0x1ba031c00b0109 0x2c01a40678016) (w 0x1a600587b8806b 0x1da027c00b009d 0x2c04d406d8016 0x2e005804c80df)) (q (w 0x1352026c06902dd 0x10c00a407389e6 0xdc02c40158e82 0xde031806f058e) (w 0x18c02b805d076d 0x15e03a86748087 0x1a3a02ec0e30af5 0x1d603480638082))) (q (q (w 0x33416880d9049d 0x1de0d383b30762 0x1d427e84790d51 0xc43ab819c80f3) (w 0x122018c02b029a 0x1e4351404981ce 0x13c0ba825c80f3 0x1f41a4868880f7)) (q (w 0x12434d869f0046 0x157c00c86ab00f6 0x11406f804f08f6 0xbac00085350072) (w 0x6603a807900c6 0x1a2434d805b00b9 0x17b430d86490172 0x1a5c16183b90052))))) (q (q (q (q (w 0x37c23d855f0d56 0xbac0008039008a 0x1e403a801900c6 0x69c2db40198d4a) (w 0x192c0bd803a8047 0x1f9c04887410d36 0x3e425c8499034e 0xe4034847b00be)) (q (w 0xa625c80010d1e 0x16414d83fb0191 0x1a7c073800b006e 0x12e4000803908f6) (w 0x1a3c00c8029050e 0xfc01880ac8077 0x1bc02485670086 0x11401780e70016))) (q (q (w 0xa1c01d86910d42 0x12e400085350052 0x6635280410032 0x64347806d0d51) (w 0x8601086aa8053 0xbbc270833700ad 0x1bf436587cb00e6 0x6942ca85930b32)) (q (w 0x16dc08280230aee 0x1a6c16180d500a6 0x8e01486a3077a 0x4c43f6801d0625) (w 0x1594014802302c2 0x7600c8103017e 0x8e00c81030045 0x74011800f0d35)))) (q (q (q (w 0xf942ab400f8052 0x5fc34586a3079a 0x51420980ff02c2 0xa400c8103001e) (w 0x15434f400f8042 0x1aa400780190aca 0x1a6c37f8688801f 0x17642d9856b080e)) (q (w 0x1f9c0d3854d0c7a 0x1a7c353868f08f6 0x402684c709f2 0x12e421286ab0dca) (w 0x5ba00ec019001e 0x6400e86ab00ce 0xf9c19c81e6803b 0x19443a80510c96))) (q (q (w 0x1f1c2f083c30e82 0x1f9c0788047053e 0x126421481a701da 0x1a7c00084f30d4e) (w 0x6423f8503084a 0x2200cc01d001e 0x18cc068827b0066 0x3b423d804707f6)) (q (w 0x3e427e84f10932 0x12e40008067000e 0x7400c800f08fe 0xa6c03b40078d5a) (w 0xda004c5510dae 0xf4073800b0a92 0x34344400b808a 0x13c0c0801b0c6e))))))))) (q (q (q (q (w 0x36354847f00d2 0x12c31a81ed0371 0xeda007c4f50036 0xac01381090e36) (w 0x71400b400f801e 0x454276802d075e 0xa3a00cc0610096 0xe4417e82bf03b6)) (q (w 0xac01380170e36 0x4c0308019014a 0x108420c85050316 0x11ec02f800d001e) (w 0x1aac2ad807d0d52 0x1a401c804509de 0x1a9c00380410d1e 0x2a006c6a50002))) (q (q (w 0x1a7c03180450ab6 0x2e00386a5001a 0x1a8c2dd82830d2d 0x7c1e88025095e) (w 0x5430380350d1e 0x15742248009092e 0x1a7c0d384f50822 0x1a9c003880d00ce)) (q (w 0x2282006c00b0002 0x4403583fd09ce 0x101c00280030d12 0x34354807108f6) (w 0x2424b80150b52 0x1a7c22484f5034e 0xe2c03386a70d1e 0xd42ae880d0822)))) (w 0x80070016 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h20 h28 h32 h50 h52 h64 h96 h106 h107 h108 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u42 := (R (R (R Z4068 u32 32) u96 96) u106 106)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have good : Claims4 f s2751149 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1171 85),Z2390,Z3689⟩,⟨Z335,Z1519,(R u50 Z2765 50),Z3885⟩,⟨(R Z588 u28 28),(R Z1869 u108 108),Z3105,(R Z588 u28 28)⟩,⟨Z814,Z2053,Z3337,Z814⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R u107 Z2427 107),Z3762⟩,⟨(R u65 Z449 65),Z1569,Z2823,Z4058⟩,⟨Z647,(R u101 Z1933 101),(R (R Z3181 u58 58) u64 64),Z647⟩,⟨(R u20 Z941 20),(R (R u42 Z2138 42) u58 58),Z3454,(R u20 Z941 20)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1336 u122 122),(R Z2484 u108 108),Z3816⟩,⟨Z497,(R u42 Z1723 42),(R (R Z2880 u52 52) u64 64),Z497⟩,⟨Z722,(R u101 Z1986 101),(R Z3236 u64 64),Z722⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2276,Z3545,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨Z185,(R Z1391 u123 123),(R Z2619 u52 52),Z3854⟩,⟨Z544,(R u107 Z1800 107),(R u57 Z2928 57),Z544⟩,⟨Z777,Z2029,(R u124 Z3302 124),Z777⟩,⟨(R u85 Z1110 85),(R u42 Z2346 42),Z3613,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u20 Z1201 20),(R Z2408 u43 43),Z3708⟩,⟨Z372,Z1533,(R u50 Z2770 50),(R (R Z3903 u32 32) u96 96)⟩,⟨Z592,(R u37 Z1879 37),(R u57 Z3117 57),Z592⟩,⟨(R Z824 u96 96),Z2060,Z3380,(R Z824 u96 96)⟩⟩,⟨⟨Z88,(R u121 Z1277 121),Z2439,Z3776⟩,⟨(R u42 Z469 42),Z1573,(R Z2830 u53 53),(R (R Z4075 u32 32) u96 96)⟩,⟨(R Z670 u69 69),(R u101 Z1937 101),Z3199,(R Z670 u69 69)⟩,⟨(R u20 Z946 20),(R (R u42 Z2143 42) u58 58),Z3508,(R u20 Z946 20)⟩⟩,⟨⟨(R u20 Z151 20),(R Z1340 u122 122),(R u57 (R u50 Z2490 50) 57),Z3825⟩,⟨(R Z508 u106 106),(R u50 (R u42 Z1732 42) 50),Z2893,(R Z508 u106 106)⟩,⟨Z751,(R u101 Z1997 101),Z3247,Z751⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3566,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z193 u84 84),(R u124 Z1424 124),(R Z2641 u123 123),Z3873⟩,⟨(R u107 Z551 107),(R Z1814 u97 97),(R u121 Z2941 121),(R u107 Z551 107)⟩,⟨Z784,Z2035,Z3317,Z784⟩,⟨(R u21 Z1130 21),Z2358,Z3651,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1230 u84 84) u96 96),(R u107 Z2414 107),Z3715⟩,⟨Z402,Z1545,Z2794,Z3933⟩,⟨(R Z613 u108 108),(R u101 Z1895 101),(R u121 Z3137 121),(R Z613 u108 108)⟩,⟨(R u20 Z897 20),Z2064,Z3427,(R u20 Z897 20)⟩⟩,⟨⟨(R u1 Z103 1),Z1294,(R Z2458 u64 64),Z3783⟩,⟨(R u42 Z474 42),Z1595,Z2841,Z4150⟩,⟨Z700,(R u101 Z1941 101),(R Z3209 u122 122),Z700⟩,⟨Z981,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3514,Z981⟩⟩,⟨⟨(R u20 Z160 20),(R Z1363 u28 28),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3829⟩,⟨Z515,Z1765,(R u57 Z2920 57),Z515⟩,⟨Z766,Z2011,(R Z3262 u123 123),Z766⟩,⟨(R u21 Z1078 21),Z2329,Z3572,(R u21 Z1078 21)⟩⟩,⟨⟨Z287,(R u21 Z1449 21),(R Z2646 u123 123),Z3877⟩,⟨(R u107 Z558 107),(R Z1843 u52 52),(R u57 Z3010 57),(R u107 Z558 107)⟩,⟨Z792,Z2045,Z3322,Z792⟩,⟨(R u85 Z1156 85),Z2370,Z3656,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1245 57),(R u107 Z2420 107),Z3758⟩,⟨(R u65 Z434 65),(R Z1550 u96 96),Z2811,Z3957⟩,⟨(R Z617 u108 108),(R u37 Z1907 37),(R Z3155 u117 117),(R Z617 u108 108)⟩,⟨Z926,(R u121 (R u107 Z2106 107) 121),Z3436,Z926⟩⟩,⟨⟨(R u65 Z118 65),(R Z1313 u58 58),Z2469,Z3789⟩,⟨Z486,Z1599,Z2859,Z486⟩,⟨Z718,(R u37 Z1960 37),(R Z3232 u64 64),Z718⟩,⟨(R u20 Z990 20),(R u42 Z2234 42),Z3521,(R u20 Z990 20)⟩⟩,⟨⟨Z176,Z1373,Z2594,Z3833⟩,⟨Z529,(R (R Z1791 u33 33) u43 43),(R u57 Z2924 57),Z529⟩,⟨Z773,Z2022,Z3293,Z773⟩,⟨(R u85 Z1103 85),(R u42 Z2340 42),Z3579,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1481 85),(R u124 Z2690 124),Z3881⟩,⟨Z567,Z1854,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z567⟩,⟨Z807,Z2049,Z3328,Z807⟩,⟨(R u85 Z1167 85),(R Z2380 u106 106),Z3663,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,Z2391,Z3694⟩,⟨(R Z352 u69 69),Z1520,(R u50 Z2766 50),Z3886⟩,⟨(R Z589 u28 28),(R Z1870 u108 108),(R u57 Z3106 57),(R Z589 u28 28)⟩,⟨Z816,Z2054,Z3339,Z816⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),Z2432,Z3763⟩,⟨Z455,Z1570,Z2824,(R (R Z4067 u32 32) u96 96)⟩,⟨Z648,(R u101 Z1934 101),(R Z3183 u58 58),Z648⟩,⟨(R u20 Z943 20),(R (R u42 Z2140 42) u58 58),Z3458,(R u20 Z943 20)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1337 u122 122),(R Z2486 u108 108),Z3817⟩,⟨Z499,(R u50 (R u42 Z1726 42) 50),(R (R Z2881 u52 52) u64 64),Z499⟩,⟨Z723,(R u101 Z1987 101),Z3237,Z723⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z2278 37),Z3546,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R Z188 u84 84),(R Z1392 u123 123),Z2630,Z3861⟩,⟨(R u107 Z545 107),Z1801,(R (R u57 Z2929 57) u58 58),(R u107 Z545 107)⟩,⟨Z778,Z2030,Z3304,Z778⟩,⟨(R u85 Z1111 85),(R u42 Z2347 42),Z3620,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z1206 u32 32),(R u107 Z2409 107),Z3710⟩,⟨Z378,Z1536,(R u50 Z2771 50),Z3906⟩,⟨Z594,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3118 57),Z594⟩,⟨(R Z827 u96 96),Z2061,Z3385,(R Z827 u96 96)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1282 u81 81),Z2444,Z3778⟩,⟨Z471,(R Z1577 u32 32),Z2837,(R (R Z4077 u32 32) u96 96)⟩,⟨Z671,(R u101 Z1938 101),(R Z3205 u122 122),Z671⟩,⟨Z954,(R u107 Z2207 107),Z3509,Z954⟩⟩,⟨⟨(R u20 Z155 20),Z1341,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3826⟩,⟨(R Z511 u106 106),Z1751,Z2906,(R Z511 u106 106)⟩,⟨Z756,(R u101 Z1998 101),(R Z3258 u123 123),Z756⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3568,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u124 Z1430 124),(R Z2642 u123 123),Z3874⟩,⟨(R u107 Z554 107),Z1818,(R u121 Z2942 121),(R u107 Z554 107)⟩,⟨Z786,Z2042,Z3318,Z786⟩,⟨(R u21 Z1131 21),Z2359,Z3652,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,(R u107 Z2415 107),Z3733⟩,⟨Z403,Z1546,Z2799,Z3940⟩,⟨(R Z614 u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3138 121),(R Z614 u108 108)⟩,⟨(R u50 (R u20 Z898 20) 50),(R u57 (R u42 Z2070 42) 57),Z3432,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1310 u28 28) u58 58),(R Z2459 u64 64),Z3784⟩,⟨(R u42 Z475 42),Z1596,Z2849,Z4152⟩,⟨Z709,Z1957,(R Z3210 u122 122),Z709⟩,⟨Z982,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3515,Z982⟩⟩,⟨⟨(R u20 Z161 20),(R Z1364 u28 28),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3830⟩,⟨Z517,Z1771,(R u57 Z2921 57),Z517⟩,⟨Z770,Z2016,(R Z3263 u123 123),Z770⟩,⟨(R u21 Z1080 21),(R u42 Z2330 42),Z3574,(R u21 Z1080 21)⟩⟩,⟨⟨Z288,(R u21 Z1452 21),(R u124 Z2678 124),Z3878⟩,⟨Z559,(R Z1844 u52 52),(R u57 Z3012 57),Z559⟩,⟨Z795,Z2046,Z3323,Z795⟩,⟨(R u85 Z1158 85),Z2371,Z3658,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1248 57),(R u107 Z2421 107),Z3759⟩,⟨(R u65 Z440 65),Z1553,Z2813,(R (R Z3966 u32 32) u96 96)⟩,⟨Z625,(R u37 Z1908 37),Z3158,Z625⟩,⟨(R (R (R Z931 u81 81) u84 84) u114 114),(R u42 Z2124 42),Z3437,(R (R (R Z931 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1314 u28 28) u58 58),Z2471,Z3791⟩,⟨Z488,(R Z1600 u96 96),Z2863,Z488⟩,⟨Z719,(R u37 Z1962 37),(R Z3233 u64 64),Z719⟩,⟨(R u20 Z995 20),(R u42 Z2236 42),Z3522,(R u20 Z995 20)⟩⟩,⟨⟨Z178,Z1375,(R Z2615 u52 52),Z3839⟩,⟨(R Z534 u43 43),(R u107 Z1796 107),(R u57 Z2925 57),(R Z534 u43 43)⟩,⟨Z774,Z2025,(R u124 Z3295 124),Z774⟩,⟨(R u85 Z1107 85),(R u42 Z2341 42),Z3598,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1500,(R (R Z2696 u84 84) u114 114),Z3882⟩,⟨Z570,(R Z1865 u108 108),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z570⟩,⟨Z808,Z2050,Z3331,Z808⟩,⟨(R u85 Z1168 85),Z2382,Z3665,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u20 Z1189 20),Z2392,Z3696⟩,⟨Z353,(R Z1521 u32 32),Z2767,Z3896⟩,⟨(R Z590 u28 28),(R u37 Z1873 37),(R u57 Z3111 57),(R Z590 u28 28)⟩,⟨Z818,Z2055,Z3341,Z818⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2435,Z3764⟩,⟨Z459,Z1571,Z2826,(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z665 u69 69),(R u101 Z1935 101),(R (R Z3184 u58 58) u64 64),(R Z665 u69 69)⟩,⟨(R u20 Z944 20),(R (R u42 Z2141 42) u58 58),Z3460,(R u20 Z944 20)⟩⟩,⟨⟨Z141,(R Z1338 u122 122),(R Z2487 u108 108),Z3823⟩,⟨Z502,(R u42 Z1727 42),(R (R Z2884 u52 52) u64 64),Z502⟩,⟨Z724,(R u101 Z1995 101),Z3240,Z724⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2291 37),Z3563,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z191 u84 84),(R Z1393 u123 123),Z2636,Z3866⟩,⟨(R u107 Z547 107),(R u107 Z1808 107),(R u121 Z2939 121),(R u107 Z547 107)⟩,⟨Z781,Z2031,(R u124 Z3307 124),Z781⟩,⟨(R u85 Z1112 85),(R u42 Z2348 42),Z3644,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1218,Z2411,Z3712⟩,⟨Z379,Z1543,(R Z2777 u53 53),Z3914⟩,⟨Z597,(R u101 Z1889 101),(R u57 Z3124 57),Z597⟩,⟨Z883,Z2062,Z3388,Z883⟩⟩,⟨⟨(R u1 Z100 1),Z1288,Z2450,Z3780⟩,⟨(R u42 Z472 42),Z1591,Z2838,(R (R Z4078 u32 32) u96 96)⟩,⟨Z693,(R u101 Z1939 101),(R Z3206 u122 122),Z693⟩,⟨Z979,(R u107 Z2211 107),Z3510,Z979⟩⟩,⟨⟨(R u20 Z158 20),Z1358,(R u50 Z2548 50),Z3827⟩,⟨Z512,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2908,Z512⟩,⟨Z760,(R u101 Z2000 101),(R Z3259 u123 123),Z760⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2317 101),Z3569,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z272 u5 5),(R u124 Z1436 124),(R Z2644 u123 123),Z3875⟩,⟨(R u107 Z556 107),(R Z1839 u52 52),(R u121 Z2944 121),(R u107 Z556 107)⟩,⟨Z788,Z2043,Z3319,Z788⟩,⟨(R u21 Z1133 21),Z2365,Z3653,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1239 57),Z2416,Z3752⟩,⟨Z405,(R Z1547 u96 96),(R (R Z2802 u114 114) u117 117),Z3944⟩,⟨(R Z615 u108 108),Z1905,(R u121 Z3143 121),(R Z615 u108 108)⟩,⟨(R u50 (R u20 Z899 20) 50),(R u57 (R u42 Z2074 42) 57),Z3433,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1311 u28 28) u58 58),(R Z2460 u64 64),Z3786⟩,⟨(R u42 Z478 42),Z1597,(R Z2855 u117 117),Z4163⟩,⟨Z710,Z1958,Z3211,Z710⟩,⟨(R (R Z983 u81 81) u84 84),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3517,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨Z172,(R Z1365 u28 28),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3831⟩,⟨Z518,Z1775,(R u57 Z2922 57),Z518⟩,⟨Z771,Z2017,(R u124 Z3291 124),Z771⟩,⟨(R u21 Z1083 21),(R u42 Z2335 42),Z3575,(R u21 Z1083 21)⟩⟩,⟨⟨Z291,(R u21 Z1456 21),Z2679,Z3879⟩,⟨Z565,Z1847,(R u57 Z3014 57),Z565⟩,⟨Z804,Z2047,Z3325,Z804⟩,⟨(R u85 Z1159 85),Z2375,Z3660,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1251 57),(R u107 Z2425 107),Z3760⟩,⟨(R u65 Z441 65),Z1565,Z2814,(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z639 u5 5),(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),(R Z639 u5 5)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u42 Z2130 42),Z3439,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z127 65),Z1315,(R Z2482 u108 108),Z3792⟩,⟨Z491,(R Z1603 u96 96),Z2869,Z491⟩,⟨Z720,(R u37 Z1970 37),(R Z3234 u64 64),Z720⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u42 Z2238 42),Z3524,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨Z180,(R Z1389 u123 123),(R Z2616 u52 52),Z3840⟩,⟨Z539,Z1797,(R u57 Z2926 57),Z539⟩,⟨Z775,Z2026,(R u124 Z3296 124),Z775⟩,⟨(R u85 Z1108 85),(R u42 Z2342 42),Z3604,(R u85 Z1108 85)⟩⟩,⟨⟨Z331,Z1507,Z2753,Z3883⟩,⟨Z576,(R Z1866 u108 108),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z576⟩,⟨Z810,Z2051,Z3333,Z810⟩,⟨(R u85 Z1169 85),Z2385,Z3668,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u20 Z1195 20),Z2406,Z3707⟩,⟨Z370,Z1532,Z2768,Z3897⟩,⟨(R Z591 u28 28),(R u37 Z1875 37),(R u57 Z3112 57),(R Z591 u28 28)⟩,⟨Z821,Z2056,Z3375,Z821⟩⟩,⟨⟨Z87,(R u121 Z1274 121),Z2437,Z3775⟩,⟨(R u42 Z463 42),Z1572,(R Z2829 u53 53),(R (R Z4072 u32 32) u96 96)⟩,⟨(R Z669 u69 69),(R u101 Z1936 101),Z3188,(R Z669 u69 69)⟩,⟨(R u20 Z945 20),(R (R u42 Z2142 42) u58 58),Z3467,(R u20 Z945 20)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1339 u122 122),Z2488,Z3824⟩,⟨(R Z507 u106 106),(R u50 (R u42 Z1729 42) 50),(R (R Z2885 u52 52) u64 64),(R Z507 u106 106)⟩,⟨Z749,(R u101 Z1996 101),Z3241,Z749⟩,⟨(R u85 Z1060 85),Z2299,Z3564,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z192 u84 84),Z1423,Z2639,Z3868⟩,⟨(R u107 Z548 107),(R u107 Z1811 107),(R u121 Z2940 121),(R u107 Z548 107)⟩,⟨Z782,Z2034,(R Z3314 u96 96),Z782⟩,⟨Z1129,Z2349,Z3645,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1224,(R u107 Z2413 107),Z3713⟩,⟨Z401,Z1544,Z2793,(R (R Z3925 u32 32) u96 96)⟩,⟨Z599,(R u101 Z1891 101),(R u121 Z3132 121),Z599⟩,⟨(R u50 (R u20 Z896 20) 50),Z2063,Z3399,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u1 Z102 1),Z1293,(R Z2456 u64 64),Z3782⟩,⟨Z473,Z1592,Z2840,Z4113⟩,⟨Z694,(R u101 Z1940 101),(R Z3207 u122 122),Z694⟩,⟨Z980,(R u107 Z2214 107),Z3512,Z980⟩⟩,⟨⟨Z159,(R Z1362 u28 28),(R u50 Z2560 50),Z3828⟩,⟨Z513,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z2919 57),Z513⟩,⟨Z762,Z2009,(R Z3260 u123 123),Z762⟩,⟨(R u21 Z1077 21),Z2325,Z3570,(R u21 Z1077 21)⟩⟩,⟨⟨Z284,(R (R Z1441 u84 84) u96 96),(R Z2645 u123 123),Z3876⟩,⟨(R u107 Z557 107),(R Z1842 u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u107 Z557 107)⟩,⟨Z790,Z2044,Z3321,Z790⟩,⟨(R u21 Z1144 21),Z2369,Z3654,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1242 57),Z2418,Z3756⟩,⟨(R u1 Z408 1),(R Z1548 u96 96),Z2806,(R (R Z3946 u32 32) u96 96)⟩,⟨(R Z616 u108 108),(R u37 Z1906 37),(R u121 Z3144 121),(R Z616 u108 108)⟩,⟨(R u50 Z901 50),(R u121 (R u107 Z2102 107) 121),Z3434,(R u50 Z901 50)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1312 u28 28) u58 58),(R Z2461 u64 64),Z3787⟩,⟨(R u42 Z479 42),Z1598,(R Z2856 u117 117),Z4164⟩,⟨Z711,(R u37 Z1959 37),Z3231,Z711⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3519,(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨Z174,(R Z1366 u28 28),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3832⟩,⟨Z520,(R (R Z1787 u33 33) u43 43),(R u57 Z2923 57),Z520⟩,⟨Z772,Z2019,Z3292,Z772⟩,⟨(R u21 Z1085 21),(R u42 Z2336 42),Z3577,(R u21 Z1085 21)⟩⟩,⟨⟨Z293,(R u85 Z1475 85),(R u124 Z2681 124),Z3880⟩,⟨Z566,Z1850,(R u124 Z3096 124),Z566⟩,⟨Z805,Z2048,Z3327,Z805⟩,⟨(R u85 Z1166 85),(R Z2377 u106 106),Z3661,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1254 57),(R u107 Z2426 107),Z3761⟩,⟨(R u65 Z443 65),Z1566,Z2815,(R (R Z4050 u32 32) u96 96)⟩,⟨Z645,(R u101 Z1932 101),(R (R Z3180 u58 58) u64 64),Z645⟩,⟨Z936,(R u42 Z2135 42),Z3446,Z936⟩⟩,⟨⟨(R u65 Z128 65),Z1325,(R Z2483 u108 108),Z3810⟩,⟨Z496,Z1712,Z2875,Z496⟩,⟨Z721,(R u101 Z1985 101),(R Z3235 u64 64),Z721⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2241,Z3525,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨Z182,(R Z1390 u123 123),(R Z2618 u52 52),Z3841⟩,⟨(R u107 Z542 107),(R u107 Z1799 107),(R u57 Z2927 57),(R u107 Z542 107)⟩,⟨Z776,Z2028,(R u124 Z3301 124),Z776⟩,⟨(R u85 Z1109 85),Z2345,Z3610,(R u85 Z1109 85)⟩⟩,⟨⟨Z334,Z1518,(R u50 Z2764 50),Z3884⟩,⟨Z587,(R Z1868 u108 108),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z587⟩,⟨Z812,Z2052,Z3335,Z812⟩,⟨(R u85 Z1170 85),Z2386,Z3670,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
