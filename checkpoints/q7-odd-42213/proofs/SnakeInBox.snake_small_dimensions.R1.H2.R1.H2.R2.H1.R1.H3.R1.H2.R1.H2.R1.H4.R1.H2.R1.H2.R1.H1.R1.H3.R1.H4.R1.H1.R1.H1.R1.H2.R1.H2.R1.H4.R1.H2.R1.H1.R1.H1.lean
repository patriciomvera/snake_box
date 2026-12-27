import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2724502 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (lf 1053944579064430754) (lf 15637995717) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (lf 3959873587) (lf 15101206733) (lf 16577781943)) (node (node (lf 990895282853224588) (lf 15302418532) (lf 990895282853224588) (lf 990895282853224588)) (lf 68723839311901) (lf 14832853149) (lf 3293443)) (node (lf 125906229436549) (lf 9371810785588751548574) (lf 59930430971941) (lf 3342663))) (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 1794253) (lf 16040960233)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 1098979476296319140) (lf 1728659) (lf 68727732019293)) (node (node (lf 53330676293663) (lf 138552827412566) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472877) (lf 69825498701903) (lf 3522847)) (node (lf 96218610196615) (lf 141300197744801) (lf 1892455) (lf 3440987))) (node (node (node (lf 4765048839) (lf 139648446742556) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 15906513101) (lf 1007715)) (node (node (lf 1507464) (lf 125356405981236) (lf 1507464) (lf 1507464)) (lf 106115288719541) (lf 52232641372183) (lf 9335178535360133824700)) (node (node (lf 15100813469) (lf 139653412798566) (lf 15100813469) (lf 15100813469)) (lf 35738356211759) (lf 140202833862815) (lf 3457327)) (node (lf 10920940888539839889416) (lf 680003) (lf 57731273498665) (lf 3178861))) (node (node (node (lf 11342520455) (lf 139648580960286) (lf 11342520455) (lf 11342520455)) (lf 106114751783081) (lf 14027448463) (lf 2056403)) (node (node (lf 981886983818403986) (lf 139650191573046) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325083) (lf 14832853147) (lf 17249067261)) (node (lf 1351717) (lf 140200686117051) (lf 123710025212065) (lf 3162431)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 1007723) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 14027366537) (lf 69826438291503)) (node (node (lf 113811198828687) (lf 15436374118) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 14027432081) (lf 8523849851)) (node (node (lf 105014166282395) (lf 1925187) (lf 105014166282395) (lf 105014166282395)) (lf 68723570745373) (lf 139103322218701) (lf 3449251)) (node (lf 8412526037914533249156) (lf 1581121) (lf 107598382910851810972958756) (lf 3260747))) (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 1925327) (lf 17248936145)) (node (node (lf 29139004465157) (lf 125355600674856) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 16443482309) (lf 1711436586065559612)) (node (node (lf 53330676293649) (lf 15033262176) (lf 53330676293649) (lf 53330676293649)) (lf 139100905971869) (lf 69825364451359) (lf 3211559)) (node (lf 127004935774343) (lf 106115288670369) (lf 13208337187768711561254) (lf 3514795))) (node (node (node (lf 11208351879) (lf 98966650126366) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 15906611405) (lf 811059)) (node (node (lf 32437673631771) (lf 138550545711156) (lf 32437673631771) (lf 32437673631771)) (lf 12416639145) (lf 135254830145746) (lf 69826438225983)) (node (node (lf 15100813457) (lf 17047576702) (lf 15100813457) (lf 15100813457)) (lf 69823350956079) (lf 140202699579599) (lf 3391797)) (node (lf 92919941079177) (lf 1728707) (lf 15638257893) (lf 3211631))) (node (node (node (lf 1122437) (lf 12080930868) (lf 1122437) (lf 1122437)) (lf 106114751766697) (lf 16040845519) (lf 1728691)) (node (node (lf 51129505521685) (lf 123158187999296) (lf 51129505521685) (lf 51129505521685)) (lf 1548349) (lf 16846119067) (lf 17249067201)) (node (lf 55528894308389) (lf 106115691307167) (lf 1153045214564942032) (lf 3440961)) (node (lf 385059) (lf 14430101703) (lf 2056427) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 127556637982856) (lf 16040911055)) (node (node (lf 7674566190327676371080) (lf 1925283) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125476) (lf 15101206673) (lf 8523833403)) (node (node (lf 999903581619609754) (lf 16913031292) (lf 999903581619609754) (lf 999903581619609754)) (lf 139101174472891) (lf 14832738461) (lf 3178761)) (node (lf 56628003282983) (lf 1441187619047702576) (lf 130307766132933) (lf 3359063))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 1679437) (lf 17248886961)) (node (node (lf 30238650327047) (lf 138549740404776) (lf 30238650327047) (lf 30238650327047)) (lf 1396149973036613654) (lf 16376283332) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401697948) (lf 123710025195735) (lf 3457321)) (node (lf 6715398561535624495238) (lf 9445602264933595545776) (lf 9076870068535266394310) (lf 3457381))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 5436465223) (lf 2007267)) (node (node (lf 102815008792731) (lf 13087719478) (lf 102815008792731) (lf 102815008792731)) (lf 12953526441) (lf 794711) (lf 1720444884026638398)) (node (lf 303139) (lf 69823216705567) (lf 8265145767599913156766) (lf 3359031)) (node (lf 97318121808009) (lf 1679557) (lf 1908965) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (lf 12953460905) (lf 1712209) (lf 16980549813)) (node (node (lf 121506840682651) (lf 15772155968) (lf 121506840682651) (lf 121506840682651)) (lf 33539064504349) (lf 68725718605853) (lf 141304224555201)) (node (lf 88255274378863047984037892) (lf 140200551866551) (lf 1153045214564843680) (lf 3178821)) (node (lf 1417379) (lf 14430036103) (lf 13429720636300764741676) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 125353990062096) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 647235) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 17046986878) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447589) (lf 6107586579) (lf 16980598971)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 106115557138605) (lf 1826911) (lf 3277079)) (node (lf 56628540203047) (lf 106115691421857) (lf 8707908163813707907236) (lf 3490135))) (node (node (node (lf 1543577607) (lf 125354795368476) (lf 1543577607) (lf 1543577607)) (lf 91277957943850287122137102) (lf 7315497029) (lf 1071986469257216176)) (node (node (lf 12416458889) (lf 12080144436) (lf 12416458889) (lf 12416458889)) (lf 1107989974287311026) (lf 5839151175) (lf 9445872513900345131228)) (node (node (lf 106113677910161) (lf 139653278580836) (lf 106113677910161) (lf 106113677910161)) (lf 1564735) (lf 140202833862871) (lf 3244331)) (node (lf 1384489) (lf 9445602263833815416992) (lf 9076870068535266164902) (lf 3424615))) (node (node (node (lf 9731907719) (lf 126454441230366) (lf 9731907719) (lf 9731907719)) (lf 35737416605713) (lf 7449862223) (lf 2023651)) (node (node (lf 102815008776339) (lf 126456051843126) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665754) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 1351843) (lf 96111964126363120197550110) (lf 6510338081) (lf 3506487)) (node (lf 128105521225897) (lf 15369543813) (lf 1925227) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 1597603) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 1712335) (lf 17114783975)) (node (node (lf 121506840682637) (lf 14362894422) (lf 121506840682637) (lf 121506840682637)) (lf 35738221977629) (lf 15101305051) (lf 3187075)) (node (lf 99517145063557) (lf 140200551833759) (lf 15504023779) (lf 3342661)) (node (lf 1532079) (lf 127007486173319) (lf 15906676909) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 85771570872336) (lf 286727) (lf 286727)) (lf 1417261) (lf 13356277897) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 15301640227) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 1712333) (lf 16577650871)) (node (node (lf 1302559) (lf 15435874371) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 15101305037) (lf 3326211)) (node (lf 6641602578041397330052) (lf 9371810785588751483038) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 1925325) (lf 17248936173)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (lf 1098981675319574692) (lf 14698602707) (lf 68726792364093)) (node (node (lf 35736342732817) (lf 139652339056726) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472861) (lf 69825498701855) (lf 3178789)) (node (lf 127005338443943) (lf 106115557171377) (lf 61029942616103) (lf 3178845))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (lf 12819226791) (lf 14832738501) (lf 1007699)) (node (node (lf 12349341832) (lf 126455917625396) (lf 12349341832) (lf 12349341832)) (lf 12416639157) (lf 12617996332616565440534) (lf 9445872510601273245884)) (node (node (lf 123705863938193) (lf 16912449643) (lf 123705863938193) (lf 123705863938193)) (lf 35738356211743) (lf 140202699612375) (lf 3178801)) (node (lf 10920940892388331929608) (lf 811075) (lf 7047274537) (lf 3309933))) (node (node (node (lf 9731907717) (lf 11274616867) (lf 9731907717) (lf 9731907717)) (lf 11879702697) (lf 14966972615) (lf 2056371)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 12550824091) (lf 14967070931) (lf 141304359002337)) (node (lf 29140078370853) (lf 106115691372719) (lf 123710025113761) (lf 3211583)) (node (lf 8560118009301034123400) (lf 56630151012359) (lf 1941739) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 15637979273) (lf 13503516619794991923246)) (node (node (lf 927837190414786694) (lf 876579) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 1843409) (lf 8389615707)) (node (node (lf 122608365609119) (lf 1597547) (lf 122608365609119) (lf 122608365609119)) (lf 95509714830349899919622172) (lf 123709890863261) (lf 3514795)) (node (lf 8412526040113556504708) (lf 35738356162593) (lf 13134550210374361710628) (lf 3293515))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 3288719375) (lf 1794243) (lf 17248919785)) (node (node (lf 1243008891726479364) (lf 126455112319016) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1396149973036711974) (lf 134155184259268) (lf 14020088513050138345532)) (node (node (lf 10805829789) (lf 15772418144) (lf 10805829789) (lf 10805829789)) (lf 139100905906333) (lf 69825364418639) (lf 3309863)) (node (lf 100617059360903) (lf 141300197695665) (lf 13208364209916567142438) (lf 3375461))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 16040452239) (lf 14832738445) (lf 1666398938913718322)) (node (node (lf 50029859676187) (lf 139650057355316) (lf 50029859676187) (lf 50029859676187)) (lf 106115288703145) (lf 135254360342726) (lf 1720444884832075870)) (node (node (lf 15101075617) (lf 139654889193596) (lf 15101075617) (lf 15101075617)) (lf 69823350956063) (lf 122609976598687) (lf 3424565)) (node (lf 101716705222823) (lf 1859779) (lf 1908967) (lf 3244399))) (node (node (node (lf 11342585993) (lf 12214255651) (lf 11342585993) (lf 11342585993)) (lf 11879686313) (lf 14966972559) (lf 9224480056518695862450)) (node (node (lf 51131384602653) (lf 125357211287616) (lf 51131384602653) (lf 51131384602653)) (lf 35738222026805) (lf 9224371956933029675162) (lf 141304358772929)) (node (lf 55528088969221) (lf 140200686117039) (lf 1013431976714698912) (lf 3506497)) (node (lf 483363) (lf 15503843527) (lf 1941613) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 127557309087880) (lf 16040911023)) (node (node (lf 7674638247921714299016) (lf 16912449571) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125460) (lf 1728595) (lf 8255135803)) (node (node (lf 999903581619609742) (lf 17046683715) (lf 999903581619609742) (lf 999903581619609742)) (lf 103916399665309) (lf 16980353181) (lf 3178773)) (node (lf 30239321546759) (lf 1441187619047702560) (lf 130307766132901) (lf 3408215))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 5436448837) (lf 15638077617)) (node (node (lf 47832447049751) (lf 139649252048936) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091751) (lf 134155184259268) (lf 141304224522429)) (node (node (lf 10805829777) (lf 15301697636) (lf 10805829777) (lf 10805829777)) (lf 9298023808194401632412) (lf 140202833862875) (lf 3522857)) (node (lf 8486322024707362447522) (lf 9445602264933595545760) (lf 9076870068535266394278) (lf 3539301))) (node (node (node (lf 22541129293831) (lf 117658348077086) (lf 22541129293831) (lf 22541129293831)) (lf 26941189333009) (lf 7449747535) (lf 2007251)) (node (node (lf 120407194837147) (lf 117659958689846) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992488) (lf 23086235734) (lf 14093884496544365527102)) (node (lf 319523) (lf 34638307647519) (lf 9371954918371161129118) (lf 3408183)) (node (lf 101716168319113) (lf 15369609413) (lf 15638241449) (lf 3359091))) (node (node (node (lf 86321394720901) (lf 548899) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 53331750412305) (lf 2007269)) (node (node (lf 103914386186381) (lf 138551351017536) (lf 103914386186381) (lf 103914386186381)) (lf 68723570860085) (lf 68725987057693) (lf 17248821441)) (node (lf 99517413531813) (lf 140200551866527) (lf 1153045214430625952) (lf 3227973)) (node (lf 1532077) (lf 15503777927) (lf 13429788191944845393964) (lf 3441021)))) (node (node (node (node (lf 873787397950718084) (lf 126453501706256) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 12175328519692063703106) (lf 140203773452495)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 846777897163571364) (lf 12470404365078690807826) (lf 17114816731)) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (lf 106115557138589) (lf 69825498701915) (lf 3244315)) (node (lf 56628540137479) (lf 106115691389105) (lf 9003056068993060733092) (lf 3539287))) (node (node (node (lf 4764803079) (lf 126454307012636) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 7315628109) (lf 1153052362329948336)) (node (node (lf 12349341832) (lf 13087703092) (lf 12349341832) (lf 12349341832)) (lf 1107986675685277862) (lf 6376054807) (lf 9445872513900345131196)) (node (node (lf 123708011454623) (lf 15435915366) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 123710025162911) (lf 3260715)) (node (lf 26940786663461) (lf 1597507) (lf 9076870067985174806694) (lf 3457383))) (node (node (node (lf 9731907719) (lf 10604077086) (lf 9731907719) (lf 9731907719)) (lf 35737416572945) (lf 14027448519) (lf 2023635)) (node (node (lf 120407194820755) (lf 12214689846) (lf 120407194820755) (lf 120407194820755)) (lf 12819341499) (lf 104576584825608357357961242) (lf 9445881521099197104318)) (node (lf 1368227) (lf 96114251527134608856825886) (lf 6510321697) (lf 3522871)) (node (lf 6789194545579406164104) (lf 15369609413) (lf 893035) (lf 3375481))) (node (node (node (lf 918820095555379332) (lf 14362001443) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691421747) (lf 14027448465) (lf 17114783959)) (node (node (lf 121508719763613) (lf 15033172035) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311925) (lf 139103322218715) (lf 3227907)) (node (lf 125906229469349) (lf 140200551768223) (lf 8634112179769926238370) (lf 3162439)) (node (lf 1925295) (lf 127008023044231) (lf 16980484301) (lf 3408255))))) (node (node (node (node (node (lf 286739) (lf 86871082516496) (lf 286739) (lf 286739)) (lf 3288703013) (lf 15637995657) (lf 1957999)) (node (node (lf 96217938927759) (lf 15302156388) (lf 96217938927759) (lf 96217938927759)) (lf 12282405043) (lf 14027432081) (lf 3080296)) (node (node (lf 86441664369572614550798358) (lf 15436636262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810925) (lf 16980386013) (lf 3350935)) (node (lf 8412526040113757855906) (lf 9371810785588483047582) (lf 13134568226422340206660) (lf 3195211))) (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 1695939) (lf 16040960209)) (node (node (lf 115460667555987) (lf 117659019165736) (lf 115460667555987) (lf 115460667555987)) (lf 1098981675520925860) (lf 14430134419) (lf 1711436586065690716)) (node (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 103915996946589) (lf 69825364451415) (lf 3227941)) (node (lf 100616656707719) (lf 106115557105825) (lf 13208364209916567371846) (lf 3318163))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 15906480325) (lf 1007667)) (node (node (lf 12349341832) (lf 12080472116) (lf 12349341832) (lf 12349341832)) (lf 106115288719529) (lf 1108007568553951430) (lf 2089087)) (node (node (lf 123708011454621) (lf 16913358972) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 122610245099679) (lf 3211569)) (node (lf 10920940892388331913224) (lf 1614019) (lf 7047258153) (lf 3342701))) (node (node (node (lf 9731907717) (lf 11275624488) (lf 9731907717) (lf 9731907717)) (lf 12953460911) (lf 16040714439) (lf 1859795)) (node (node (lf 33537051025429) (lf 13087801408) (lf 33537051025429) (lf 33537051025429)) (lf 16845856923) (lf 14967070875) (lf 141304359002305)) (node (lf 55528357437477) (lf 106115691372703) (lf 123709890896033) (lf 3375425)) (node (lf 8560118009301034107016) (lf 56630687883271) (lf 1958123) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 98965710602256) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 127557309087940) (lf 13503584176538449985582)) (node (node (lf 927837191354310790) (lf 1925155) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282388627) (lf 15101206673) (lf 8389615675)) (node (node (lf 855771900802187406) (lf 1925315) (lf 855771900802187406) (lf 855771900802187406)) (lf 106115557187765) (lf 139103322218653) (lf 3547567)) (node (lf 1368103) (lf 35738221944865) (lf 13134568224772871192612) (lf 3342667))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 1925339) (lf 15906709681)) (node (node (lf 30238650327059) (lf 11275165736) (lf 30238650327059) (lf 30238650327059)) (lf 1396149973036711958) (lf 14765670596) (lf 1711436585126035516)) (node (node (lf 88521357631633) (lf 138553498501216) (lf 88521357631633) (lf 88521357631633)) (lf 7084401006900703232156) (lf 69825364418591) (lf 3375401)) (node (lf 127005875364007) (lf 141300197695649) (lf 131407277777063) (lf 3391845))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 8707854109071898083468) (lf 2023669)) (node (node (lf 10404369013426366930962) (lf 105565330604086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12953526453) (lf 135254830145734) (lf 1720444884832075838)) (node (lf 8265006124671624773776) (lf 34638576148511) (lf 140202699579551) (lf 3473717)) (node (lf 97318121824393) (lf 1613893) (lf 15638257833) (lf 3285391))) (node (node (node (lf 1187977) (lf 12215148598) (lf 1187977) (lf 1187977)) (lf 12953460909) (lf 16040714383) (lf 16980549861)) (node (node (lf 51131384569877) (lf 126456722931776) (lf 51131384569877) (lf 51131384569877)) (lf 35738222026781) (lf 1810525) (lf 17249050849)) (node (lf 55528894341157) (lf 140200686117023) (lf 1153045214564941984) (lf 3522881)) (node (lf 10994736881380318609442) (lf 13893165191) (lf 68726792429645) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 127557309071496) (lf 17114718415)) (node (node (lf 7674638256168252850316) (lf 16912769148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387137825643986964) (lf 6107619411) (lf 17114833147)) (node (node (lf 999903581552459918) (lf 17047249022) (lf 999903581552459918) (lf 999903581552459918)) (lf 139100906021045) (lf 139103053652125) (lf 3277077)) (node (lf 56628540153895) (lf 1441187619047604256) (lf 9003074085041039229124) (lf 3424599))) (node (node (node (lf 882795696314450053) (lf 117658213859356) (lf 882795696314450053) (lf 882795696314450053)) (lf 4228243471) (lf 7315529805) (lf 1153052362330144976)) (node (node (lf 47832446984199) (lf 100067638165556) (lf 47832446984199) (lf 47832446984199)) (lf 855785096552530086) (lf 16376365252) (lf 139104664527037)) (node (node (lf 12953329823) (lf 15772450916) (lf 12953329823) (lf 12953329823)) (lf 9298010295745849426076) (lf 123710025195679) (lf 3162411)) (node (lf 8486285992611741450374) (lf 9445602264933595480224) (lf 8781695141208057757862) (lf 3359079))) (node (node (node (lf 22541129293829) (lf 123155906297886) (lf 22541129293829) (lf 22541129293829)) (lf 35737416605737) (lf 6375989319) (lf 2007219)) (node (node (lf 120407060603027) (lf 123157516910646) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 6376104027) (lf 9445881521099734106334)) (node (lf 417827) (lf 69823216672815) (lf 9371950412022486253726) (lf 3424567)) (node (lf 128104447385737) (lf 1876165) (lf 15638241449) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 1597475) (lf 95118293082253) (lf 95118293082253)) (lf 12953460881) (lf 53331750395921) (lf 16443547829)) (node (node (lf 121506572230797) (lf 139650862661696) (lf 121506572230797) (lf 121506572230797)) (lf 68723570860061) (lf 68725718491165) (lf 1157564759124213952)) (node (lf 95119098552453) (lf 105015642808479) (lf 1859683) (lf 3260741)) (node (lf 1925293) (lf 127008023109831) (lf 16980484325) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 15771762704) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 1695949) (lf 140203773452463)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 9002857885867424759972) (lf 1761491) (lf 17114816699)) (node (node (lf 35736342749201) (lf 14362173526) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472885) (lf 69825498701911) (lf 3522845)) (node (lf 88859811084653856798556166) (lf 141300197744825) (lf 9003074083391570215076) (lf 3178841))) (node (node (node (lf 2617434119) (lf 15771861020) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 14027432133) (lf 1153052362061512880)) (node (node (lf 1310856) (lf 117659824472116) (lf 1310856) (lf 1310856)) (lf 1107989974287311014) (lf 5839052823) (lf 9445872513900345000124)) (node (node (lf 10805813393) (lf 15772467302) (lf 10805813393) (lf 10805813393)) (lf 35738356244511) (lf 140202833862863) (lf 3309867)) (node (lf 57727112241189) (lf 565315) (lf 1908841) (lf 3506535))) (node (node (node (lf 11342520455) (lf 15771877406) (lf 11342520455) (lf 11342520455)) (lf 11215841098488869093392) (lf 14966989007) (lf 2023603)) (node (node (lf 981871590655615122) (lf 15772074038) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107379) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 1466531) (lf 106115691405495) (lf 12986944728738600452128) (lf 3391803)) (node (lf 8560118009301034123428) (lf 15369543813) (lf 909419) (lf 3408249))) (node (node (node (lf 918828891648401540) (lf 14362632278) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 15101206735) (lf 17114783927)) (node (node (lf 990879889489084556) (lf 15033983072) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738221912093) (lf 123709890977949) (lf 3252619)) (node (lf 125905424130181) (lf 7084410014100092207262) (lf 1876069) (lf 3211591)) (node (lf 1532067) (lf 8486466157489704943750) (lf 16980484269) (lf 3441023))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9663963152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 15638077637) (lf 69826438291535)) (node (node (lf 113810124972175) (lf 15435874339) (lf 113810124972175) (lf 113810124972175)) (lf 12550840499) (lf 15101206733) (lf 2056315)) (node (node (lf 86441664369572614550798350) (lf 876611) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810909) (lf 15101304989) (lf 3416479)) (node (lf 8412490009117514285188) (lf 9371806279240076607646) (lf 13134568226422340206628) (lf 3244363))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 1794255) (lf 16040927409)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 1499191) (lf 14698569875) (lf 1711436586065690684)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971885) (lf 52232909938719) (lf 3309861)) (node (lf 127005875314855) (lf 141300197728417) (lf 13208364209916567371814) (lf 3490145))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 13758931085) (lf 811091)) (node (node (lf 1269787) (lf 15772057652) (lf 1269787) (lf 1269787)) (lf 12953526455) (lf 122060220809414) (lf 69827243663423)) (node (node (lf 12953329809) (lf 17046683755) (lf 12953329809) (lf 12953329809)) (lf 35738356146207) (lf 140202699612319) (lf 3375413)) (node (lf 101716168335525) (lf 1630403) (lf 15638257893) (lf 3162479))) (node (node (node (lf 11342520453) (lf 12080021539) (lf 11342520453) (lf 11342520453)) (lf 11879702673) (lf 13893165199) (lf 1859763)) (node (node (lf 33537319477269) (lf 117660629778496) (lf 33537319477269) (lf 33537319477269)) (lf 9224227824150620029082) (lf 14698569883) (lf 17249067233)) (node (lf 29139809902597) (lf 140200686117047) (lf 141302345474209) (lf 3408193)) (node (lf 385069) (lf 12027664488512300269574) (lf 1925347) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 100065222246416) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 114362498449544) (lf 17114718439)) (node (node (lf 114908697043081) (lf 1335403) (lf 114908697043081) (lf 114908697043081)) (lf 1482805) (lf 1712273) (lf 8523833435)) (node (node (lf 999887088878043278) (lf 16912449603) (lf 999887088878043278) (lf 999887088878043278)) (lf 106115557187741) (lf 16980353229) (lf 3383707)) (node (lf 30239724216359) (lf 11806208975238779502624) (lf 13134568226422339960868) (lf 3277139))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 1053962173398220994) (lf 17248919761)) (node (node (lf 47832446984211) (lf 15771959336) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 16376365266) (lf 139105067180221)) (node (node (lf 106113677910173) (lf 139653010145376) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697964) (lf 69825364353055) (lf 3408169)) (node (lf 127005875298439) (lf 141300197630113) (lf 131407143297191) (lf 3424613))) (node (node (node (lf 891803995215036551) (lf 10603749406) (lf 891803995215036551) (lf 891803995215036551)) (lf 1450033) (lf 1695823) (lf 2056437)) (node (node (lf 87421711769747) (lf 12214362166) (lf 87421711769747) (lf 87421711769747)) (lf 12416622761) (lf 1108007568553951430) (lf 1720444884831944766)) (node (lf 1335331) (lf 69823216705591) (lf 140202699514015) (lf 3522869)) (node (lf 128104984289447) (lf 1459208065340948484) (lf 15638257833) (lf 3342703))) (node (node (node (lf 1384585) (lf 12885426211) (lf 1384585) (lf 1384585)) (lf 11879686289) (lf 8781650092566125265038) (lf 2072821)) (node (node (lf 85837127663781805736280076) (lf 12885778496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311931) (lf 68725987057755) (lf 17249050817)) (node (lf 55528894275589) (lf 105015911309471) (lf 9445746397716005126304) (lf 3547567)) (node (lf 1433773) (lf 15503909063) (lf 68726792429613) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 630851) (lf 17114718383)) (node (node (lf 7674638256168252850312) (lf 17046683683) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136010772) (lf 5839151123) (lf 16980599003)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3227927)) (node (lf 56627600613383) (lf 1441187618913386528) (lf 9003074085041039229092) (lf 3473751))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 6241755205) (lf 1153052362330144944)) (node (node (lf 10256777031044682629126) (lf 105565196386356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9076653869361651925158) (lf 1761367) (lf 139104127525053)) (node (node (lf 15100813471) (lf 138553766936676) (lf 15100813471) (lf 15100813471)) (lf 9298023808193998979228) (lf 123710025162959) (lf 3195179)) (node (lf 8486322024707295297670) (lf 9445602264933327044768) (lf 9076843046387410583718) (lf 3408231))) (node (node (node (lf 1188959098322862084) (lf 125354929586206) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 26941055115281) (lf 7449731143) (lf 2056439)) (node (node (lf 120409073885339) (lf 125356540198966) (lf 120409073885339) (lf 120409073885339)) (lf 8254906427) (lf 6241869907) (lf 9445881521099734106302)) (node (lf 811043) (lf 69823216672799) (lf 1843297) (lf 3473719)) (node (lf 101716705222793) (lf 1613957) (lf 1908905) (lf 3539315))) (node (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 7084346957107568115856) (lf 15101206735) (lf 2007221)) (node (node (lf 121508719730843) (lf 14362001475) (lf 121508719730843) (lf 121508719730843)) (lf 35738221977645) (lf 12839366271999406604316) (lf 3162371)) (node (lf 125905692598437) (lf 140200551833775) (lf 6913040483) (lf 3293509)) (node (lf 1433763) (lf 118211393151111) (lf 15906676941) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 1679555) (lf 9372022478413690945710)) (node (node (lf 5570207763) (lf 105564391079976) (lf 5570207763) (lf 5570207763)) (lf 1098981675520925874) (lf 1794259) (lf 2072701)) (node (node (lf 53328528793617) (lf 15772336214) (lf 53328528793617) (lf 53328528793617)) (lf 106115557073053) (lf 53332690001951) (lf 3490079)) (node (lf 100617059377319) (lf 106115691323553) (lf 9003074085041038983332) (lf 3391835))) (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 14832771277) (lf 1153051262549885104)) (node (node (lf 1507488) (lf 123157382692916) (lf 1507488) (lf 1507488)) (lf 1107989974220161190) (lf 52232641470535) (lf 9445872513899808129212)) (node (node (lf 12953329821) (lf 138553901154406) (lf 12953329821) (lf 12953329821)) (lf 69823350956091) (lf 123710025097375) (lf 3326251)) (node (lf 10920940892388331929636) (lf 581699) (lf 7047274597) (lf 3539303))) (node (node (node (lf 1122439) (lf 138549069316126) (lf 1122439) (lf 1122439)) (lf 11215908654132681342992) (lf 16040730831) (lf 2056419)) (node (node (lf 981886983952629915) (lf 138550679928886) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107355) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 1859747) (lf 106115691405471) (lf 141302345490653) (lf 3277117)) (node (lf 8560081976655523119240) (lf 1630279) (lf 876643) (lf 3424633))) (node (node (node (lf 918828892453707908) (lf 15033172003) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 123709085573265) (lf 16577781975)) (node (node (lf 990895282853224602) (lf 15301640259) (lf 990895282853224602) (lf 990895282853224602)) (lf 68723839311917) (lf 16980353243) (lf 3260675)) (node (lf 125906229502117) (lf 9371810785588751548590) (lf 59930162520101) (lf 3293511)) (node (lf 1925307) (lf 14027382981) (lf 15906480301) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4644a6c3430725 0x234c26888d4929f 0xad432e82bc92a3 0xa6c32a82a4856b) (w 0xaf614282b88537 0xd5c4a9c6890d9d 0xd841b5820092ab 0x190e32186ce86c3)) (q (w 0x1f23d6c7f10f59 0x193c35f4447888e 0xb3414f46bf8d86 0x13124abc31b0d87) (w 0x1e424acc67b0a92 0x1fe43a847918ff2 0x2576291895492b7 0x167a4afc7f10fdd))) (q (q (w 0xaaa2ccc5990ca2 0x5c40f68355031e 0x1be437e87230e72 0x167e00386f70df6) (w 0x16ca125c24b0115 0x24a391c65d0cce 0x24e217807f0106 0x258632d86610da9)) (q (w 0x127c4b1c66f095d 0x1b3c32282ac92cb 0x1c2c3fe875912cf 0x1c263ca87990e12) (w 0x1c2e29f8535085d 0x12b625a86530959 0x1ae425ac661095d 0x9ec15647958cde)))) (q (q (q (w 0x1ae24b5c0b312d3 0x13224b6c66f0d2a 0x1fe43fb496f8cf6 0x1b3c4b9c7ed12e3) (w 0x25d6344852d0d52 0x131e263865b0999 0x25de29b84cd87d2 0x30a4bcc3d70961)) (q (w 0xb3444f497b826e 0xda4100497d859e 0x4d4061435f86be 0x26062bb85a492ff) (w 0x1f6a4c1c2d112fd 0x1af24c2c7f70ff2 0x1d9a4c3c6950dca 0x1fac3c249898fe2))) (q (q (w 0x52c09a88549317 0x263e16880c3131b 0x1af24c8c48b0ad1 0xc744c349938d2a) (w 0x1f4c32549958cee 0x1bac2b647d38e1e 0x1d2e3f0874a932f 0x263e453898f11d1)) (q (w 0x263c0a581371099 0xfc4027498f8186 0x266e4ad87469333 0xde415c499d8556) (w 0x17d42ca499f8cfa 0x23324d1c3d51343 0x22724d2c89f0592 0x26964d282c705a2))))) (q (q (q (q (w 0x1e9a4d3c70f0e8d 0x26243a447a78f52 0x26ae1f784ca9353 0x12aa4d6c53b0991) (w 0x1a5435d49af87a2 0x26ce33b84ae9363 0x1b3a4dac3f1098d 0x1fe43b249b7868a)) (q (w 0x264e37189929373 0x208a4ddc5bf1249 0x256c3b249bd827e 0x270632e829e937f) (w 0xaaa4e1c2690401 0x12b2118c2350462 0x9c41dc423587a2 0x271e3a882aa938b))) (q (q (w 0xa524e4c48b0ae5 0x19bc35e49cb84f6 0x22dc168889a939b 0x1e943c5497d92fa) (w 0x273e0f6841b0e7a 0x6a4e8c2710761 0xc7435e49d387e2 0xdb41db49d58ce2)) (q (w 0x1c1439f49d7826a 0x26744e5473f83da 0x276609f88b6933b 0x276e3a487f10fb9) (w 0x26724eec49d095d 0x19f415c499d84f6 0x27860d282b493bf 0x1af24f1c6490b15)))) (q (q (q (w 0x25ba4f2c3290ce2 0xb3c45e49e78a9a 0x4ac05e49e9914a 0x1c5e3ec871693d7) (w 0x211a4f6c51312c5 0xb2445a49ef8256 0xb0c44e49f19136 0x104a4f8c9f1059e)) (q (w 0x8024f9c411087a 0x1fc43a449f58422 0x22b416488da93ef 0x14542fd86be93f3) (w 0x27f628884ac93f7 0x67c15a49ff87a2 0xdc61b88200833f 0xe544dcc9b90fed))) (q (q (w 0x22fc0a588b69403 0x274e1e389d29407 0x281648b814b11cd 0x23a2503c27103c9) (w 0x2152504c141027e 0x782505c1410256 0x1f7a506c15902b6 0x28463b48a0f8fc2)) (q (w 0x28561ca8a138d0a 0x15b250bc5311369 0x2f250cc1370a0a 0x1fe43da4a1b8282) (w 0x287e34786ce943b 0x288632d86690575 0x7b2511c69709d5 0x13b42b9473d8e7a)))))) (q (q (q (q (q (w 0x4dc2a08570944b 0xb6c1218386944f 0x173c0d481e29453 0x28b6232861e9457) (w 0x10ba517c4450c69 0x15cc23184dd0886 0x195435c4a318ae2 0x129c06a84ea9467)) (q (w 0x28d609f80c4894f 0x214642288510035 0x57443686830575 0x9c40f14a3782b6) (w 0x26fc1c94a398bae 0x28f63a587f29477 0x1aa251fc7e10fe5 0x13cc3544a3d947a))) (q (q (w 0x290e03680bc9483 0x1a9a522c4ed0d51 0x26fc1544a4792e6 0x1aa2154c343129e) (w 0x1d943f683930ab6 0xd1415587510ff2 0xd0c1c8455b8d12 0x29261a282aa8ea3)) (q (w 0xaaa525c7650725 0x1fba526c3451476 0x293e1c989899312 0x1d6c261870d0f35) (w 0x294e1ea859a94a3 0xf4452ac4830829 0x13cc51e829094af 0x262c3e44a3d860e)))) (q (q (q (w 0x2966305898b8836 0x296e090834b0729 0x1d5252ec6950da9 0xaac3aac7fd0fc2) (w 0x1f6437d4a5f8d9e 0x802530c0070e72 0x13b42594a63864e 0x298e18a8a6294cb)) (q (w 0x299e38387ef0d51 0x161a534c27b0521 0x18042ca4a6b8c82 0x29be13d82aa94db) (w 0x29c618b832b0401 0x44c08782e106fd 0x1c0e382870294e7 0x802382c2890149))) (q (q (w 0xa8414f836f0432 0x19aa53ac285057a 0x1ea43cc4a778516 0x29e603284148f33) (w 0x80253dc169037d 0xd145374a7d8516 0x297e1a28a5e94ff 0x1aa2540c7ed0d51)) (q (w 0x26a41c94a83949e 0x10ba543c293150b 0x18f431b845b0bfe 0x85c31a4a89878e) (w 0x18d430182178c7a 0x2a3634e82009517 0x1a4c4c9890d4d 0x271a37dc6fd0df6))))) (q (q (q (q (w 0x8ec1d846fd8e1e 0x1104301470f8486 0x1f3a4e3c6370c7a 0x10e43524a8f8e7e) (w 0x6b453e82b89523 0xa1414e4a7d82b6 0x2a5614288c69527 0x1d6a399c70d0e65)) (q (w 0x1c343a7475b8e1a 0x1d3e53081ec8e1b 0x7b2530c5eb0d49 0x192415547398e72) (w 0x2a663208584952f 0x8023c3c7870835 0xc4c1004a9b861a 0x1a6453b4325864a))) (q (q (w 0x8ec0e582010362 0x29de0ad863d042e 0x1a6c2a380d309d5 0x2a7e2fa8596953b) (w 0xa7a550c7ad0e5d 0x9e41514aa38432 0x2a9e32286ce954b 0x1bde37c86f7000d)) (q (w 0x1cc237cc767072d 0x17a454647318fa2 0x1a6c2a386de951b 0xb9e14582e69553) (w 0x1b5a555c3430561 0xcfc5474aad8d2a 0x1b2c36782370c16 0x2ac613d82ae955f)))) (q (q (q (w 0x1b7a559c4ed095d 0x28ec5374ab586f2 0x2ade06780fe9477 0xa4c55cc6450d51) (w 0x1c1e38387490fde 0x1d26250828d0cd5 0x128414680cf0149 0x1fe63fc872c8fdf)) (q (w 0x3fa55dc513095d 0xd0c5374abd81a6 0x2a165428290957f 0xcba560c49d0991) (w 0x9140454ac385be 0x2b1e03780c4958b 0x20ba564c25b072d 0xc6454d4acb860e))) (q (q (w 0x2b3610c83329537 0xcc619881f3066d 0x161419bc3cd0959 0x2b4639981be959f) (w 0x1b3a569c49d0961 0x2b5e2968ad58696 0x18da56cc6490b0d 0xeda56dc63d0882)) (q (w 0x122c31d4add84ca 0x32406589ce95bf 0x2b8e3f087fc95c3 0x1eba30ec61d0401) (w 0x2b9e3538ae5947e 0x132a574c5370989 0x2bb63418aeb894a 0x16b631d85ad0c7d))))))) (q (q (q (q (q (q (w 0xc3e187831f0401 0x802577c5410db1 0x9b41dc4af184da 0x2bd602682ba95e7) (w 0x273a57bc21b0201 0x105257cc6070c12 0xcc0c34afb8916 0x2bd412181b495fb)) (q (w 0x2bd626582bb0572 0x2bfe062802b0541 0x2bca580c52d12a9 0x12042b94af38632) (w 0x1ebe3f087ae9607 0x5943558ae50b0d 0x269c3fb46ab8bde 0x1ee657187b88fc3))) (q (q (w 0x21223fbc5190ae1 0x1c2e45d88c70e16 0xecc1dc826d06bd 0x1eee3e887ba934f) (w 0x15c2571c47d0ae1 0xc243554ae58a76 0x1aae51b8af48613 0x2bd623e85370ae1)) (q (w 0x2c1629884fd0ad9 0x3123dac7f90f69 0x14b442f47f980d2 0x1ec2583c9211296) (w 0x13b425647b18fa2 0xa7c16d8acc9613 0x8ec1db4acd8542 0xd741b18af09617)))) (q (q (q (w 0x1f7a578c3b30772 0x28fe35487df947e 0x1aea586c3df0b51 0x8f44fa4b0f8bea) (w 0x2c4602385b693eb 0xa7c152828713e9 0xb42cd42a58772 0x2c5632f86d69627)) (q (w 0xa7258bc36115b9 0x1b5258cc6510cce 0x199c1504b1b8c1e 0x19fc2dd4b1d8ca2) (w 0x2c8633b8ad2963f 0x1a120c2410dad 0x19e42d947038e06 0x2c9629c84c69647))) (q (q (w 0x25d2593c2db0705 0xddc1b84b298696 0xdde0fc833286e3 0x2cae33a81810541) (w 0xaea596c6050dad 0x2cbe14282bd0486 0x2c9a598c5770b4d 0x104a593c2bd165e)) (q (w 0x2a8c1504b3387e6 0x2cd629c896e9547 0x1e663ff87990985 0xaf23b6c76f0ed9) (w 0x15dc2d447ff86e2 0x2cbc53a8b26966f 0x1ffa53ac285053e 0x1a2435447ff8cfa))))) (q (q (q (q (w 0xd9c33e82bc964f 0x2cee54686d69673 0xa8425883d5030d 0x122c2e58412967b) (w 0x28de1538a36967f 0x2b725a0c505095d 0xc441008b4386c6 0xc441004b458642)) (q (w 0x7e419a4b478642 0xb42584b4983de 0x1c863b787209697 0x1b32523ca4712a5) (w 0xfcc59f4b4d8d12 0x2d463448ad6969f 0x2d4e46f83011059 0x1b7436c86171519))) (q (q (w 0x17d457e82a096ab 0x12b43ca86690bfa 0x280257ec505095e 0x267a500cb510696) (w 0x2cc46f4b57850a 0x178c35d4b5990be 0xecc14f82a50cc6 0x195c36e42a5863a)) (q (w 0x14b44a946db8db6 0xbc10d81868dbb 0x86e236824a805f 0x2b12125c031088d) (w 0x56401740498092 0x6ce0ad81b2805f 0xff2223c5e50c3d 0xf2c2bd43fd878e)))) (q (q (q (w 0x6c60ad81b08af7 0x6d20dbc15b036d 0x178c30141b582b6 0x61e0ac81868c07) (w 0x6220c1c1590305 0x5640c5418982b2 0x6160ac81848317 0x2ce230fc5e51459)) (q (w 0xb0c5ab4a2d8582 0x27d60ac89f4958b 0x17c22f9c5db0be5 0x54c0ce45f18bb6) (w 0x126e1e0849a833b 0x18321f3c3bf07cd 0xef41e7460d8bba 0x182e2ee860a879f))) (q (q (w 0x28aa0b8c15102e1 0x19cc5294a2b80c2 0x2ce633b84b094a7 0x28c2555c0b31555) (w 0x1a0453e4a31878a 0x2a260fa8a8894fb 0x1aaa57cc5dd15f1 0x5404946ab854e)) (q (w 0x167e0a8859e8127 0x1a380c701000d 0x1cd40f640078dfe 0x1cd639b81ec8dff) (w 0x8e20f6c73b03d9 0x1d7416c42398e82 0x1cde3c1841a85b3 0x106a39dc7850835)))))) (q (q (q (q (q (w 0x1e2c20d47418f12 0x106e3c6841a8ebb 0x136a24dc78f0935 0x1e8426d47838f3e) (w 0x1e163ea864a89b7 0xb62325c7d70c95 0x1fc43c142d98fe2 0x1e163f887848f07)) (q (w 0x1c7a11cc7d10471 0x1dbc38e471f8f52 0x1d863f487608e3b 0x1f1a3b7c7e90ef5) (w 0x1fa437f477b8fd2 0x1cde3f487368dff 0x1cea39ac7eb0e69 0x1f64392473b8fd6))) (q (q (w 0x1dce3ec87728e4b 0x1a3bac7cd0ee9 0x1f340f640078f9a 0x1d063e6874083db) (w 0x1dfa3bbc7a50eed 0x1e94380477f8f4a 0x1d763d2875c8e03 0x6a3c4c90d0035)) (q (w 0xf2400d4425884a 0xf161e2801a8793 0x6a3c5c8750035 0xeec00d478d9216) (w 0xf1e1e3801a8777 0x6a1e5c3cb0035 0x10ac00d441f883e 0x1e3e451801a8857)))) (q (q (q (w 0x6a3cfc9010035 0x244400d47a191ca 0x1ea648a801a8f4b 0x6a3e3c8f90035) (w 0x241400d47cd91a2 0x1f5647e801a8fa3 0x6a3ebc8bb0035 0x20cc00d47d99026)) (q (w 0x6600c842e8037 0x10ba3f4c879085d 0x54217400f801e 0x10be44887e8802b) (w 0x15ea3c4c8910f11 0x53c3c5457b82be 0x1e36447878c8f17 0xf2a1ddc8770775))) (q (q (w 0x21943c743cb82be 0x1e7e442879e8f1f 0x1e923d0c8710f41 0x22643d447a5912a) (w 0x1f1e43e87c68f53 0x1f423e6c86d0f99 0x22043ea47d19112 0x1f5e43487d68fab)) (q (w 0x6a3ecc8090fb1 0x29f415a401b904e 0x1aae34186aa8fd3 0xf22049c0090125) (w 0x18543f5c015001e 0x1d3a3f8c4a112c2 0x64c053802502c6 0xa4c1488353069a))))) (q (q (q (q (w 0x2cc13d896b055e 0x1672404c70d0eb6 0x13b433286ad0bd6 0x204e33984ad0962) (w 0xe3a419ca13072d 0xd0c4b58875937e 0x228e0b4858e90f3 0x22ee0b489e30521)) (q (w 0x17ec3f8853d0fd5 0x1e54250849f0bc6 0x1fae3378505095e 0x2d3a3f8c34b1429) (w 0xf5c1e448d180be 0x12bc25688e58942 0x20fa47cc66f0a0a 0x1d3a47ec2f905f6))) (q (q (w 0xa4c0b3827f04fa 0xf5420a4901852e 0x242e24589058ba2 0xa84551802b030d) (w 0x27dc3d688ba921b 0x24463d685869177 0x174424583d90829 0xd0c05982ac922b)) (q (w 0x2856037890a93c7 0x69c53ec6810b6d 0x2d6e3ad82ac96af 0x9ec1ab8b011002) (w 0x14f400a4b5d8166 0x88435e4b5f8a66 0x784108818a96c3 0x28ae0d485cf1456)))) (q (q (q (w 0xa4a5b1c35712d5 0x2d9613d868513b6 0x2d9e0bd82890541 0x12c24efc37113bd) (w 0x28441c94b69879a 0x2db617c883296d7 0xd2c5b5cb6b0d09 0x2dc62eb841296df)) (q (w 0x183c31b4b738916 0xd0c4704b758b9a 0x284c4a74b778696 0x2dee0bc82a096f3) (w 0x2df617d83011055 0x2dfe51081a50791 0x14f45c0c47d0ad1 0x26cc25083c49707))) (q (q (w 0xbe443c4b85895a 0x2e1e17c894e90f3 0x16cc2fc81a31519 0x19e43078b750dae) (w 0x16ca5c4c5d30af2 0x161a5c5c60f034e 0x12ca5c6c74d0f62 0x18143664b8f879a)) (q (w 0x161c32086a49723 0x162a5c9c7ad12be 0x65c3a74b9582c2 0x1a5436c4b978322) (w 0xa9633882a49733 0x287a5cdc287053d 0x6545984a1f8a36 0x54c0a881be973b)))))))) (q (q (q (q (q (q (q (w 0xa2425280a4973f 0x16ea5d1c0cf1743 0xa0c1564ba587de 0x2ea639887e2974f) (w 0x2a4a5d5c67b1731 0x5841514a938582 0x2ebe34c86bc975b 0x15dc5d8c1950b51)) (q (w 0xd5c29186d09767 0x2aee3388aba976b 0x26ba5dbc3e912b1 0x643d04bb98a1e) (w 0xaaa5ddc00f002a 0x64c1574bbd8c8a 0x3c00a87a8977f 0xdb41da4bc19292))) (q (q (w 0x2f1616082b89787 0x220a1a8c3510d9d 0x2f1e0a881570b0e 0x250a5e4c7210209) (w 0x2f2e2ed85e10d4e 0x1aa25e6c54b098d 0xbd617a8bcf8d1a 0x1b325e8c67712f1)) (q (w 0x26c25e9c229045a 0x1f042f94bd58dca 0x176c10484350e6e 0x2f5e0b081c0886b) (w 0x8a41138bbd17a5 0x2f0e3748bc2977b 0x97e12f86ff0e85 0xaaa2c7c0270b1d)))) (q (q (q (w 0xfbc2624bd9869e 0x8242f94bdb8cfe 0x2f661408bd897bb 0x2f7e1e787030ef1) (w 0xa7a5f0c3bd004e 0x29725f1c2850582 0xde45cc4be58dc2 0x2fa62ef858697cf)) (q (w 0x16a25f5c6e11755 0x8a41554bed8c92 0x54c0a881c097df 0x2f3e1778bce97e3) (w 0x16a209cc1391785 0x89c5984bf3807e 0x1ec43f14bf5845a 0x19c418e8be297ef))) (q (q (w 0x2fce01e8bf297c7 0x2fe64a5854d10bd 0x16125fdc60f0c79 0x3340834bfd8aee) (w 0x41e0b5858e819b 0x176c5ee873f0f89 0x17842ee86ca8b1f 0xcfc34886ce8f8b)) (q (w 0x3006324858497ff 0x18e2601c60f0db5 0xfbc2d84c05891e 0x302630785cb180f) (w 0x12ca605c57717e5 0x15d42c34c0d893a 0x2fa62ed8be8981f 0x30462f782070d4d))))) (q (q (q (q (w 0x1f4a609c33f0725 0x1a9a350c6a10afe 0xa145e24a999532 0x305601983c4978b) (w 0x3042066c22b0199 0x702115c5ef14d6 0x543cf4a6b804a 0x1b7a608c00f0032)) (q (w 0x1b8435e4c178c1e 0x306e3388c198d2a 0x1b3a5d4cba90389 0x56460a4c1d8672) (w 0x307e28c84c6982b 0x307a5ddc8f11775 0x14843674c1f87be 0x12c422185169843))) (q (q (w 0x309630a8a5c9847 0x26c2613c7bb0fc5 0x19c41938c298bfa 0x30b60c682be9857) (w 0x182a617c019078d 0xd8436b4c318f9e 0x172c30785b29867 0x304e1778c12986b)) (q (w 0x30de12882550e79 0x30e630981ad0b65 0x1f1a61dc6e11855 0x247c00c800f002a) (w 0x30fe32f86de987b 0x19dc1448aa31679 0xfc42654b3d97a2 0x1db41c94c418d06)))) (q (q (q (w 0x31165ff89ce9887 0x26da623c7690725 0x256c4b882ad0c8a 0x1ba41b08b549893) (w 0x1ed63da81c29897 0x9b413283611675 0x2a840e04b3b8dd2 0x2a862bb81950b16)) (q (w 0x16a2626c9710d9d 0x15dc2e08b9d08ae 0x183c56d4c4f832a 0x1ba43078b3b0b96) (w 0x2f6e24e8bda98a3 0x131a629c3ef0825 0x172c6294c5587be 0x1b4e30286d298af))) (q (q (w 0x2c9a586ca1d1619 0x1a6435d4a4f949e 0x298c2fe86ba98b3 0x5460a4c5b8402) (w 0x317e3ad87be98bb 0xc045414c618556 0x26241c94a8389e6 0x148428d875c9313)) (q (w 0x18441f585b88a37 0x1bf637e872c8a43 0x2f064a480191781 0x318e2a2854b1775) (w 0x15dc0ca87b50b51 0x99410047b58b82 0x56414e4c6584da 0x30ac1b04c6782ba)))))) (q (q (q (q (q (w 0x31a633182a09857 0x30be1f483f1185d 0x31ae3b2895b0559 0x1312636c49d17a1) (w 0x104a637c3e90a96 0xd146244c7180b6 0x123c03284129893 0x16c412381b098e7)) (q (w 0x93c3da4c758b6e 0x16c24784128f6b 0x15ee2f3857a98ef 0x31e6209802d0819) (w 0x31ee24e84010961 0x1b2a63ec4a50791 0x18545454c7f8d12 0x320e30b86d69903))) (q (q (w 0x32162fd850f12d9 0x12ba643c6690545 0x2a3c3064c898cb6 0x2fd41ca4a8f8332) (w 0x1041f34c8b8682 0xd040cc82aa8083 0x323e0cd82ae991b 0x114622984510b49)) (q (w 0xf8e1f1819b0b51 0x16c2648c5430989 0x32563078c938b96 0x2e2a604c67b1811) (w 0xbec3534b8b8b9a 0x32661ea8186992f 0x1fea64dc53f15c5 0x7e41c24c9d8f0a)))) (q (q (q (w 0x118c1fe43818702 0x1bac5798360870b 0x328633e8aac993f 0x1ae2651c5190d9d) (w 0x17d40c34ca58dda 0x12b2653c6bb043a 0x17d435c4ca98a0a 0x2d145784cab8cda)) (q (w 0x32b6373856c968b 0x32be33c860f1675 0x2912658c2df01c1 0x1145884a4585d2) (w 0x32ce2fb863e9623 0x32d615d80450181 0x32de41484f31161 0xad265cc5eb0b09))) (q (q (w 0x299c3fd4cbb8356 0x13cc18389530d12 0x91c2d781b494cf 0x1b945564247809a) (w 0x32f63778b448b5f 0x1e3a65fca210995 0x17c1e44cc1808e 0x2bcc1b083b29987)) (q (w 0x331e377889e998b 0x61a64cc3d71931 0xa7a664c2a11546 0x15e42cb4ccb8cee) (w 0x333e24e84ca999b 0x12aa668cc990959 0x33441504cd387aa 0xad411d81b499ab))))) (q (q (q (q (w 0x336628286be99af 0x1b3266dc48b0c7d 0x122c2b847b98f72 0x54c0aa82aa99bb) (w 0x271616589c499bf 0x3052670c95b0fb5 0x338e14d829f0512 0x2cc5a8852d0f31)) (q (w 0x1b6a3ccc3c1077e 0x2b0447b4ce58c2e 0x1384257864d09a2 0x15b2673c4e709ca) (w 0x339c47d814b0de6 0x12b2674c4e109ca 0x19342574ceb87ae 0x243a677c4c919db))) (q (q (w 0x138427384af0cde 0x33ce5fb858499e3 0x1a1267ac4e112c9 0x139c2574cf399e6) (w 0x1a448a4cf789c2 0xd143e98a4a99f3 0x45c37389130d12 0xf0c1e0856b0ad2)) (q (w 0x122c525c2fb04f6 0x233c27084e519f7 0x33a667488e319e2 0x33dc67486771171) (w 0x33c626888f699d3 0x339e6748ce711f5 0x16c260bc679182d 0x19e430d8ce987d6)))) (q (q (q (w 0x33fe2e2858a99fb 0x5840c088a111fe 0xb8c14f82a3059e 0xf0c1de83bb01c2) (w 0xb8e33c8b1a8303 0x279a3cdcbc90f35 0x27f400749e7893a 0x24241dd80dd07ae)) (q (w 0x23fc2df8b7893fb 0x19cc418890f05f6 0x240c288850f1172 0xfbc2568b210962) (w 0x27f400c84cb07a2 0x19ec4f38bb7109e 0x2a024fec49d1212 0xf0413d82fb0fa6))) (q (q (w 0x102c5454a818786 0x131c23480bd08ba 0x145c617801901e2 0x2f4422183d50776) (w 0x1bd454088b91672 0x242443b869f0d12 0x238c4fe8913093a 0x81c2c740f189da)) (q (w 0xe4c1ca8c8b0b0a 0x1eb450e897117fe 0x1f9c3ee87db0eda 0xef443985bf0d0a) (w 0x105e1a284170786 0x146420b867f1205 0x23fc61784cb098e 0x20c41ea83d7024e))))))) (q (q (q (q (q (q (w 0x19bc289850f0962 0x242443b80f1121e 0x23ec4fe8913093a 0x30bc26540f191c6) (w 0x12b432683d707a2 0x23dc24e80f1095e 0x242443b88fb09a2 0x62078cce7119e)) (q (w 0xf4452583bb0a6e 0x243c484848b07ae 0x12bc25688b90cde 0x37220bc49d1366) (w 0x15aa4fec141026e 0x19fc6034b1b88fa 0xefc3cd84c29793 0x33ec487479b8782))) (q (q (w 0x14644d988f91172 0x28c1a180b30f36 0x45c09b89fd109e 0x105c47b80c710ee) (w 0x12b401680bc882f 0x2fc03782d28f37 0xf5c5c28c07817a 0x3c420b84ad10ee)) (q (w 0x105e4678ce711c6 0x1854645c53d0db5 0x37c00c82e119f7 0x3c1dd42e181ba) (w 0x340e23e8d018032 0xb82682c909087e 0x1b9c51385030a0e 0x7bc03f42e19212)))) (q (q (q (w 0x640438a73012a 0x32c40c040958016 0x254c1278519012a 0x1db44b887af0722) (w 0x1fcc42788110cee 0x48c45c87f50fda 0x2a0435481170232 0x20c43448301149e)) (q (w 0x14142818507121e 0x244c1a284ed1212 0x3c420b8d0505c2 0x25646788e319ce) (w 0x2c3a078c4610225 0xc6c07041818cda 0x2fdc2c542e185be 0x1ebe3348b38882f))) (q (q (w 0x19dc170829f19c6 0x4d405f42e1859a 0xb7c587c0df1503 0xb84050829f12ae) (w 0x2a82050c677059a 0x16642e188ff02d2 0x100c20284491206 0x2edc265801907de)) (q (w 0x1441de89090cf6 0x1714550890285c3 0x132c47f867f02d2 0x143c2588c2f07aa) (w 0x148c533890f0cde 0x60c170891306ae 0x134447b806f1142 0x3040a5805111f6))))) (q (q (q (q (w 0x7cc06c884f017e 0x242443b8831161e 0x22e4051800b077a 0xb8609f80be8147) (w 0x4d406e40a38146 0x1fe41dd4957827e 0x233c05080a312ae 0x132a051cce7012a)) (q (w 0x5a467f4a678cfe 0x31d2587c3c3077a 0x23fc33f83ef0af2 0x16f42e185c51206) (w 0x1f743424cb19142 0x3416344878519ff 0x341e33983d50961 0x1eb467f4d09893a))) (q (q (w 0x23fc686cb0f1a17 0x22e46588d091a1f 0xb444508ce70142 0x60a688c0950146) (w 0x16540348d13843a 0x19cc1ea890b14a6 0x171448188ff0af2 0x345645085bd0b86)) (q (w 0x584409c3d51025 0x257c45d829111fe 0x1a143f387dd0e1a 0x243c41883071a2a) (w 0x134447d85050a0e 0x228445c827b077a 0x339c0508d1111ee 0x25405182d1119e)))) (q (q (q (w 0x34461688a808147 0xb4468bc06f0181 0x23fc58788a11a33 0x12b405088b907aa) (w 0x26aa68dc7dd0f5a 0xefc5d849ab8cfe 0x339c68d4d1d8786 0x32c2051c0a3012a)) (q (w 0x28c34280951a32 0x23ec68c8d149963 0x28634280a109a2 0x23da681c4871a05) (w 0x339c0518cb10142 0x5e41dd4095812a 0x28614f829b0512 0x28e1f7848b18f1))) (q (q (w 0x1b6a658c3ef0821 0x1b02673c6150a9e 0x2bba68dc66f0a26 0x105c3424aef8dce) (w 0x347e2bc8a52882f 0x1eca690c66f1681 0x118c2654ad195a2 0x4cc5214d238992)) (q (w 0x349e24885729a4b 0x34a6099806b0175 0x34ae25784430961 0xe4a611cc23095d) (w 0x96c1ca4c6b98d6 0x340e4848d029a5b 0x25aa697c689136d 0x23dc1a180b314a2)))))) (q (q (q (q (q (w 0xefc2a08539109e 0x12b2698c5190782 0xfdc2634d338a06 0xd0c09083949a6b) (w 0x1c7e38f87589a6f 0x16523acc45d0029 0x14746974d3987aa 0x34f613d82929a77)) (q (w 0x12b433486b3053d 0xbe41494d3f9672 0x350e2a580149a83 0x12745dcc66f1771) (w 0x1a6427480e09a8b 0x351e24e89ec89d3 0x131c2728d4301b9 0x37600883f11a8a))) (q (q (w 0xeb605e83ad0181 0x26cc05f84e112ad 0x3726a1c2cd093a 0x27ca06ec49d13da) (w 0x170c68e4d4987e2 0xb443c288a10f6e 0x255c48980c30d12 0x139433d890304f6)) (q (w 0x243c26589ab1172 0x37424e8d43098e 0xf0448483f100be 0x23fa6a1c0110786) (w 0x283c34285bf1a0e 0x19ec4898d2f0ffa 0x132c48789030a32 0xfc406e89ab098e)))) (q (q (q (w 0x350c471849d1212 0x37667888cf012a 0x1af416f8cf501c1 0x1bb4337850509d2) (w 0x37447d80950022 0x15b4222875889d3 0x198437686b90ae6 0x19bc67b84af1952)) (q (w 0x143404a89090282 0x13a606e88fb09d2 0x16923acc6610d79 0xab267ac685184e) (w 0x15aa082c1050e3e 0x213c09b871f8916 0x1384272890f0f32 0x13842728cac8f33))) (q (q (w 0x253c4df89e2995b 0x4dc0a0884f1062 0x9ec17d8cad1a87 0x1e6448989b31172) (w 0x23dc27084e7121e 0x17c05e44e7942e 0x139c00889fd0f33 0x25406e88fb09d2)) (q (w 0x141c25744e7919e 0x17c0a580bc89d3 0x37447d84e711c6 0xf542564095812a) (w 0x139e24e8cd281bb 0x26ca4fec0151a05 0x32b647b8a17893a 0x340e50e87db0d09))))) (q (q (q (q (w 0x240c4508d4b9a3a 0x16ca6a6c5cb0bae 0x9dc11d823d162a 0x19e430782170c7a) (w 0x96c3f889130dce 0x52442788e31022 0x228408b81370296 0x1f6c4b88d2e962b)) (q (w 0x1a14471890f1226 0x146437986ed0dce 0x240c58a856b0ae6 0x26ca6a5c8a11a96) (w 0x239643b88d111ca 0x352c6a7c2cf1a2d 0x352e24588cf1a9a 0x228403788e50829))) (q (q (w 0x16f42df85c51206 0x37447f848b1a96 0x352e25084ae91cb 0x34026a8c49d1355) (w 0x17d462c4d01802a 0x11f448489fc98b3 0x2cc26149fd887e 0x2bd429f88f7109e)) (q (w 0x354e28c83c1077e 0x15c2680c9091a01 0x354e4fe8d011aa6 0x17ac48185cb0c69) (w 0x1eb43dd85851a3a 0x34043c9879708d2 0x17141e183bd1aa6 0x1e4e27c89fd0ae2)))) (q (q (q (w 0x1bcc46788e50a06 0x172c58a47978296 0x15946818d1d1206 0x2c5647f88a10b8a) (w 0x1aa418085071061 0x244c3ee868912be 0x1bb43738685121e 0x17142768b150f26)) (q (w 0x238c28188ff1142 0x239446788a10f2e 0xb3c062479391fe 0x1bc5b9479780de) (w 0x354e1a28a4e962b 0x20c430a83011226 0x140c4878a8b1a02 0x242428284f90a0e))) (q (q (w 0x1840504d5589da 0x11941658a9b16e6 0x2a2c68088e30c32 0x19dc27c85031aaa) (w 0x242443b85d70a0a 0x1e5c2b38565022e 0x28646788e50f26 0x341c25080690791)) (q (w 0x242c1ea840d008e 0x2842e8848b10ee 0x15962508d068143 0x34023c9c53f0ad5) (w 0xe42472c5310a6e 0x175c4504b73868a 0x117422f86da9aab 0x35661f5840c9aaf))))))))) (q (q (q (q (q (q (q (q (w 0x170c47f8a151141 0x28561f589030b7e 0x23fc2e2806f1141 0x2854206841307aa) (w 0x16f428184f91a02 0xf0c1e08d04942b 0x356e3c287529a0b 0x52c4278b7911c5)) (q (w 0x1b9c29e8571144e 0xc1c50a8d051226 0x140c4878d011062 0x9ec28284f90a0e) (w 0x285427c89fc942b 0x2856037841293fb 0x23dc2de8d1507d2 0x213c17c8d4316f2))) (q (q (w 0x52c09b883111c6 0x15ac45c827b0282 0x350e45c89fd08ee 0x29460598a5116c5) (w 0x14dc427891311ee 0x350c28c853f0a7a 0x350e45c83c1077e 0x29461e083bf14a1)) (q (w 0x27f429a82351a01 0x233c0508d431172 0x357e0a58b029abb 0x14cc4718d010dd6) (w 0x213c52889131a62 0x350c45c89fd1aba 0x294628c88cf0142 0xf043448c9d12a9)))) (q (q (q (w 0x34844874c9d8786 0x14e44278913193a 0x294447b849d0a76 0x28445c827b0a32) (w 0x198435c4a51919e 0x19bc21e84410956 0x340424f8a22887b 0x13ac32784ae8883)) (q (w 0x1bcc4714c9d893e 0x34042438a4b0ad2 0x27f46a18a51193a 0x25446780a11172) (w 0x32764fe82349497 0x1102698c49d1681 0x2944525890f193a 0x22e44fe80951a86))) (q (q (w 0x1552050c8cf0142 0xd141564441826e 0x292e25184c893fb 0x240a528c49f095d) (w 0xa4264ec8a11a3a 0x12944d54d4385f6 0x2436037890c9abb 0x10326b0c4790c79)) (q (w 0x11e42e88d6387aa 0x172c64e4d6587d2 0x104a64ec5bd0bae 0x49c1c94d6787d6) (w 0x16f46a688ce9ad3 0x35ae02f84249a9b 0x117432e8413014a 0x35b61f484c70996))))) (q (q (q (q (w 0x12742588d4d07ae 0x143c68084d111ee 0x25443b866f09fe 0xe5a6a6c0a111f6) (w 0x45c12788e316fa 0x2f40ef82d1059e 0x340403785010182 0x5846b6818d1142)) (q (w 0x162c64e8b371a3a 0x1f6c3b687ad143a 0x16fc34287e70fba 0x23fc1eb89ab1206) (w 0xefc68384b11a56 0x2541e183bd10ee 0x12746a6890f119e 0x28447d84d111ee))) (q (q (w 0x2941f883ba993b 0x2a3a04ac0950996 0x1a3459b85a502da 0x1eb43c28a1d0b16) (w 0x1a1468287dd0fb6 0xf0420c83bf0b7e 0xf0c1de890710e6 0x32c220cc8cf04f6)) (q (w 0x1a420c89030b96 0x19dc25488b9012a 0x327447f864d0caa 0x134447b849d1a0e) (w 0x353448780a111f6 0x1a3624e8bb68953 0x28447d84d11959 0x195404a48cf8952)))) (q (q (q (w 0x12a425684af07ae 0x106447f4095893a 0x19fc255890307aa 0x12a424e80950c9a) (w 0x33c448788cf1172 0x23ea04ac0a111f6 0x2772050c0a109a2 0x25425484198cde)) (q (w 0x104204ac0a111ee 0x30bc6808aed1ad6 0x28604a890910ee 0xeec254c28d0149) (w 0x128c2648c4109ca 0x28604a86830142 0x282467c339057d 0x129468340a194aa))) (q (q (w 0x286050805f0776 0x120468088e51495 0x2042240c0950d06 0x4843f8825b091e) (w 0x150c2a28913109e 0x1a0c25184c90b86 0x120c68048e5812a 0xb2447188a111ca)) (q (w 0x23ec1f78903058e 0x1054208845b0902 0x1a4060809500d2 0x1a0c56040a18142) (w 0x239633285948903 0x19942cd8d130b29 0x15941dd49038ca6 0x23ea1ddc06900be)))))) (q (q (q (q (q (w 0x23dc1dd84d11216 0x112428b40a18142 0x69c0f043bb8b2a 0x277602f80c2920f) (w 0xafa050c5d10141 0x1b8435c4a8f8d06 0x327633686950bea 0x22e445085c51a19)) (q (w 0x32b604a82c30592 0x30432a806f0d55 0x25424e89ab0962 0x23fc26888f7195a) (w 0xd9c15a4cb18142 0x122c037841499e3 0x28447f85c51142 0x2282680ccb111f6))) (q (q (w 0x28447f806f1a1a 0x32c447d8afb1a0b 0x96c6aa4d0d9a02 0x238c408883116da) (w 0x45c0a581490282 0x32c447d8d05018a 0x33fa686cd0d0b7a 0x228417d85c51176)) (q (w 0x343416382c911c6 0x28447f8095077a 0x34062de8d0099ff 0x20c4686c2f916dd) (w 0x45c0a5814111c6 0x3412689ccb111f6 0x19bc2554d059a02 0x1b8c4b64d1d8a0a)))) (q (q (q (w 0x213c68989130a0a 0x17ac16480c312f6 0x1eb458785851142 0xef468286850fba) (w 0x32c447d80950786 0x33fc48780a111fe 0x69c15d4b0f9a02 0x33fe33b82a09963)) (q (w 0x340467f8161082d 0x2c3c45c82850586 0xf0c1de80a111fe 0x25d448740a1812a) (w 0x26cc5a088f709da 0x213c32d86830696 0x4dc48988e314ea 0xba405f87ff0296))) (q (q (w 0x21dc33b8aa3053e 0xef604a82851212 0x32fa427c4030181 0x244e3418045008e) (w 0x2db2587c05f0181 0x238c4188cbf84b6 0x50440888a11a2a 0x1b403781170296)) (q (w 0xef445c80c1017e 0x2841ea8d0e877b 0xb0c45c82c91142 0xb0c68a8095077a) (w 0xef604a83bd0592 0x23fc2018cad0181 0x1a0c24e83d50996 0xef447d84d111ee))))) (q (q (q (q (w 0xa82050c0a1012a 0x3021dec2850cea 0x14e436a4811921a 0x238e29e8c249063) (w 0x2ad247fc5f90b2d 0xbec1c9490d8cfa 0x3096032840e956b 0x1b9c20e847d1901)) (q (w 0x13241fd8c7c9903 0x1d3a63ec67f098e 0x3234157833b013a 0xa1c14e4cad8556) (w 0x9844e1429d82f6 0x68c13181e29387 0x341634082b69a03 0x1054232804707f9))) (q (q (w 0x19e42d84d0f881a 0x183c33c85b89a27 0x353601981829a2b 0x35560f2823b03c1) (w 0x32826b5c4a10e09 0xb6c1004ca186e2 0x35b635e86b90442 0x3242273c67309cd)) (q (w 0x2902648c67b0946 0x35be3448a41860e 0x5c24d7c503135d 0x1c0439280b5177e) (w 0x1ab26b8c73d0e72 0x27dc1828291041a 0x4cc05d4d7392be 0x5440aa8d429aeb)))) (q (q (q (w 0x35e60bd88829aef 0x20426bdc6ed10fd 0x35f616182850cee 0x3046bfc05f0f15) (w 0xa146be85651656 0x19dc5bd4b2b8586 0xc0408c8b6a96f7 0x18343bd87109afb)) (q (w 0x16a412d845700ae 0x53c57e40578b4e 0x309c2d347118ce2 0x4641c9477b8d0a) (w 0x2e7c02b81c09b03 0x360e245863880af 0x1e2a530c4ed14c1 0x52404b4d858aca))) (q (q (w 0x1bbc4494d878922 0x362e007878a9b13 0xa926c6cb5f0032 0xa9616686f10296) (w 0xa82698c6711a61 0x33843424d8f8cd2 0x53c2eb8afc99c3 0x4dc05f4afd8ce2)) (q (w 0x21ac05988431b23 0x16246bc4d939656 0x19a41e685eb19fe 0x14145a08ca90f2a) (w 0x54c15787530f5a 0x19c40ab815102aa 0x1c446c98b2b10d6 0x338a2c4cd3110f6))))))) (q (q (q (q (q (q (w 0x234420a871194c6 0x221c245806f1a02 0x19c4446814f0b7e 0x165a680c58915fa) (w 0x5ec33885f5163a 0x2bf46808d799106 0x165430987109a03 0x15e446885f50c6a)) (q (w 0x171444388830916 0x162468088630b86 0x19c4446814f15fa 0x150450c45898dda) (w 0x2aac44b88430e23 0x54c396895b1492 0x643c54a1982aa 0x137457ec00f002a))) (q (q (w 0x15c42b9846b0896 0x5242488d870132 0x144127825b100e 0x223450c8bf1173e) (w 0x31641004a198dda 0x18d414c817f0c26 0x122c2bc85f50b2e 0x170c2e288871106)) (q (w 0x21bc3768a190b7a 0x162416782cd10c6 0x22340a78d3110f6 0xa663388b2b10d6) (w 0x162630786791559 0x40a985c300ad 0x7a40ab81510006 0x1f6c50e87e70e66)))) (q (q (q (w 0x28662df8d7880af 0x2e7e2688d5110f5 0x54c5244d0190fe 0x1d0424d4d3182aa) (w 0x2e7c50c88869af3 0xa6443f82cf0b7a 0x2e7c2e188869433 0xa6443f8a1910c6)) (q (w 0x220c3d6858a9433 0x1a141e683d50fba 0x544268887b1642 0x286414c887f02ae) (w 0x225c1ef8b248533 0x256c50e8a490b52 0x28660ab815502a6 0x2c9636f8661099d))) (q (q (w 0x2bf25cfc0151b15 0x362e44685450a96 0x34a26cac14b076d 0xc041544d29859e) (w 0x4dc0a08843104a 0x54c1678d93158e 0x21ac14c889302aa 0xaa6268887f1656)) (q (w 0x220c4688cf91b09 0x1a142e185c5110e 0x361643184d110fe 0x300c4434d938552) (w 0x210c02b85410dce 0x337c55588970672 0x364c3f3875b1a62 0x21ac0a982a910c6))))) (q (q (q (q (w 0x15e268887f1656 0x14e444b868914bd 0x224c0aa81530a32 0x21ec595886b0532) (w 0x28643ed42a980ae 0x21ec595886b0d0a 0x353c4314a1980ae 0x53250cca190b86)) (q (w 0x30c26389f31b16 0x6dc14e83f1064a 0x9ac13982630402 0x1bc33a81e103ca) (w 0x218c44182cf02f6 0x53c2de85c30b7e 0x21ec1c48b2b111a 0xc964438a1900ae))) (q (q (w 0x19ec421854d1649 0xce41a1860507be 0x337c2d385a9112e 0x1f6c3ad8a1d1a62) (w 0x221c19286850fce 0x2cac435815702a6 0x3404192c05710f6 0x15c263887a9433)) (q (w 0x26ca154ca190552 0xaa250cc49d0a0e 0x15c43d832507de 0xaa6234801480af) (w 0xc963428bf7178d 0x21fc52fc14b158d 0x15c43782cb09a2 0x2cf2592cd5110f6)))) (q (q (q (w 0x1fe43c58b2b8942 0x21fc46882cd0296 0x21bc0a78b2509a2 0x2c966a8887b00ae) (w 0xb2c33a830d0539 0x2c74589878a853b 0x794022867516ce 0xa744e185d303ba)) (q (w 0x21bc165888d029e 0x35fa14ec17b00ae 0x2cac0a580c50ff2 0x342443d84d110fe) (w 0xa7402b886f029e 0x15e02b886f059a 0x33145798b171535 0xb2e2df8684853b))) (q (q (w 0x2c9444380571106 0x1a2c4c5860c95e7 0x222c43981e90d12 0x1f743d68bc70bda) (w 0x169c22b82991126 0x2bcc3ed8a1d0b52 0x15c44185bf02ae 0xa660a98b25110e)) (q (w 0xa643c284931671 0x1f743d6858b079a 0x15c44185bf15e6 0x5440aa8b25110e) (w 0x17b41e7405782ae 0x544000858b0b0e 0xb44563429982ae 0xa642e2886310e7)))))) (q (q (q (q (q (w 0xa5405587150eea 0xc1c4378825027e 0x14000815505f6 0x1eb402b886702a2) (w 0x341c441829113ee 0x15c433815102aa 0x1e14249871593ee 0x219a3bac15502ae)) (q (w 0x1e2a445c0571aee 0x140457e4af3802a 0x163419b888d0a22 0x2dd431e85eb08f2) (w 0x220c2df88870c1e 0x16f40ab81511a0e 0x1a2444b82710dd2 0x5541488307104a))) (q (q (w 0x21bc02b886702a2 0x18546b04b139116 0x17dc0be8af2962f 0x221c2df888314a6) (w 0x223431e863f0c1e 0x2c5c250849f0cca 0x120c5cf417d8b7a 0x9c43748b1702fa)) (q (w 0x128424f85bd111a 0x225c445886f1626 0x1ba4619417d8d12 0xf542bc85950bf2) (w 0x220c33c860f0ce6 0x21bc2e185c5110e 0x53c0be88631116 0x1a2444b8687111a)))) (q (q (q (w 0x2cc1ad417d8b7a 0x21ac3b08cdf055e 0x1d6c05582c70e26 0xa4418386850fce) (w 0x40aa8153052a 0x7ac0f48151000a 0x5f4344805710ce 0x1dd4445886f0f5a)) (q (w 0xb84437400193ee 0xa4418388251116 0x15c433815502a2 0x2f2000c00113ee) (w 0x5f609b800580de 0x15c16984d110fe 0x21ac15780b31086 0x5540a980010ea6))) (q (q (w 0x60c01580bc83d3 0xf5452985950bf2 0x221c44185790ce6 0x1a142de85c30b8a) (w 0x7a4168813510c6 0x21ac15780b31086 0x1d4c02b815502a6 0x36120f4c0010fba)) (q (w 0x43ee81e90592 0x7ae268887e83d3 0x16542fc818319f2 0x15e433983d514a6) (w 0x170c2e288871106 0x345c2de805710c6 0x43ee868503d2 0x1f9c38682908003))))) (q (q (q (q (w 0xd6e3d387bc83d3 0x225c268871110fd 0x219c000889314fe 0xabc059884300ae) (w 0x2bf2388c15502a6 0x15b421e853f0a6a 0x10f644685050ae6 0x7aa3b0c617168d)) (q (w 0x1c444378135087a 0x2cc42180011126 0x1c460aa8153055e 0x225a3bac0011b11) (w 0x1dd44378a7f0dc2 0x444981530e22 0x35ea388c05710ce 0x1dd6000889309a2))) (q (q (w 0x19bc28287591681 0xba43ba81eb0eb3 0x1c443a989f70522 0x4449815102aa) (w 0x15ca388c05710ce 0xba43ac477588ba 0x52c1638b448f7b 0xe4a579c88d029e)) (q (w 0x22346c64b138696 0x2e6423485fb0a66 0x25b411083711942 0x22340a7867d1326) (w 0x10f24c9c5050cde 0x1234403443d826e 0x2c4c08b811d0ae6 0x264c44b843d1086)))) (q (q (q (w 0x27dc3b38af310de 0x21fc28287bd0522 0x224c0a8815509a2 0x21ac02b88670002) (w 0x1bb4449443d8e22 0x60f5843d0002 0x7ae44185bf110d 0x10f632986550d55)) (q (w 0x2bf2388c84f0995 0x1a4208484f911a 0x128c15443d987b2 0x2c444d584c713e6) (w 0x16c41ec8d5d0f16 0x223433f857907de 0x111a154c00110f6 0xf6631b863f08be))) (q (q (w 0x1a0c24e87110961 0x1c46163800110f6 0xaa62e282a91105 0x1a12388c66f0e21) (w 0x2fc44c9c7310fc6 0x210c09a80bd00a2 0x162444b8af386ae 0xaa46708cdf0672)) (q (w 0x6257ec71110d6 0x1e2c63e84cb08c6 0x12742578d2b09fe 0xb44060805d00ce) (w 0x53c33f8afd10c6 0x19bc000887b111a 0x213c2fd8bd48f17 0x185c30a8543168e)))))))) (q (q (q (q (q (q (q (w 0x22340a78aad1756 0x2bca0a7c00110f6 0x19ec0a74af38b86 0x21ec19c8af3112e) (w 0x3384537414f8002 0x346443185c3029e 0x1c44435878b110e 0x19bc02b886702a6)) (q (w 0x1c466a38824829f 0x5440aa829105f2 0x15c433800110f6 0x209417c8d688f17) (w 0x15c433849d13da 0x2b92579c00110f6 0x46440388430922 0xbe41c981170246))) (q (q (w 0x443d805710ce 0x1d9c579887f0e22 0x443d878b13ee 0x1ae23c5c14f10de) (w 0x150c42785fb0a1e 0x443d86950a92 0x93c09386f8909f 0xa4431f882513ee)) (q (w 0x1ae4174843f0a2a 0x219c0a881550d76 0x9da37cc5fb00ae 0x122411d86bf0426) (w 0x91c53b8adb087e 0xae415f82c9009a 0x197c33086630996 0x1a0c43f85fb0df2)))) (q (q (q (w 0x210c435853b1b16 0x213c44b834b068a 0x19bc000887b111a 0x53c437878b0672) (w 0xd14240886a848f 0xce41238beb112e 0x21ec0a7886f0f16 0x121c31f414f8002)) (q (w 0x12442b842478bf6 0x127469044898292 0x115c3b783e68df3 0x2f742d485a70f82) (w 0x221c0df858b0872 0x172c4318883064a 0x1eb450e85d70ba2 0x1f9c3ee87db0e66))) (q (q (w 0x54400181530d0a 0x53c2de800102ae 0x341c0f5414f9126 0x21ec342849d1aa2) (w 0x127438a87dd0002 0x53c0abc00110f6 0x222c374886e829f 0xc96377814e83d7)) (q (w 0x55e19281571125 0x115c1f3876f0ee1 0x16fc5988b370532 0x221c000800302a6) (w 0x12746838d511106 0x12001c00110f6 0x1c4444942998282 0x1d1c148888b05f2))))) (q (q (q (q (w 0x443d815102aa 0x55c437805710ce 0xc961648d168003 0x44ad8a4910d6) (w 0x55c437815502a6 0x55e03380c08003 0x444b86e1029d 0x28743d880028e23)) (q (w 0x1c4444987470e9a 0x53c388889303d6 0x221a000c001112e 0x218c2de85c30552) (w 0x4f440340038002 0x21bc17c825b104a 0x54c0df83ad017a 0x1ccc5f880510522))) (q (q (w 0x53c34287e70e1a 0x219c0aa800110c6 0x6001815100ae 0x2e0a001c6e10b11) (w 0x16fc59b40578dce 0x5462df8b30829f 0x4e20a9c5bf1815 0x19e45c5413984ea)) (q (w 0x7ae3398cd282ab 0x333a154c66d18b1 0x13fc4b243ad8d06 0x1c4608c88788b13) (w 0x320238ac0171655 0x1b9c3f547718852 0x1ec60048a2a8f17 0x31423f5c1271505)))) (q (q (q (w 0x19344e048078cf2 0xa76374829c904b 0x34fa421c6e91855 0x19c462d484f8cee) (w 0x219e2e08aa090c7 0x3352115c2050455 0x19642dc486b9546 0x17045ce45b58b6a)) (q (w 0x18603087b08b73 0x31ea3d8c423100d 0x19dc43548078cee 0x170c2e2893090d7) (w 0x15dc0b4858a90df 0x21ee00c8c5c90f3 0x19bc28984b513c9 0x2745f9874e90ff))) (q (q (w 0xa54148822905aa 0x1c3453782af037e 0x65413d875b0e66 0x81c14842d58002) (w 0x1ccc38682d5037e 0x6fa16ac19504f6 0x17045fa82370dfa 0x1c0237ec5b9032a)) (q (w 0xabc0138bf3013a 0x1eb44ad82950b16 0x9ec397872d13ee 0x5a42bb82a7012a) (w 0x1cb600081950b82 0x1c3416a801f0529 0xb56153809504f6 0x161c0118439079d)))))) (q (q (q (q (q (w 0x70416a87b30b16 0x170439e87770e5a 0x9ec37e8577032a 0x42dc85dd02d2) (w 0x1a4c24c864a8dfb 0x1e1c3b983ce8933 0x2f7a349c4390c97 0x82437e86930932)) (q (w 0x1ecc2c585870872 0x313c153809505aa 0xec0df85b90bba 0x6542e085a90382) (w 0x183201dc0010aee 0x5bc14a44998f96 0x1cb63718a5c8d27 0x169a397c67d17cd))) (q (q (w 0x8a61168229152e 0x19aa3a7c9351821 0x1afa3b9c6950cfa 0x15ca193c5fd064e) (w 0x1bcc2458507028a 0x1740d281e08f97 0x220e2e58410834b 0x382443c5c51165)) (q (w 0x222e08981150256 0x22360578283055d 0x312449c6771991 0x19a45e848978296) (w 0x12ca4e0c2cd16f6 0x107c21583c50a2e 0x148c28f892293cb 0x214c28e88608a3f)))) (q (q (q (w 0x6840ed451d8a3e 0x147e1ab897483b7 0x7461d281d10189 0xb340e8806f03c5) (w 0x270c0ed820083a3 0x308c4f2842d00ba 0xc6c0ae86690512 0xa8418c831d061a)) (q (w 0x270416686770536 0xb340e480c083b7 0x17451c497583b6 0x19a414484b1078a) (w 0x27041668677053e 0x27064ba81db02b2 0x27040e881d51471 0x74616681db12ea))) (q (q (w 0x49640281251045 0x49408d811f1005 0x16ec2f2861c823f 0xbec2ad41258cf2) (w 0x1dd42b641d584f6 0x156e28686c083b7 0xab4155803d016d 0x1dd602384c68c3b)) (q (w 0x2554402c9850d09 0xd5c05982b092eb 0x27961eb8c249383 0x4292852b139d) (w 0x29de3b683909457 0x12ca541c6e30e5d 0x2aba54bc6510cca 0x45704aa18002))))) (q (q (q (q (w 0x2b860008af8955f 0x2402404c0011011 0x45cb49018002 0x1bde00086f695e7) (w 0x1c0a003c001000d 0x437d47038002 0x1c0600087008df7 0x1cfa39ec0010e79)) (q (w 0x439c473f8002 0x1bfe00086fe8e73 0x7b239ac0010e69 0x462241ed8002) (w 0x273e00089ce95f3 0x97a57ec001186d 0x45f0425f8002 0x163e000858e963b))) (q (q (w 0x35c2592c0011959 0x13742a840018002 0x2cde6a3883a9657 0x2a1a59ec3d70821) (w 0xd2c2918aa70242 0x1c04395819c9683 0x2c411985a30e57 0x148c6248a7f013a)) (q (w 0x10644a84b4592b6 0x16fc46c4b678592 0x341c62b8b7b91ae 0x11c41648951093a) (w 0x155c5b384ed0aba 0x2e2e16488de9707 0x11c431c86b10c79 0x2e0c27681d70aba)))) (q (q (q (w 0x18142ab8b8b16ce 0x1a145a28d170b7a 0x148c4a986d10142 0x283c3b280250372) (w 0xe4c3b587a70ed2 0x75e090834b1682 0x2a9c0eb874b0521 0x484623834b0a46)) (q (w 0x13742a941d78696 0x132c3a5c4630d63 0x12743378ac1095e 0x2d14452889d0d06) (w 0x1b14458868509a2 0x1dae05085570206 0x1274264874b095d 0x347c48d474b8d06))) (q (q (w 0x1d2c2654b459232 0x19bc5a28683093a 0x342446b474b8aae 0x16f43a54b6792a2) (w 0x24da3a5c55716ce 0x2d1424e874b1a0e 0x16f42e181bd14de 0x5a40b0868509a2)) (q (w 0x1d2e2e88a52837b 0x40c36281bd0ed5 0xd2c29189530da2 0x1da4507876512b6) (w 0x1d9c4fb8291004a 0x2a9c09081d70726 0x6f65a0834b0a46 0xaea0ebc7010e79))))))) (q (q (q (q (q (q (w 0x5a4452476b8e46 0x310c4004b419232 0x4841a581bd168b 0x161c21c85f2837b) (w 0x17ce0b4857710f2 0x2d9e10e82110c71 0x1c9e0b887010e4d 0x1bec39e871b0199)) (q (w 0x543ea40cd8e02 0x1c6e4958019001e 0x2bf25c1c7030835 0x2e5e1c983970676) (w 0x12945cec6830991 0x2eae0b48294973f 0x273a2d7c7610b5d 0x7723b0c68b0bda))) (q (q (w 0x28ca5e3c1e30056 0xb0c5974a338cc6 0x2f763ba80bc965f 0x196c5efc2c70571) (w 0x1e8c27b4be18cd2 0x9439344f78e6e 0xcb2393c2910526 0x182a39bc1ef03f2)) (q (w 0xdc436f47a3845a 0xab44df894e97cf 0x1a046584beb8686 0x171413888ae97e3) (w 0x1794245863497eb 0x19b435d4bf78bc6 0x34e2605c5e30bd2 0x179c2f186730b92)))) (q (q (q (w 0x17a433786ba9823 0x9c46a64c258bc6 0x7d433985970b2a 0x24d42de85e70bc6) (w 0x171c2d94bf597ea 0x2fa619c9351857 0x29ba61bc39b073e 0x19cc2ca4c43832a)) (q (w 0x31162f385e307aa 0x311251fca3f0d09 0x17442ca4c478ba2 0x65415b88dc98a3) (w 0x311c49a4c59831a 0x316e282896c988f 0xc1c43c88090f65 0x102c06282cd118e))) (q (q (w 0x14144a284b1079a 0x1f2c0a589c9107a 0x24ac2a0885d17ee 0x19f448f88dd09a2) (w 0x1b6c326865b0cf6 0x170448485d90dae 0x17a42f28c37115e 0x2372404c6e9188e)) (q (w 0x2514291848112ea 0x4d4612885d0aa6 0x10b421483af074a 0xebe05f89490aae) (w 0xeba62ec1950385 0x202462388af0b82 0x108c214842d187a 0x1a0c1428c58875f))))) (q (q (q (q (w 0x202462e88dc9013 0x7140e18169118e 0x14444b48098b82 0x31644c9880898b3) (w 0x30dc12783af1256 0x10b461e88af0b82 0xebe62384230852 0x6540b48993037d)) (q (w 0xb3446e88c71013 0x170412783af058e 0x264a1d7c8af188e 0x2b442c34c598b82) (w 0x31ee0a580be95a3 0xebe1d784d11256 0x6fc0ca82c711b9 0x1704127816918b2))) (q (q (w 0x311e62383af115e 0xebc62382cd118d 0x311e2ea8c44875f 0x17a424e86830cd5) (w 0x320633b82850bce 0xeba52fca5f03a1 0x19e436b43af84e2 0x32c634486a4995b)) (q (w 0x20f2618c73f1861 0x1652662c9451a36 0x7d4664c5971a9a 0x222a669c5e70bc6) (w 0x2fa445c0110096 0x337e09a8cd5859a 0x2f2670c4050189 0x1f9c39981c500a2)))) (q (q (q (w 0x2fd449a81690d0a 0x2a0416888af1822 0x93c09a8cdf118e 0x251266fc3af127a) (w 0x336446e894916ba 0xeac1d182c7195a 0x30dc2f185e50bd2 0x2fda61bc3af127a)) (q (w 0x33860a58ce10de6 0x33841668c37118d 0x30de48f8cdf10ba 0x247c61b84d11255) (w 0x30de1d7893d07de 0x17c2688b4f1255 0x16d266fc3af127a 0x31403781b10b96))) (q (q (w 0x1a04268892b0296 0x24f461b81fb0bca 0x17946498cdf075e 0x30dc1d7893d0bce) (w 0x193432d84e89927 0x63418385bb107a 0x1c340b481bf0522 0x30443f389350e66)) (q (w 0x13445fa892b0d0a 0x22bc46e827b128a 0xb4416388c7184a 0x324c16683ab0746) (w 0x24f412785e70bca 0x333a1d1cc37075e 0x24f41d1891f0cfe 0x2fa1d1cc37075e)))))) (q (q (q (q (q (w 0x280442e43ab858e 0x25240628117026e 0x2fdc37686e7128a 0x23c412784d11256) (w 0xfbc48f43af8746 0x16cc0e681cb075e 0x179c2f285cb0b62 0x24ac0a480bc97eb)) (q (w 0xfbc48f84d100da 0x172c2d88bf504ee 0x179c0fd85e503ea 0xba41514bf58746) (w 0x3264169876d0722 0x1a1420a83af0fce 0x9dc2e2848d00da 0x93c0fd81f5115e))) (q (q (w 0x25241a2865d0c9a 0x23c434088dd0cf2 0x172c268892b0746 0x19fc48f8c11126a) (w 0x159c0894c1197ea 0x2d74257885d0abe 0x1bb41678945118e 0x9cc5fb83af0116)) (q (w 0x1344495842903f6 0x196c32683f300de 0x25240fd81ff06fe 0xe8c34088dd0cf2) (w 0x19fc48f8c110b96 0x30440378b3f17ea 0x19fc48f84d11256 0x12c53943af97ea)))) (q (q (q (w 0xe54090885c8097 0x304609e80bc97eb 0x30de14282c31125 0x324e09482731039) (w 0x178c2f4866f0d71 0x25c455382aa99bf 0x33863f387db0eb6 0xbe44a2855b1079)) (q (w 0x13222adc8c705f6 0x1bc4bd4d019442 0x1b042af86ba9a3f 0xe444a982e9128a) (w 0x23c412785e30bd2 0x24aa698c5190746 0x324e1d188f11926 0x34e64a282fb118d))) (q (q (w 0xba417c82fb1989 0x1b7a662c5e30bd2 0xac269fc9490a9a 0x34fc42e4d4d8982) (w 0x17a419c8343068a 0x83c2c34d3f8bca 0x19ec4a4420b8416 0x1e2269fcd3f068a)) (q (w 0x45c05e4d61967a 0x24d42df88331ae3 0x93c0378cc5188a 0x353c46383af127a) (w 0x24d26bbc3a311e2 0x20c26bdc5bf188a 0x20c62f285e90cf6 0x20224d4c9a90721))))) (q (q (q (q (w 0x1b420948098b82 0x9f413f8af29aff 0x6545f68a489b0b 0x1f6c50e87e70eb6) (w 0x146456a885c97db 0x12743418481135a 0xf9c381878095ab 0x8414184c108ae)) (q (w 0x6fc15886cd0072 0x34bc62e8a4917da 0x1d6c3448195068a 0x1f6c4b887e70e66) (w 0xf12010c5c30d0a 0x10346398aed18ee 0x14ec1c182be8073 0x7fc0fd8b9f051a))) (q (q (w 0xf5c3c444578d06 0x115c3c48a7907e2 0x1b14448803907e2 0x1bb44a2802111ba) (w 0x178c13b84910c6a 0x24ac0fd81f50bca 0xebc49e8d77115e 0x242412783a311e2)) (q (w 0x1941fe84128073 0x1961d784290012 0xebc21483fd1afd 0x21e461b88c688af) (w 0x2bec1e68c45126a 0xe4032845700b6 0x1f743d6802111ba 0x18d437689450d0a)))) (q (q (q (w 0x178c2f2892b0922 0x7d413b824f1212 0x35dc45785c303f6 0xe8c47883af127a) (w 0xe6268891e8043 0x2a5454740658042 0xe5441e833916da 0x23c41278117025a)) (q (w 0x237422bca430746 0x170c3f38bed0eda 0x23c41d7893d115e 0xe8c0fa8d7704ee) (w 0x35fa032c06503f6 0x296c42e806507be 0x123c34287e70eda 0x7ec0fa8277049e))) (w 0x24f46bb88af0b86 0x841d188f1075e 0x43 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317776298909169624835092882556359134184931999748),(1,140204712976574),(2,1384608),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(16,1058473467660517503),(23,125355601207437),(28,15772336225),(29,59488956659663841706005026728650768388),(32,1468220762757849127),(36,113260906021007),(37,5152281744856110891827563379024007),(43,140202833838287),(48,8523422683936004055175),(73,38884340957047103400135936313234882695),(74,1491011),(80,67),(81,1044962122244219013),(102,1753254225954763819422961832527388271059811970501207703556),(110,1876188),(120,8191295734861366821023),(130,232751467765222564116929134614),(131,107598382910851807147368453),(143,711654512695975969),(146,631419243840446821342454792354),(156,1148524020469325969),(167,1612345298226036774),(168,1612349146651205670),(169,1612345298225651719),(170,1148544913740587177),(171,12349415557),(184,10773348923201055662084),(190,15100879007),(192,1153060609606852796),(193,810742502202318980),(194,1026919682631073957),(195,1026915284316102788),(196,1026919682362613892),(197,1026919682631049348),(206,10847144907794660253702),(207,855785096552505513),(210,8560118013149324804231),(216,819750800968704134),(217,1035927981531660455),(218,1035923583082487942),(219,1035927981531652230),(222,4685909879624235917343),(232,123158255804585),(234,38388006895667805359087654),(235,262463237744553761983627837444),(237,1153045214430617760),(244,1697890048424689700),(245,15369732306),(246,1806001728584532012),(261,13134550210374361653293),(267,1153052362061512877),(269,131401304367238),(276,886458763716739078921877053478),(277,114861087508177387602190381),(280,1396146124410445839),(282,1802445),(284,128452426897000134244352014),(288,77380661420849018577494191),(291,9445872504003465158832),(293,108313439240333),(303,32038895664264827462058000),(332,15100879005),(333,103366442524836),(334,77077654945955001257967776),(338,1139534413736353954),(340,1153060608197230779),(346,104465954168998),(350,1107989974287311029),(357,25233776741),(362,589428544610069734352581354115625377890313),(364,126035017979635242799349786),(368,12953518237),(369,1153061709118496990),(371,9224227824150620070042),(378,1711436584052023325),(388,2535603289261842429467073706270749),(391,8633945525139679756445),(402,1499305),(403,1153060607593193645),(408,1135012671898681500),(411,1802309),(424,14093884496543291498527),(429,2941281),(431,8633945526239057166495),(432,9408893426020367302818),(440,9408893424920318804130),(443,9298023808193663434908),(448,1144019871287656606),(450,1035950524204638342),(465,15772164273),(469,12953510048),(470,14430027959),(471,15772475569),(477,41875631349641538574579999745504739484),(478,1031425482020004004),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(487,178125984538628),(492,77380624464302782478155950),(497,108202698242201285713911815),(499,1468220762757849094),(510,1035945575865442438),(523,468429893160960036),(524,16980345047),(525,15053020595190753755202),(527,923326993851793540),(530,932334193106534532),(533,986377388634980484),(535,119860593524899),(538,37480722203630075017445425),(542,9039940542241825022120),(544,76775091584784699926102177),(547,1144045712428351662),(552,13208337187768711651407),(555,6490952969973513774238023017439336),(576,14899929271),(580,140752589668497),(588,1783494729120989230),(589,1801489334743490578),(595,9224371956933029240979),(596,115461003100307),(598,1802436),(602,16846323932),(611,14899929286),(614,14899929295),(621,126941712488478997090025498),(627,15369732311),(628,134155519803549),(635,262472305979671133941301526556),(653,122408425186410819356295234),(654,1144031963700273247),(655,38388006873161902185701407),(656,1108013067185807526),(685,5071206586987383211952010722549821),(690,1876115),(701,15436906723),(708,2072795),(711,37480722140567033904218156),(716,1062977070777794724),(719,28318010464902690997973752619012672195767316824068),(726,9445795942258902958247),(727,631425893670486598187381924002),(730,1071984270166769830),(732,13208364209366676987945),(760,1639370194458083372),(761,7383678546517717019819654160678953),(769,1135037413527748780),(773,1648378493358686254),(774,1648386740299874350),(782,767606847874518221259964399634),(783,1144045712428294318),(801,1720444882952806462),(805,32039854985043497856811012),(838,17114521807),(841,11363649242107861958661),(848,1022576255403432186992226877477),(853,69521167673649961752740008),(856,9371954918371362455710),(863,1153060608667254972),(865,1098984424568430770),(873,14094388902452215398462),(877,1153061708313116862),(878,14093884498192089202719),(891,1751936540138848260),(892,16980386007),(893,1787965337157812228),(894,886396201694690895436865437737),(895,1751958533056086060),(896,1823994134176776196),(897,1842008532686258180),(898,115460868882579),(899,15385147558008749203476),(900,12655038443398636167190),(901,8302039248048467902494),(902,3547445),(903,9445602263833815408807),(904,26296534901074886576562205),(906,101167217836179),(907,3252503),(909,1008926177124515936),(910,3547421),(911,123709958095008),(912,3547423),(913,1071984270166614182),(914,3252517),(915,51177306242105847302383458256748167174),(917,252559716987521837668862312452),(918,9408979023553500029150),(919,9445881522747390484639),(920,3481897),(921,3547433),(922,1769972931565568044),(923,864795044384989340),(924,1783483730447679532),(925,14499618272979467206722),(926,1819512527466643500),(927,1842030525603495980),(928,14794766178158820032578),(932,9224480056518695641235),(933,15369781412),(935,1026940575633997924),(936,11806208974138932330527),(938,3137847),(940,140754468741308),(941,3547447),(942,14942340130748496445506),(944,20771682440423528494610438377968091180),(949,74357719601440899483492518),(950,3547457),(951,3187015),(952,9408974512256620175567),(953,77078356151936474907336882),(954,122060220211335),(955,3318085),(957,495453140528414758),(959,3318087),(961,126035018123768025208995866),(962,1878068121400131634),(963,14610298737421724516418),(964,129202415255684),(965,140204712927394),(966,80273342496875),(967,756685010740740136),(968,3383639),(969,8302025739450421870751),(970,140754468831452),(971,12148088992),(972,1310855),(973,14765260933),(975,1026900988382969956),(976,864771401797632064),(977,1648378493358686257),(978,1134987379439861884),(979,3514721),(980,1143994578694602878),(982,3416421),(983,13154820275),(984,1148544912331382946),(986,53498768002128574111096840),(988,1616862093402554430),(989,3481959),(990,140754468741181),(994,210015244607582),(995,963850593599782998),(997,15101075613),(998,819735405523927094),(1000,1035908187637710950),(1001,1860053722890649650),(1002,1008886589873487968),(1003,810728206269186100),(1004,657604719426961424),(1007,3121529),(1008,3137845),(1012,8634116662475946909868),(1013,4612235510912603635741),(1015,100615985537171),(1016,4685941404820822032415),(1019,1153045213624926303),(1020,12349341829),(1023,77077654905422054855901346),(1026,3137640),(1027,128107534672053),(1028,3800484172986658979881),(1032,1099003665753481394),(1033,1711493763489046588),(1042,135802304004277),(1048,1153061708111814871),(1049,468410099401359392),(1057,77078356106882335416688802),(1063,1157564205609975989),(1064,711649014467035166),(1073,633901773896631307477961785506),(1075,31133566403654604560826376),(1077,990893085239427240),(1079,126459138875433),(1081,12953395360),(1082,11474167581912007573536),(1084,107598235332395619655786537),(1085,8634058124478226407589),(1087,140754468380829),(1089,127006882168968),(1091,1144006672785416293),(1093,67103426665348848495616135),(1094,1396163716931960851),(1097,8412544059460740776068),(1099,123708011643016),(1105,107598382910851808959569961),(1117,126034354072493372836585513),(1127,1107986125593821247),(1128,15503990919),(1137,9445881522749001441487),(1138,9003074085041039106244),(1148,139103321735302),(1150,1134992872366907445),(1151,9003056068993060544676),(1152,51177427936563469212387987541813526534),(1153,70126147096801536703266948),(1154,15369633928),(1155,70126220762173494038659208),(1157,15369773192),(1158,9408965508355497320607),(1160,15385071003414905503780),(1161,968375087236456583),(1162,125909181988997),(1190,11806208974138932199455),(1191,11806208974138932191261),(1192,123159665098806),(1193,1720444885033271358),(1194,14093884498192558907423),(1195,981890832444645522),(1196,1148536116574019782),(1197,3383607),(1198,14093884498192760234015),(1199,3416445),(1200,1153061708313116883),(1201,16980345042),(1202,16980345051),(1203,115463853326531619990200342),(1204,1396149973036736534),(1205,11437373172956055117855),(1206,1153061709319864540),(1207,140202632470738),(1208,3383679),(1209,3137917),(1210,4686036001856560750623),(1211,15101255887),(1212,16376283269),(1213,123707407458440),(1214,101709120962600),(1215,106115221414024),(1216,13208364209916567396422),(1217,106114214781064),(1218,3137913),(1219,9408979022452780179644),(1220,37783433354935644885319712),(1221,13540387581146570522690),(1222,106113677393950),(1223,6789014361455290810398),(1224,140752589668572),(1225,2433128),(1226,1148557007965921461),(1227,9408852909568585900192),(1228,968365188880334983),(1229,2548021),(1230,2287643992259098345492),(1231,1148519072331612319),(1232,9335151507164830122180),(1233,1139544861714456802),(1234,101709120978984),(1235,633896029395852146902847193247),(1236,1391648023146627120),(1237,15503909074),(1238,1108009217821393055),(1239,134155519803597),(1240,9445881522748867313852),(1241,14765670581),(1242,14899929223),(1243,14093884496543291547703),(1244,3137857),(1245,1026943867390058592),(1246,869283249371987996),(1247,2629943),(1248,11437553330685045162015),(1249,8633945523490613698722),(1250,9445602263833614033056),(1251,633901471222454571343560442028),(1252,140752589652128),(1253,1387138925356941332),(1254,1153060609606779068),(1255,262470492037476332793191841836),(1256,9445602264933595545769),(1257,968383332164452484),(1258,9445872513898734166197),(1259,9445881489759491457183),(1260,810736454149341236),(1261,3088693),(1262,12349341831),(1263,77077654905422054654574754),(1264,855785096552456327),(1265,11437373174605322534943),(1266,114362498031749),(1267,17114521759),(1268,963872030854643752),(1269,10671595656),(1270,16980263069),(1271,756693258620698654),(1272,101708449873960),(1273,127557107761288),(1274,1053947328648847525),(1275,3416373),(1276,101712006660136),(1277,1153060606586618013),(1278,11437553318590417354774),(1279,1679517),(1280,38388006850631808615448607),(1281,810736450055700532),(1282,963858837386477632),(1283,8560158546095726952584),(1284,88521222914112),(1285,88521222914078),(1286,1044936279962443912),(1287,3449209),(1288,3088705),(1289,2629736),(1290,127557309087913),(1291,14765711541),(1292,123709488013469),(1293,15100780680),(1294,3383655),(1295,1720444883154198590),(1296,116010826260646),(1297,9335052421375286984858),(1298,1153045213624926301),(1299,1153061707440586911),(1300,9371806280889343991966),(1301,2576128491667288936085707345477676),(1302,140200686051509),(1303,9445804950007913750725),(1304,77379886544987041975279776),(1305,1153060608667254963),(1306,106115221397640),(1307,118209849516195),(1308,869295894495019144),(1309,19647332235249081842450464),(1310,37783433305389451108974621),(1311,563017030610681916),(1312,14020088513049399828509),(1313,1310865),(1314,1711489367120257146),(1315,38388007008281438160666684),(1316,11437553318590417354790),(1317,135254830178519),(1318,38385793119740276106379296),(1319,38388006873149807692054560),(1320,16376365275),(1321,127558718603428),(1322,127557107744904),(1323,15570935944),(1324,274854729019115366590001463342),(1325,11806488217657465503775),(1326,9445881522749001547998),(1327,106115221594281),(1328,1711498165360763002),(1329,9335106447525834768546),(1330,134154513055837),(1331,127008023134406),(1332,1387141674270367780),(1333,89464347758918367367462917),(1334,76473561146694288360972484),(1335,1396149973036736550),(1336,9335106447525364908189),(1337,628940642424331266672850886798),(1338,5152341179579961632289023730294946),(1339,1950094376940568624),(1341,89464348029142593159110694),(1342,8560329705973257527462),(1343,11437553318590417379366),(1344,12953518239),(1345,9408979012007553851551),(1346,19647332235247982129479712),(1347,19647332235247982129446932),(1348,77380034150470326601253037),(1349,633901471222454571343560704204),(1350,1148555905367113890),(1352,14020088513049064480837),(1353,9002880406064719110308),(1355,15235514564),(1356,940942028867007175288410374204),(1357,8633945525140149616802),(1358,9408830389920510238877),(1359,9335151507164830122148),(1360,7748194942241065255946334895611948),(1361,1098979476296319149),(1362,1098981675319459891),(1363,1720444882952634419),(1364,9408947493956786569375),(1365,11437373174605322436639),(1366,9445881522749001547966),(1367,2150128559605231334346751075393563),(1368,1396146124611698710),(1369,16376283229),(1370,11806479192865823432736),(1371,8117414157133750182035),(1372,1711436584052031539),(1373,139102315258013),(1374,8117553784115428581533),(1375,11437274089915827929119),(1376,16510599383),(1377,9298023808193998979227),(1378,140200014946463),(1379,12349415584),(1380,11806208974137992675345),(1381,7084252354570109820981),(1382,623995531359238163929329189020),(1383,13135072631779830308962),(1384,267426484283635801780595769380),(1385,16376324292),(1386,945857222707936097189965545537),(1387,14093884496542821785631),(1388,13134568226422339821604),(1389,1153052362061488304),(1390,9445602264933327036576),(1391,1153052362330087600),(1392,314470321470415540720478142508),(1393,1153045214564835488),(1394,9445746393866908729503),(1395,1607853794636169276),(1396,9076811512392852299974),(1397,135254360244371),(1398,118210789040275),(1399,9408965512753745215647),(1400,633896029395852146904256495776),(1401,2150190453584585897409895756611588),(1402,1153045214095073440),(1403,8117414164280978440349),(1404,519972560299795235629690440237428496515116),(1405,127558449922184),(1406,14905446628855839596585),(1407,9002839869819446362245),(1408,14093884498192089145375),(1409,1153045214430601376),(1410,9445746396066401747101),(1411,9372081014208897974367),(1412,1605725),(1413,77378373754333815083688096),(1414,15237906878391454023718),(1415,1507463),(1416,9076843046387410083975),(1417,11806488200064943783967),(1418,15101116585),(1419,1153061707910340784),(1420,1022420481855627428),(1421,1013431976714690720),(1422,342311506240749574),(1423,8781690634858913120422),(1424,14430011573),(1425,9408911461862038323366),(1426,3456759802610970310560007358970267057571020804),(1427,1711437685778513980),(1428,38388006873161902521286687),(1429,8265145769249180598430),(1430,9445881521099733713007),(1431,135252212621487),(1432,13208364209916567396390),(1433,1044962121102721159),(1434,140202833797330),(1435,1139537163991171100),(1436,14094467253),(1437,77078097870502242115002530),(1438,127556637491333),(1439,127008694124680),(1440,8412679160296561352741),(1441,9445602261634725044384),(1442,1724914395572043808),(1443,9335106449725394895010),(1444,1135011022027219100),(1445,134154512572549),(1446,1720444885033402430),(1447,127008693616775),(1448,14093884498192089227295),(1449,9297978754048064987190),(1450,77380661402821425928437922),(1451,8560329705973257527465),(1452,9297978755151536250903),(1453,1950092727203282966),(1454,4686035992508094652447),(1455,9408893443614701092999),(1456,77380587633871627382128813),(1457,11437553330685045284895),(1458,468407350286786580),(1459,1071984268623061157),(1460,16376283205),(1461,468410099535675424),(1462,3837215530447645442077),(1463,4685941404821627338783),(1464,114362498228360),(1465,11806488200064943972400),(1466,9445881513402145570985),(1467,1144014365272825887),(1468,3837215534296405893149),(1469,1035953270835454006),(1470,810733703222796349),(1471,63777626210742465494925444),(1472,1153045214564942031),(1473,262470492037476332790507159556),(1474,990891434696556676),(1475,11806208971390018904093),(1476,633902377658542324192136994978),(1477,1135008822265348150),(1478,11400574283493642354724),(1479,134155184259141),(1480,1720506457818873918),(1481,126035128867289459990429732),(1482,13134824931601100324932),(1483,1000352269719158943043713048608),(1484,9445881522749001416894),(1485,1098981675722277045),(1486,122060220809399),(1487,122060220588179),(1488,118209647952019),(1489,968373436358566035),(1490,9076870067985174945958),(1491,1396149973036482579),(1492,13909313432329279275016),(1493,11363649242107862130708),(1494,1098981675319574565),(1495,9445872510600199241915),(1496,108202698242201285109932073),(1497,108202698242202934377373737),(1498,14093884489946423025695),(1499,140202162667727),(1500,16980263117),(1501,981897982156210240),(1502,14094708658021262041135),(1503,11437229051169969717255),(1504,1144034165945630846),(1505,9408708775685859311775),(1506,1107991623957405877),(1507,8560118009301034123397),(1508,1071984270166999255),(1509,208924121587772),(1510,118211393142943),(1511,1711436584052072507),(1512,14094344325),(1513,1720444884831576111),(1514,9408979022453853921468),(1515,10921215642751927107592),(1516,1396185707433091110),(1517,15503966423),(1518,122060220399751),(1519,1107991623957405874),(1520,116011430297783),(1521,139101174423733),(1522,1148557009711120606),(1523,5172633493308538258687149508755618),(1524,1603340298196131876),(1525,19647258425752038611853334),(1526,933445176853336168330711982121),(1527,11437229051170506792998),(1528,1040432681274720425),(1529,13208337187768711176199),(1530,96722736250507049266823216),(1531,140753260839137),(1532,9298163434072474353694),(1533,9445881511203122577584),(1534,13134568226422474448964),(1535,1720444882952659003),(1536,13134568226422339960883),(1537,1153061707843354814),(1538,1071986469256954001),(1539,105565331554464),(1540,140203236540631),(1541,1153060608600219836),(1542,134155184300228),(1543,13135104156977221902372),(1544,10537279624),(1545,11806488233050628382752),(1546,108312969494662),(1547,1148555359436914878),(1548,1148557009576755388),(1549,1148557007965880501),(1550,1720480069539807326),(1551,14429184071),(1552,14093884496543492988990),(1553,9298258014618626179228),(1554,140754468823228),(1555,3088743),(1556,9445881522748866920621),(1557,9076870067985376362662),(1558,1107989974220161063),(1559,70730204196258027511496836),(1560,33551602663459632861003820),(1561,74357719614951701184036964),(1562,1148553160413692070),(1563,1026921332502495364),(1564,9076843046387410460847),(1565,140204712566957),(1566,981902380337037398),(1567,9408947493957323702462),(1568,118211594346631),(1569,11437445230550093045801),(1570,15772483813),(1571,15772459177),(1572,15237582613718174720022),(1573,77078097852481246535712930),(1574,1860056473280430142),(1575,13208332683068297371689),(1576,1099008066820260036),(1577,1044962121573073032),(1578,14899929159),(1579,127008023117960),(1580,163284389765161),(1581,1153061709319864545),(1582,89464348038150891925479432),(1583,2941239),(1584,1616826354777866278),(1585,8228216242957416915008),(1586,1053948428160475298),(1587,1098981675520925859),(1588,1130537659238097060),(1589,19647332235249081641074710),(1590,14429888645),(1591,1108003719927685279),(1592,1044949476047986823),(1594,609136625549358428175966994566),(1595,127556637565063),(1596,127557309087877),(1597,15101075640),(1598,1040453574143000708),(1599,1720444885033402462),(1600,129207046168757),(1601,9445881521099733713071),(1602,140754603188429),(1603,1098994320173080740),(1604,16577888476),(1605,9445881514501254799550),(1606,11437445232199360462895),(1607,11437445226701466550279),(1608,140202431144134),(1609,1058469069614030881),(1610,1148553160413692102),(1611,14020088513050138124341),(1612,108313439436965),(1613,1153045213557817503),(1614,140204712960220),(1615,5172593872878760172899240877768864),(1616,633902378470239620021729198242),(1617,1720497661725851710),(1618,9335178535360133865692),(1619,633901773896676344572874629252),(1620,16980385988),(1621,1153060609606852828),(1622,9445881521099197178046),(1623,9408893446911222489250),(1624,1711437685778645084),(1625,9445777926760882086064),(1626,1107986675685277831),(1627,9297915703655429546024),(1628,13135149190774271000644),(1629,855785096552505479),(1630,76473192036147686804832416),(1631,31434469625423263170797585),(1632,7342560826347343609896),(1633,950348591616041092),(1634,129196978839605),(1635,1157564203729944616),(1636,604186074354943536044875022504),(1637,103366442524850),(1638,9003074085041173471396),(1639,16510542022),(1640,120957823156389),(1641,9003069581441411481768),(1642,12953493664),(1643,69520245219352135804977286),(1644,1153060608667295932),(1645,1153051262550024368),(1646,140752589668512),(1647,140754468823260),(1648,13909417040410885677094),(1649,9002898420463295701126),(1650,1153061707239112879),(1651,1153061706232479903),(1652,9076870068535266394319),(1653,1802373),(1654,16577691858),(1655,122060556394706),(1656,1148524020201087142),(1657,486445941139456068),(1658,495453140528414790),(1659,16376357019),(1660,15369773189),(1661,1153061707440578750),(1662,1148545463832297679),(1663,101167217918116),(1664,9076798001592225161382),(1665,2941032),(1666,8523251547150365376678),(1667,1876178),(1668,1876183),(1669,2924648),(1670,38387231988294922868613149),(1671,8818588628804915822788),(1672,12953395359),(1673,9408911461862038323398),(1674,1148545463832068262),(1675,1507497),(1676,1581225),(1677,1139548160517439645),(1678,139103322128580),(1679,123707407540383),(1680,16980386002),(1681,135254360342735),(1682,1302673),(1683,1153045214430232721),(1684,99517145014417),(1685,16376283341),(1686,11806208975237504303121),(1687,14093884498192558989367),(1688,7748672823973226724963332161265726),(1689,15101173956),(1690,122060220784775),(1691,11806353092075787255839),(1692,1135036310793756733),(1693,115457101809195093984813111),(1694,1387141674270367764),(1695,1058464114294644791),(1696,11363487112521276694548),(1697,11363757335096190189604),(1698,16980304077),(1699,16980304029),(1700,1044953324808372359),(1701,16376365203),(1702,93695256293359970259755046),(1703,1482921),(1704,1892567),(1705,38388006873149807557795872),(1706,8560118008751278293128),(1707,1153061706366836926),(1708,1044962121103302852),(1709,1400686560898859058),(1710,15503909011),(1711,1153045214430601409),(1712,8671014658618489372806),(1713,127558718456006),(1714,15369691343),(1715,1044962121103302792),(1716,11806353092076257116189),(1717,12147966099),(1718,5192923331761572821935160869372066),(1719,14020097521897922011165),(1720,1114145),(1721,15385147558008279416877),(1722,101165741252744),(1723,129208186970281),(1724,262470492332655769768214151186),(1725,129208186380391),(1726,4612154428526923341853),(1728,11806208975238779363357),(1729,1071986469257355440),(1730,2150190453584401461496005454520324),(1731,1013406682913554568),(1735,1098994319904645284),(1736,15101001887),(1738,9445746381771073061040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724502,get4 s2724502 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724502 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c66981691269 0xad415f82c30caa 0xde45fa4065915e 0xe8c478824f0672) (w 0x124437386348983 0x290a3c0c5e30bca 0x93c69f8395022e 0x29e601c83a311e2)) (q (w 0x237433e84c100c9 0x1db412781bf14f2 0x170c34287e70e66 0x24ac1d7893d115e) (w 0x9dc01089490f02 0xe8c0fd81f51aee 0x9e46a188c6951f 0x19415a82bf0586))) (q (q (w 0x65446e867d0982 0x25143b6870d151e 0x18d434286e10fce 0x178c2f285c3091e) (w 0x22bc1d7893d11e2 0x844a487811256 0x7d41d18d7704ee 0x19ec01c402183f6)) (q (w 0x130453c88dc80cb 0x1f9c3b680650dae 0x7d40dc82770d0a 0xe8c0fd85e50bd2) (w 0x82032c0210b7a 0x19445784c18bae 0x1e06180883c80cb 0x196010863100c9)))) (q (q (q (w 0x8236fc5410dbd 0xd0c42e4a798c62 0x1b6c33e854111ba 0x17942f483390dae) (w 0x1f9c1808a76951f 0x27242838685107a 0x9dc62d8149128a 0x93c2f181fb03ea)) (q (w 0xe8c4788a8f0b7a 0x29e401085d714ef 0x2372032c0651256 0x29e619c8345056a) (w 0xf7c54acbed0d09 0xebc49e80210b7a 0x22bc47880651292 0x2fd626084c70746))) (q (q (w 0x146462dcce10d09 0x1304457819517ea 0xebc49e80210b7a 0x23c40328949068a) (w 0x1aec69c44c18746 0x132468086530586 0xba434185e30bd2 0x132c2028c1097eb)) (q (w 0x254c4a286bb0ca6 0x49c41e8bf50a32 0x178c2f48ae51256 0x25c426088dd0d06) (w 0x18cc31882770fb6 0x45c01081fb03ea 0x93c1c882e9072a 0x1944a483a311e2))))) (q (q (q (q (w 0x34c2608c7e70eda 0x24ac5fa82bf0caa 0x304442e838314b6 0x23c412781ff0722) (w 0x237434180651292 0x25c43f3876d0982 0x7ec1d186310fb6 0x115c42e4bf58042)) (q (w 0x7d413b8bf50696 0x23c401085bd03f6 0x237403289490746 0x115e3f3876d0982) (w 0x1954142855b1925 0xe8c47885e30bd2 0xe541c882bb05d2 0x1db422b81d914f2))) (q (q (w 0x23c4010824f0fce 0x1a0c03289490746 0x16f434284c111ba 0x1d6c6a641d98042) (w 0xd143f38bed19c2 0xc0451f4457832a 0x141441e89450d12 0x5242b984ed0a0e)) (q (w 0x13062de84d11256 0x7d413b86310c66 0xe8c478802103f6 0x76448f80651292) (w 0x247a010c0210bae 0x31dc31884c1075a 0x23c40fa8277091e 0x6d402681b30746)))) (q (q (q (w 0x19601083af03f6 0x1940e681cb0181 0x1b9c41840658042 0x1140e681b48397) (w 0x6cc02683ac839b 0x13426541d9836a 0x13065768d608747 0x13041ef8d03029d)) (q (w 0x311449a83a3036e 0x12740ec81cf1af6 0x7340c6893d0cf6 0x25240fd83af0042) (w 0x73c53b41cd80ca 0x134449586e717ee 0x252401081cd123e 0x1cfc3e7402180ca))) (q (q (w 0x1a2435340658c1a 0x73e02f8788839b 0xa421d7c3cd1611 0x9f414844c182d2) (w 0x18ce14082aa8ab7 0x53a3e7c6ff0f81 0x1bea418c19707ca 0x1b7a51fc7390326)) (q (w 0x141466f46df86f2 0x17942f486de94ef 0x20144a945e98cfa 0x67439a87288dbf) (w 0xd2419f873c94f3 0x207409183929613 0x25143768a7697eb 0x2d446c8885c97ef)))))) (q (q (q (q (q (w 0x2fdc34287db12e2 0xe0a608c2c311e2 0x247c34182bd1b22 0x7fc0fd82c31822) (w 0x1b404542bd8d8a 0x10a40fd80bd0086 0x1b1409b81fb14e6 0x34bc580885d0a32)) (q (w 0x237434287db12e2 0x10e5fb88f1057a 0x34a405d805d0115 0x29cc167842903f6) (w 0x18c63e4c1183f6 0x2fb4045893d017a 0x131c45783df0096 0x224409b8a731822))) (q (q (w 0x1464362842903f6 0x23c415e88dd1a5e 0x2fdc34287db12e2 0x24f2025c043123e) (w 0xf7c5f68a7397b6 0x23c46978519098e 0xaf446e8043123e 0x2fdc34287db12e2)) (q (w 0x10c3cb88ae8087 0x5043c08b128087 0x12c42e8043022e 0x1a143f3876d11e2) (w 0x1bcc56f404397ee 0x10c01085e30bca 0x14ec4aa885c8087 0x58c579404b8a32)))) (q (q (q (w 0x17640e281c302ce 0x2fdc49541c59212 0x1e0603e8100857b 0x24f44aac681057d) (w 0xcfc0e181c5031a 0x1ccc3b683910672 0x20720e2c6850fce 0x71412d8af39a4a)) (q (w 0x26c14680bd00a2 0x217409b82fb0f12 0x1a143ed897116a2 0x7164578043118e) (w 0x176414b81631201 0x1643c049019212 0x240407480bd107a 0x7d41cb83910692))) (q (q (w 0x108e01b84ed0846 0x96c40e80590179 0x1c343b681c50846 0x257c17d8b270fce) (w 0x2d4442e81370fba 0x231c34287db12e2 0x1e6c16488af0086 0x257c17d8b2709da)) (q (w 0x2d4442e81370fba 0x231c34287db12e2 0x2d4442e8d910086 0xcbc34287db12e2) (w 0x10c0fa81ff0d3e 0x71649588f1057a 0x25c40e28ad5123d 0x24ac34286890fb6))))) (q (q (q (q (w 0x13da0e2c2bd11e2 0xe4c22c84d501d2 0xd146978b650d9a 0x2c9c21d81c511ba) (w 0xaf434482fb0d4e 0x1f6c3b6895f12e2 0x23c434287e70fba 0x10c46389090bb2)) (q (w 0x1bc453b41c59256 0x108e0a583aa857b 0x13b40b480dd1269 0x1bc468888ae8de3) (w 0x1c3434486a90522 0x1a143ee895f0fce 0x25145ae885d04f6 0x237402188c7057a))) (q (q (w 0x1644f546f18846 0x33c018824b0f12 0x141c25680ff0202 0xc1c41e878183ea) (w 0x2d7442e86f105d2 0x231c15e89450296 0x1bc621188dd0086 0x24d420284030b31)) (q (w 0x131c2f1816102d2 0x7040ca8a728f37 0x1ccc05e80510f36 0x10c46386850fce) (w 0x10c43988ae8087 0x2374378891f0096 0x1a143ed89710846 0x7140a582bd128a)))) (q (q (q (w 0x12442d640439256 0x6d412d881d0dce 0x7ec02880450386 0x22bc0c680210bc6) (w 0x7163718a768097 0x19f4060804b0575 0x23c434287e70e66 0xb0c68b82850586)) (q (w 0x49420285b2857b 0x207412d8c5d127a 0x22442f281f500da 0x1bc602885e703fe) (w 0x6541998bad0381 0x19e4257893d0a0e 0x12c378865b0cba 0x1ccc0ff81f500a2))) (q (q (w 0x23c40e286850fce 0x19dc45782bd11ba 0x20f4180894e8097 0x1bc609b814110ba) (w 0x2374378804b0179 0x1a143f3876d057a 0x12e47881c5128a 0x25223cdc5cb0b65)) (q (w 0x1e5c49580430096 0x1db415e88dd0de2 0x7144a286850fce 0x23c402189491256) (w 0x12c0a58cd48097 0x124431d404b9256 0x179412d881d0dce 0x2a3a15ec0210bc6))))))) (q (q (q (q (q (q (w 0xaf41c888918dce 0x1a143f3876d05f6 0x24060a080be857b 0x22441c949098592) (w 0x22bc484883d0232 0x1a143f3876d057a 0x21740e2894505f6 0xaf646388f10bd2)) (q (w 0x18ec2488a8f17e9 0x21743c0883d0dce 0x1db43ad86f113c6 0xcbc17d86850fce) (w 0x237413d81c5128a 0x17940fa88f1057a 0x24ac01085e303fe 0x12c46380431292))) (q (q (w 0x178c2f28ade8097 0x24ac02586eb0042 0x247a025c0431292 0x10c4a4804b0396) (w 0x17946c140439256 0x16f449580210bc6 0x19042d340438086 0x71605a86fa8097)) (q (w 0x6ee1c881bb14dd 0x72e11782370b4d 0x30b215ec4d10085 0x25e43c445e384f2) (w 0x7622f4c655051a 0x17a415c82bf0592 0xce46a8849d1882 0xaf448f868303f6)))) (q (q (q (w 0x45c521881c8bd3 0x1db41c8839304b6 0x23c445786850fce 0x1c622f4c3250bd2) (w 0x217230ec61d000e 0xe4c090812915e6 0x34fc34287e70eda 0x10c47885e911ba)) (q (w 0x6d22f4c2bd123e 0xad426583a307de 0x7ec3418be1058e 0x1bc62f482bd123e) (w 0x31b40608715039d 0x73e15e891f059a 0xa440b48d091269 0x9ec34287e70e1a))) (q (q (w 0x1bc446e81cf118e 0xaf448f85e90672 0x1e062f48d19115e 0x10c2ab81d1039d) (w 0x19fc61947898bd2 0xa440c6893d02d2 0x1d6c3868a6f1886 0x179413d86850fce)) (q (w 0x207615e891f0bce 0x2fc1cc83a11815 0x2a9c1488169126a 0x1f9c3ed870d12e2) (w 0x252436f8685128a 0x237416386f106ce 0x22bc3c085e9103a 0x17a468c8789118e))))) (q (q (q (q (w 0x24f433f8ba48bd3 0x179c2f2818d032a 0xaac64c8aa48de3 0x7d43788b210cee) (w 0x320446e8d3f115e 0xaf448f87e70eb6 0x1a1446385e905d2 0x23c466288c71a9e)) (q (w 0x7440e787818bd2 0x73e3c080430aae 0xad41b383650aa5 0x10b421482c70902) (w 0x7021b2c0430aae 0x10a60b4857705aa 0x30923c4cd07126a 0x28743c4481d8dde))) (q (q (w 0x1f9c3ed86f10e66 0x7641b2868511ba 0x17640fd89ab127a 0x12740e788c70f02) (w 0xd9615e891f115e 0x20f4183881d1289 0x231c2f482e905c2 0x1e041b282d1039e)) (q (w 0xd960948d2c839f 0x120446e8a9511e1 0xf7c15e891f0a32 0x17660e78949127a) (w 0x193425884030179 0x132433f85d9026a 0x148c42e88af098e 0x146424e896f1292)))) (q (q (q (w 0x10c0e782bd123e 0xb3c0c581de8bb3 0x345c62383d70802 0x7d40db84b100de) (w 0x8624e802103f6 0x174445898306fd 0x2524291885d0042 0x13244b7864d0cfe)) (q (w 0x176424e8481098e 0x10c21681ff03f6 0x73c28c82bd123e 0x2f2401c80428043) (w 0x842de8d7b127a 0x2a0a010c5e50bce 0x17bc35340398a82 0x73e0ca8aaa8087))) (q (q (w 0x7d60b482f9052d 0x7b618581ed0ebd 0x10a0fdc37915dd 0x1bb44e4404385fe) (w 0x172c245840c83ff 0xc2e2e5840c857b 0x33c2216c05f0f49 0xd9c15c45d9858e)) (q (w 0x6bc2db45e5858e 0x1a1c60e82b88bcf 0x56c10045e98cae 0xae415d835d06c6) (w 0x7c53546f18042 0x1d7e16188de803f 0xd423c0c5cb1a29 0x174420643518d22)))))) (q (q (q (q (q (w 0x58c2cf47898916 0x13a2cfc16904f6 0x81c0df481d8102 0x183c2bc8d12907b) (w 0x19f42f2485d8b8e 0x222e0a089c88bcb 0x23d4497842311c1 0xd9c43883709123)) (q (w 0xbcc2ad48af8042 0xcf41a387388ab7 0xaac16b87d2918f 0x2376166829a85af) (w 0x208a445c50d1115 0x1bbc47448f1826e 0x1b8c47449098dda 0x9f43e9491f8dca))) (q (q (w 0x15e43078c2a9257 0xd9c36c49358cf2 0x6542d5493d8cfa 0x1b84376892e8b57) (w 0x252637688be928b 0xef455181590ffd 0x252c3af8675050a 0x84464893711be)) (q (w 0x1ffe2e38594877b 0xeca4c1c0af174d 0x84166814b193e 0x3b4074839294d7) (w 0x1ffe2bc87fe81db 0x8021b0c02106c1 0x8404942018042 0x28c60108a308127)))) (q (q (q (w 0x1fa21afc02106bd 0x844e347e98042 0x29c60108a70938f 0xc3a539c0211535) (w 0x84545430f8042 0x269e01089a694ef 0xdc24fac02113e9 0x8457843718042)) (q (w 0x2a2e0108b469507 0x29d2531c02114c5 0x844ef4a758042 0x3e010800e93bf) (w 0x6200ac0210029 0x845af40198042 0x2a6e0108b3a951f 0x312a431c02110c5))) (q (q (w 0x8464f4aa58042 0x2b7e0108c6495ab 0x210a14ec0210539 0x8465748438042) (w 0x2bc60108cbc95df 0x35b2579c021185d 0x846504b3b8042 0x270e01089c2968f)) (q (w 0x2f9a43dc02110f5 0x842d74b5f8042 0xb5e14082d68043 0x221444c89351111) (w 0x93c0df45af82b6 0x52c41b4ba582c2 0x3c3eb4ba7827e 0x2f261a0873c975b))))) (q (q (q (q (w 0x2f9e00780190f99 0x289a5fac0190f49 0x543e84a278dce 0x2bea5fbc00f0032) (w 0x2eb2605c06f0bae 0x23fa608c019002a 0x2d520bbc5d302ee 0x1e3a457c67d115e)) (q (w 0x26f247fc00f0032 0xdec67249bd826a 0x161a60eca6316ab 0xdec1004c258aee) (w 0x30b617d86ac9857 0x2082617c6450521 0x183c53b4c338252 0x3c00a8bf4988b))) (q (q (w 0x1c9c102839097eb 0xbdc39e47278522 0xc044144c4785d6 0x30be61786a89897) (w 0x31960ae81590541 0x1b6a639c5770b15 0x23c441b4c778c0a 0x175c66d48f19416)) (q (w 0x27be4f788289903 0x30763708c1d1835 0x802649c0690f1d 0x77c64fc26304d6) (w 0x4ac4264ca18bae 0x50441749bd937a 0xdbc1004caf8296 0x175c208436f86ea)))) (q (q (q (w 0x2ab42348550997b 0x5400d4cc59732 0x1e0a669c00f0032 0x153c38d47838d16) (w 0x175c31e4cdb8a8e 0x175c58b4cdf8916 0xbdc0b6829099e3 0x34461468bf09a03)) (q (w 0x202c689c1411485 0x9ac31b4d159052 0x23fa68cc5cd0c1e 0x2e2c56348ff802a) (w 0x2e2e00a8be6958f 0x161a5f3c35d0401 0xd8c5f34d298bd6 0x34c65b7884697cf))) (q (q (w 0xe4269cc2370c15 0xe4269fc6cd0f46 0x2b7c1da4d4397a6 0x2a8c3788a749a9b) (w 0x184c2d94d61850a 0x35562eb8d548c27 0x35b613181a103c5 0x18ea693c6ed1a4d)) (q (w 0x30041564d778c32 0xa1c0b982009803 0x28aa6bdc29f0536 0x122c5184d7f8bde) (w 0x360e6058b150296 0x1cb630d86790e59 0x36262fb83d30b31 0x30426c5c373193d)))))))) (q (q (q (q (q (q (q (w 0x350a6c6c4fb0a12 0x116c1fe4d438692 0x2cc26c9c411082a 0x1f3c2f847b98f72) (w 0x2c545188c0a8f9f 0xdd415f4d978916 0x3666241863e86eb 0x3f26cdc27b13c5)) (q (w 0xf845c14d9d81a6 0x66c0eb43e187ca 0x2e0e13d89fc87cb 0x802483c5cf120d) (w 0xcec5e44d9f8bfa 0x368653886bc9793 0x167a6d1ca1d0075 0x1ccc6d1459f82ce))) (q (q (w 0x5a42c387b30f56 0x2a6a6d1c27b0aee 0x256c16b46278c4e 0x1b5c2348b9885af) (w 0x18442da4da58d2a 0x36a62fe83609b4f 0x36ae00185fd06e1 0x18f26d6c13b108d)) (q (w 0x36a431b4daf8c22 0x36c6577860f0006 0xf4c43d84790c7d 0x165c2ca869715be) (w 0x229c2e289248b2f 0x22143368a9e9b67 0x5640af88650b8a 0xa2c6824a9f8b7a)))) (q (q (q (w 0x28344e181e29b6b 0xaa432f85969387 0xaa62fa866d0302 0x28322cbc8871271) (w 0x171444d488780de 0x2f9c3f44a0d9182 0x2d0e09a8b429b6f 0xaa26dcc5cb1b61)) (q (w 0x6e454f42a98ba2 0x35361af8d4c9b77 0x34626d3c3eb1b4d 0xf4c5364d198bfa) (w 0x36be23c8dae94db 0x1daa6dec3730401 0x1844674476b8d02 0xcac30b8b4699d3))) (q (q (w 0x1704612432b94e2 0x36fe30c8634984b 0x29341c989b9154d 0xdcc6154dc1868a) (w 0x30ae2e38ccc86e7 0xba42f58b8d0521 0x33363808c46971b 0x1ae2397ccdb0e5d)) (q (w 0x2c2228ac6010a2a 0xb6c19646018eba 0xdd60d683749613 0x2f266dc1630521) (w 0x1a041ba4dc380d2 0x278616489e086eb 0x36224dec0e31379 0x172c6d34d898ba2))))) (q (q (q (q (w 0x69616481a49b4f 0x21e2471c6e311c5 0x1bb412348798b82 0x297e1668a5e848f) (w 0x347a445c6ed1115 0x1a0461c4d1f8592 0x33a62e58ce89873 0x163a28ac66d0a29)) (q (w 0x170c62e458f8412 0x2d7e33e8b5e98bb 0x35ea6d8c6e91b61 0x1b841954c6798ce) (w 0xe601c872e8657 0xf82397c6eb14d5 0x319453a43bf877e 0x8a60cc822887c3))) (q (q (w 0x17a22f9c5c10be5 0x17046d145e98cc6 0xee0b4803a94d7 0x326a3e2c7c51541) (w 0x116c2d84a75826e 0x1afc34c8d9e9543 0x186431e4d7b8d7a 0x343c31a461988f2)) (q (w 0x2874398803a9a1f 0xac425e85a89b3f 0x2aaa6d1c7530f6e 0x198c15f487590ea) (w 0x362c36d4dc58cae 0x26826c5c615162e 0x17c20949a18ba2 0x372606981109b8f)))) (q (q (q (w 0x369c6d7823b0361 0xb1c5784dcb8b96 0x19c418a8b9a9b9b 0x18e03180bc9b9f) (w 0x14cc54780191759 0x298c6334bad8a7a 0x3746125810098cf 0x374e42385c510ad)) (q (w 0x21bc45485bf1155 0x229c2e189269bab 0x22cc2e189409baf 0x1e4e23b87929bb3) (w 0x376e32c86670571 0x15e461582191991 0xc68c83709857 0x57c0aa4d198dc2))) (q (q (w 0x16fc4a041559a32 0x16fc4614d199272 0x26ec4934ddd9182 0x319e3388c669377) (w 0x19c45318baf0401 0x22142df8888975f 0x22643078b229bbf 0x1af2591c15b02be)) (q (w 0x1ae26f0c65f0ca2 0x11fc2b54de38d2e 0x13fc28788fe9bcb 0x37a625089ec9bcf) (w 0x25b240ec05b1039 0x2d86337869516c2 0x20760d783f31039 0x44a6f5c6e1125d)))))) (q (q (q (q (q (w 0x294a6f6c53f010e 0x25a6f7c5790b92 0x8740c54df188ba 0x8025e3c1dd178e) (w 0xf1c5ab4df3847a 0xbf439e4df58796 0x1a3c26d4df785da 0x1cf226dc525092a)) (q (w 0x3292347c2f10606 0x37e62fd8bb90cc2 0x105213ec27d0525 0x3682246c3d5091a) (w 0x91a6d0c66f0a26 0x641e24247993e 0xf741ed842f002a 0x5a40b180009bf7))) (q (q (w 0x6153809504f6 0x37f620e84210aa1 0x37fe27f850f1821 0xc6018802d0121) (w 0x28437b87130155 0xd540c78a6e8157 0x10e43bb83ce8def 0x34461648d108e27)) (q (w 0x13a700c0a70e01 0xfe61fc85bb08da 0x20da2ddc0810121 0x2d45df4e0385f2) (w 0x23c43438ad6977f 0x381617482f90d7a 0x381e1e483c51a39 0x540078019085e)))) (q (q (q (w 0x15cc0ed8589090e 0x1302704c6ed0a0a 0x24942f5816915b2 0x22ea56cccab0d72) (w 0x161a5c7c66f171e 0x17d44928cab82d2 0xcdc45d4e0b8bd6 0x229c4928db3066f)) (q (w 0x1a642fe8d4c9c1b 0x1c026a6c6bd0d7e 0x383e34780a70152 0x13024d4c9a90981) (w 0x27dc5d54e1184f6 0x25ac082875301ca 0x372a072c0b304f6 0x32ea082c3eb1b8e))) (q (q (w 0x35da1ccca8b0732 0x32ee54586b7074a 0x218c5e881ef030d 0xa7c6e786630cd2) (w 0xc7416682a90536 0x341a431c66f03a2 0x17d41ea85d111ca 0x61c15148e58cde)) (q (w 0x373e32d865d17a2 0x2c72349c0a90d25 0x12aa13fc29704fe 0x19bc27f8b1d893e) (w 0x2eac054803a9c27 0x1d5c4fb87310f76 0xec2398c27b0ea6 0x28e26d4cbd51b52))))) (q (q (q (q (w 0x30aa51cc2d100de 0x4bc6a64c2b8b8e 0xe1a6a6c66f0a26 0x8270ac1ef03e6) (w 0x19aa010c32106c2 0x5740af842f093e 0x1dce14587729c2f 0x15ec19682dd0cd5)) (q (w 0x13fc24f8c9d16c2 0x1a543378003198a 0x17f4109863a9c33 0x1af46d08e189c37) (w 0x331455684ff0c2e 0x386a662c6950cde 0x7cc1be4da188ba 0xdec59d437d83de))) (q (q (w 0x7c5d5437b8d2a 0x30943d987330e1a 0x9ec2e0816914d6 0x15437d4a6b832a) (w 0x8241a7873904be 0x7044468bbf0dee 0x17043988a6b14de 0x9ec0ca8c591012)) (q (w 0x20260b482a7012a 0x9e45198b8d0d79 0x2f025c6c2bf1b8a 0x15cc0ed84870b12) (w 0x52c70445898a0a 0x2e3c3308ad89b8b 0x1eb43f3870d0cde 0xf344514ad98fba)))) (q (q (q (w 0x19842f584b31147 0xba435e86bf0967 0x19bc3ee87ad15b2 0x11e42e5810495b3) (w 0xb1c46a8809124e 0x41645389290712 0x19843248d291949 0x14143378b8f0982)) (q (w 0x1af2404c1690f5a 0x20241748cd90966 0x12ce3d685050cde 0x2026148899b16c5) (w 0x23541af827b10aa 0xc841748af1076e 0x266e440831115be 0x12aa404c27b1011))) (q (q (w 0x11e465d4b8f8cc2 0x266e0b488811336 0x269c46a8b6310a9 0x392652c88115e2) (w 0x14b44fb8bab01ce 0xce43a9827b1012 0xecc65288d510aa 0x5a44408af1134e)) (q (w 0xd5c072880881cf 0x396296816911aa 0x1b4a404c68119d1 0x2b7c15c863b0672) (w 0x195c33186870d32 0x202449346d38d76 0x17ac7058c250aea 0x25c423c86d302d2))))))) (q (q (q (q (q (q (w 0x22043ee87db0f5a 0x2634072852d1b66 0x229c49280e7022e 0x1c3425940e5917e) (w 0x3482073c7e70fba 0x11a431d46d3893e 0x2a2c56f8d769013 0xdc466243118622)) (q (w 0x3214440867d0072 0xdec4f188548073 0x249c3a3800312b6 0x235413d8a6b0522) (w 0x2d844b685eb0072 0x23a4440866f096e 0x29721bdc8bf02d2 0x185433e8b471b42))) (q (q (w 0x329629982e2934f 0x5400780191c0d 0x331628280569977 0x2e34694c65b1a41) (w 0x23842bb8ad1031a 0x96c2e587111282 0x210413b88210c7a 0x11a443087371612)) (q (w 0x15a409b81410292 0x11f4282866f0b12 0x165c459816911ea 0x1b4c65d8cc51272) (w 0x2b462f585fb0bfa 0xcb45e084691c35 0x5041e8848b1322 0x1a6434b85891a3a)))) (q (q (q (w 0x19bc4b686b90cc2 0x222c19645898a0a 0x16242fe8ad103fa 0x12ce4fb84b28b13) (w 0x1c6c6d282cd1049 0xc744ca884309fe 0x2b3a34ccc851102 0x15dc0ca8da30f5a)) (q (w 0xce41218125124e 0x2584556871b08c6 0x26cc32d8665093e 0xc54642896d0bd6) (w 0x298c30b8b4711aa 0x21d2092c8811876 0x48c42a81950686 0x172c40b8ce7124e))) (q (q (w 0x18d41278267047a 0x1adc38d84790c76 0x2d1c46a812509fe 0x22041748a630c2e) (w 0x30ec642887f106e 0x5846438b38824b 0x1eb42c28587079a 0x21d62bb81951b46)) (q (w 0x172c6e580450825 0x118c43a89270f02 0x373c5568a5d0672 0x11e433789b10bd6) (w 0x30ec30a8b4711aa 0x229c4928db31102 0x321460d84ff0e36 0x229c34c88e9024a))))) (q (q (q (q (w 0x218a092c9251b66 0x153c5aa46999102 0x21943c588b290c7 0x1e2c02b8e1690eb) (w 0x30024b6c5050cde 0x1db43b287b312b6 0x96c0598343071e 0x24e42cb882110c2)) (q (w 0xba42f5896d11ea 0x196c33083cd088a 0x1e5408b8149026e 0x38244d98ca90eb2) (w 0x21d643a838f8a0a 0xb0c61b803319fd 0x19a4222896d11c2 0x32a43ca865b0cc2))) (q (q (w 0x21aa222c5051366 0x21ae2828d210cd2 0x1c6c567c5d70c31 0x1e544b285fb15a3) (w 0x2a2c6bd496584e2 0x19bc44089651613 0x1c6c1388ace92cb 0x18f2567c50f09fe)) (q (w 0x11e46d784130c3e 0x2a2c6d485d700de 0x220433782d1159e 0x9c428784ff0e36) (w 0x2b3e1b68ce68c3f 0x27b46f481a10791 0x1bc0fc87371942 0x40c6448e188343)))) (q (q (q (w 0x19bc34a86bd096e 0x127c2a38a2283f3 0x7e442a8ce70e36 0x29c459d820105be) (w 0x2204675818b0342 0x1a5435e8b61190a 0x127c56841a18cde 0x6845d782631366)) (q (w 0x686642888116c2 0x19bc01c89a71851 0x11e420940399102 0x26ec1f5806f03f3) (w 0x362c42a47378b7a 0x104c12784630e22 0x175c0378479162e 0x12dc45f803911aa))) (q (q (w 0x1c4649788e91102 0xb3c633826319e1 0x13fc41b871b0e22 0x321444081a10a26) (w 0x143c38d41a1925e 0x29445e0471189fe 0x19bc60583d10f16 0x121c2b449a78a0a)) (q (w 0x4dc52885549447 0x26442318b1494a3 0xba41bd4a718a0a 0xdee33786950d7a) (w 0xf22568c4470c75 0x14f43964b3b885e 0xc9e1938bae8e5b 0x10a639981950851)))))) (q (q (q (q (q (w 0x2f54174827f0981 0x21e42c384390bd6 0x1c342bb81691062 0x28743ee87ad0fce) (w 0x22fa5a3c6850fb6 0x218c6de4b55824a 0x2fa4214486399ce 0xc8c6a64b8d82d2)) (q (w 0x2e5e6fb8b96975f 0xd045eac2510729 0x12846614b97972e 0x2fa667584af017a) (w 0x249a600cceb186d 0x19bc6dc8b55168e 0x36cc49288a71102 0x1d263a4878e968f))) (q (q (w 0x36ba60dc51317d1 0xe54493824f0b96 0x1f9c3b6834508ae 0x2f561a48bd49853) (w 0x45c440866f17d1 0x4144cd80e4990f 0x2b642898711106e 0x19bc3428699117e)) (q (w 0x24bc4928db3114e 0x2352072c4d1168e 0x20dc01c82f91c22 0x2d541bd85130e22) (w 0x249445384b7024a 0xf4438d403991d2 0x2354256849f1852 0x33ac45f8c371366)))) (q (q (q (w 0x41649288a715b2 0x2dbc40b8d2510a9 0x4965b682f904b6 0xb0c1bdc0690181) (w 0x235409288bf186e 0x144c38888371852 0xe449788a7020a 0x36cc34287e70e1a)) (q (w 0xe626880e511d2 0x20dc0918a43102d 0xe408b8c870a26 0xe626880e511d2) (w 0xe2072c2670401 0xb1c5a1403991ca 0x4960368414820b 0x1652133c7af0d85))) (q (q (w 0x2e3c35e46998bd6 0xb0c6b047af8cde 0x130413f88ba9337 0x9541cb427f82d2) (w 0x34e43654ad985fa 0x2d1e09f8be89687 0x28e25aac6ef0071 0x3a45b24b8f82b6)) (q (w 0x19bc60d40eb81d6 0x1bc2ea84149837 0x2bc0e24c2987aa 0x71623d8d66815f) (w 0x306a23dc66514d9 0x12fc2d24a6d8256 0x16fc47544bf8c8e 0x11ec5dc464791da))))) (q (q (q (q (w 0x104422d83fd002a 0x19bc0378c291c26 0x71c15f447b87aa 0x71e33386591bb6) (w 0x36d260dc4030961 0x23aa4e1c9c306ba 0x3714501889f01ce 0x321e34289091c12)) (q (w 0x23544928429117d 0x32264948927114e 0xe3c650c4570d09 0x242464380389977) (w 0x18642aa4cc589a2 0x2654132813b0d2e 0xd5c670499593aa 0x65409b8685109a))) (q (q (w 0x227c46688ed071e 0x33141938995071f 0x14144e489910a32 0x134425b89090072) (w 0x2e1c42349959baa 0x215a4eac89b1052 0x1d6c073827b13c6 0x21225c3c6ed0fce)) (q (w 0x27545c388c3039e 0x73e3f3875b0eda 0x227446b84b31169 0x4dc0e749d58dda) (w 0x141437689c91116 0x1f6c50e8c8913aa 0x134434287e70fba 0x32844a241cf9baa)))) (q (q (q (w 0x249c01c88a711aa 0x15524eacdd509a2 0x1e2c24f8dc707da 0x122c4d9813711f2) (w 0x1bb428289911392 0x12dc4ca81cf13aa 0x104c05c8892932b 0x16a41ef848b1392)) (q (w 0x1f6c0738a1d10d2 0x1bb42bb81950d0a 0x221443688890a0a 0x574006888110ca) (w 0x39e6ea84d1132a 0x134401c89d51211 0x27246e2838e932b 0x1bb428289910a32))) (q (q (w 0xe3e6ea8cc5132a 0xe243768dc110e9 0x11145b7884a90eb 0x11ac126818d10ea) (w 0xba4310862d0aaa 0x1e543c5849f0702 0x12dc4d981370eb2 0xc9c1c48519022e)) (q (w 0x27246ea85050dda 0xe3c0e785051322 0x39e4ca86ed01ce 0x21944368cbb1111) (w 0xe3c1c481cf01ce 0x23946ea89950dda 0xd2430486cc81cf 0x346c3e086870dfe))))))))) (q (q (q (q (q (q (q (q (w 0xbac17b88370be6 0x10e413f82e905f2 0x21e44188e0b184a 0x24a434f857702d2) (w 0x1eb43f3870d09a2 0x1f6c4b88a1d0fba 0x239449241cf8d0a 0x251445388bf039e)) (q (w 0x73e26880391212 0x33fc4278aa31931 0x73c142866f0586 0x134449380391bae) (w 0xb0c43541cf81ce 0x22cc2c48c18849b 0x20342598818864f 0x1ef441943818dda))) (q (q (w 0x227a1c0c38104b6 0x3754643438f9b5a 0x343a222c1cf09a2 0x12ce2fa83d50ba2) (w 0x12cc073824d0889 0x12dc0e786ed0916 0x14143378326888b 0x34c2193c89b0dda)) (q (w 0x25c408b81371c0a 0x226c19386850fb6 0x1bb44e484d10cde 0xe02193c3890a0a) (w 0x1f7408b86ed0292 0x1bb44e483270d0a 0x19bc6fc43278a0a 0x93419343818a0a)))) (q (q (q (w 0x122c2598dd5088a 0x12dc07381cf0dda 0x309421c827e81cf 0x1eb40b4887905f2) (w 0x93624f8a9c839f 0x111620a80470819 0x23a4484861f12c9 0x162607384b389a2)) (q (w 0x2c54231878b14a1 0x371470488711322 0x2424282866f096e 0x16262c480e709a2) (w 0x355438881791709 0x175c03786191ada 0x22041678c6704c6 0x1a4c5ff81d68be7))) (q (q (w 0x12ec05e88f11a02 0x9ec0cc819b1306 0xd1453f8b8316c6 0xc9446a41d79252) (w 0x1c344b881d70c33 0x1a143f387db0eb6 0x6842f9806f117e 0x17ce26889250712)) (q (w 0x319c1e68b951aa9 0x75c45f82cf109e 0x1d6c38687ad12e2 0x1a143f387dd0fb6) (w 0x13444a285771102 0x24942f9861900de 0xbe46c041d789a2 0x1c040578c8e8be7))))) (q (q (q (q (w 0x2be19d8bc90e72 0x39c26889bb03ad 0x269a0ebc0a10b12 0x31222c4c6ed14e2) (w 0x2c5230cc52d0166 0x294230fc991070a 0x264458a861f07da 0x382437685050cde)) (q (w 0x1884547861e8c43 0x141437683811322 0x75e07384b703ae 0x187e23c8483001d) (w 0x39c25b85d508f5 0x162407341d783ae 0x75c44484d1124e 0x11ec362862088f7))) (q (q (w 0x12dc07384d1124e 0x352c3ea40e783ae 0x13445aa88e883af 0xb9e1ae82e688f7) (w 0xe223dc4b308f5 0x71201cc4d11bd6 0x2fa440b871100da 0x220433781170246)) (q (w 0x21c38844b38b96 0x4cc247809717d2 0x93c12d881700da 0x20da310c4b3072a) (w 0x2154440862d94da 0xd1430c88550c42 0x229c44080e70cde 0x1a143f3876d0fb6)))) (q (q (q (w 0x188623d803909a2 0x1c441e684791ab1 0x229c4928e0d1176 0x33a400a47598b96) (w 0x199424f83c907a2 0x27b46f484ad19d6 0x1d6417c88370a26 0x1a143ee8881117e)) (q (w 0x188446a868108f6 0x1a044cd80e709a2 0x39c337862111aa 0xe436284d11102) (w 0xe41c481a08073 0x24bc37084d108f6 0x12cc1c941a189a2 0x1db407384d1068a))) (q (q (w 0xfac38844b385f2 0x37d460a8ceb0822 0xb24688890700c2 0x18603785cf1102) (w 0x1864259862d10a9 0x22fc0d0806111aa 0xe423d888101ce 0x134434287db0fce)) (q (w 0x378a01cc0391a9e 0x16d438d86290c4a 0xfcc0d489f30826 0x1bc3888ceb03ae) (w 0x36cc2de866f0e6e 0xe607384d10072 0x1622030ccc5064e 0xe407386c51646)))))) (q (q (q (q (q (w 0x2c542318a508343 0x19bc3768e091322 0x173c0d0c1a10a0a 0xe407384b700c2) (w 0x33a44b6844080c3 0x14143768e091322 0x199424f8ca907a2 0x12dc4d9865b0cc2)) (q (w 0xe4030850501ce 0x2a7c46888f880c3 0x16f425b81a083af 0x39c01c806103ae) (w 0x18604e80aa8073 0x15e42e4866f1345 0x130201cc03901ce 0x24e2073cbab1c1e))) (q (q (w 0x2a120d0c94114d6 0x200a0ebc2f9024e 0x233a193c1270252 0xbac1484441831a) (w 0x1cac394816f0e6a 0xab405a8d01033a 0x1d6c3868a6f1306 0x14e4262419d84f6)) (q (w 0x16c4544820088f7 0x197c34d869d1872 0x1ba43078aef195a 0x32ac49944b386ce) (w 0xfbc2e785b68b13 0x24746a8893a8c43 0x18a62e18cf48c4b 0x18b62ef85dd13f2)))) (q (q (q (w 0xf7c2ef85dd0c51 0x22b2314c6830996 0xf7c31686291a2e 0x2474341849d0996) (w 0x1a12312c62511b6 0x127426246298fbe 0x231464b88ee8c5b 0x17742e1877a8d3b)) (q (w 0x26e436647298bbe 0x1cde63c83c48e57 0x12b4332849f0775 0x2d9a1ddc3d51a0e) (w 0x7bc20e8483088e 0x1dee0c78a3e8eb3 0x1bec3c384f10155 0x32416c47878142))) (q (q (w 0x14d427c856a8193 0x1e2e29f8de485b3 0x3c629f80f10ad5 0x1e561aa81990f71) (w 0x16cc2d8804d0361 0x1ef61218b0a8f73 0x239a3efc64d0991 0xb140cf484f8072)) (q (w 0x21ae0918cbe833f 0x23d4430894d11c1 0x21c601c887c90db 0x2e0243ac3e90989) (w 0x14dc43a48db8a6e 0xf1457982bc90eb 0x5400c800f17ee 0x22942e2891891cb))))) (q (q (q (q (w 0x241e34184ca91f3 0x3042484c16910cd 0x19ec23d4933890e 0x132c271855288f7) (w 0x14041264945898e 0xf542ea8598849b 0x12c426f85168b33 0x203226fc677095a)) (q (w 0x140c25545d580da 0x25961828cda929b 0x19843438ca30991 0x19a4695496d8cae) (w 0xb7c19949958caa 0x13bc20d40f781ee 0x12a625284a89347 0x131632e86690989))) (q (q (w 0x1a124d3c5190dbd 0x342c54c49b9941e 0x4424dcc9b90fe6 0xdfc070842f0a96) (w 0x7c419989e709fe 0x110c1e281fd03ee 0x2c9c4f387a881c3 0x1e7a0fbc7a509da)) (q (w 0x283c34285c51a12 0x38419481f70fe6 0x170c2d740e185d2 0x7de4ae86850b8a) (w 0x7dc3d28dbb0d09 0x1d943b48971141e 0xf141a181210726 0x96c41941f78f1e)))) (q (q (q (w 0x4cc19987d91b76 0xba4070811701f6 0x1e841e281fd03e2 0xba40fb8851142e) (w 0x1f343d0878f0f8e 0x7de174829e81c3 0x6f22d7cc4d0ec9 0xbec0de49d585f2)) (q (w 0x27e61458ade837b 0x37d251fc2b9076e 0x69c0f081a500ce 0x16da0d2cd110592) (w 0x19fc1f7815b02be 0x150c6084a5190fa 0xe8c39b4a718a92 0xfbc33f8d5d081a))) (q (q (w 0x1cde01c88bc8747 0x5946128209037d 0x1f743d687e70e66 0x57c0ad8b1e9513) (w 0x2a7e1648a36953b 0x201634488050d99 0xa8a585cb7d164d 0xba417d88690cee)) (q (w 0x13da58fc15902ba 0x10ec6bf4b558876 0x31fc19f83490d4e 0x2c8c4028689164e) (w 0x1f743ed895f12e2 0x2c7c6f786850f3e 0x3400b85cb14a2 0x223c43b81590026))))))) (q (q (q (q (q (q (w 0xd143958b7296cf 0x77c164824f0f9a 0x2194344806f110e 0x37bc3cf85c51646) (w 0x4c0068017163e 0x2d9c2de815b02b2 0xd144aa87cc8e57 0x340ae80170672)) (q (w 0x22224aac15b0026 0x5c3d0872b8e56 0x29425b3c013001a 0x225401c8a518b96) (w 0x2d9e444860516ce 0x262a54ec3ef1539 0xe4435387a30bda 0x37bc3b6895f0f3e))) (q (q (w 0x14ac29287e70fba 0x56436f8685163e 0x2554395888f10ee 0xe444a86891112) (w 0x1cae00680170026 0x25c409b8d3b1101 0xe444228765017a 0x93c3eb82fb16ba)) (q (w 0x1bc44381df059e 0xe444a815b02b2 0x1e8e00680170026 0x1e3c2e28def1109) (w 0x5642e5872b0f46 0x5c0098a9d10fa 0x1e8e4448955001a 0x1f32395c5bd0e55)))) (q (q (q (w 0x1cac2d986810f46 0x56c009800d002e 0x222454e887d02be 0x12b427686ac8e57) (w 0x1ea433c879a8f47 0x56c4448b670e56 0x3400b87a102be 0x175c432472b8026)) (q (w 0xefc27788808f37 0x385c2d4888d00ae 0x1f3432d8661032a 0x21a433b8c371366) (w 0x175c3c7816b02d2 0xf341e885770b16 0x13b406e84ad0f3e 0x5c35386a90876))) (q (q (w 0x16f44478013001a 0x96c0288c5c877f 0x349409587d9017a 0x1e3c3e689e3108a) (w 0xa8c16782c30666 0x5740f88cff0cee 0x1cac3d081fd02b2 0x3400b80130072)) (q (w 0x1e7c260879a92ab 0x19144aa87d71026 0x1eb44af8a1d077e 0x1f6c3ad87330e1a) (w 0x1a1458f87e70fba 0x225439581590b7a 0x3400b87a10072 0x13043eb43bf8026))))) (q (q (q (q (w 0x1e3c354864512aa 0x364c256806f09da 0x1d6c3cf8b1f096e 0x257c3f3870d0e66) (w 0x294c6ef86850fba 0x1e842d0815f02b2 0x4c01c88950e56 0x4023cdc00d002e)) (q (w 0x4a441388810a0e 0x1f6412581170246 0x77c12782731066 0xcbc260886500de) (w 0x56c0f889550fae 0x1ccc3ad8b1f03fa 0x1a143cd87e70e1a 0x1cac2d08ddf0f42))) (q (q (w 0x294c3cf8039112a 0x3400b815f02b2 0xb24443432f8026 0x5a413d88650f9a) (w 0x209e009800d002e 0x15c38189a31101 0x20c40b58c4f0506 0x19843c787cd1c2e)) (q (w 0x26cc16782c30cb6 0x209c4348cff0cee 0xcbc32286a909da 0xf445fe858b0bda) (w 0x257c50e879b079a 0x1a143ee87db0f5a 0x2c7c3cf8ddf0aee 0x57c0ac815d14a6)))) (q (q (q (w 0x1cac2d0888f10ee 0x5c3d08039112a 0xcbe1df8013001a 0x1f341dfcc3710d1) (w 0x175c3c7845710f2 0x204c256879f079a 0x1eb44af8b2709da 0x16f43428b1f0fba)) (q (w 0x4c01c889502b2 0xefa381c00d002e 0x115c41887cd04fe 0x1f9c386879f0f1e) (w 0x2c9c21d87db143a 0x1a143ee895f0d4e 0x2c7c34485a11bbe 0x5c0098039112a))) (q (q (w 0x2dcc3e643bf801a 0x221c0ef82c9049e 0x1f9c3b683bf00de 0x294c58f8ddf0d0a) (w 0x16840af815b02b2 0x5c0098039112a 0xcbc44c8703001a 0x5c009872b0f42)) (q (w 0xb3c67f432f801a 0x1e8a1dfc15902ba 0x1d022c1c3cd0b06 0x27c24d800707c6) (w 0x223c43b86a109ae 0x21421f1ca1d0aee 0x77c4f3824f0ea2 0xf8c59385d70f52)))))) (q (q (q (q (q (w 0x21944dc806f0bda 0x29a4214816f0b06 0x223c0ad815904f6 0x1f9c386876d163e) (w 0x1f6c50e87dd12be 0x343e385bf0d0a 0x36120b7c013002e 0x1304115814f004e)) (q (w 0x1e3c1c883df10f2 0xafc54f83390996 0x5740b787cd0d06 0x1274447887702b6) (w 0x1f9c386876d163e 0x28743ee895f0f5a 0x1f1c2df86850fb6 0x5be0098017001a))) (q (q (w 0x1f340b48a9f10c9 0x3400b8b65052e 0x1f9c386816f0026 0x343e38b1f0d0a) (w 0x5be2df8013002e 0x22644ea8bcd1089 0x22042178bb707d2 0x127420c8d2109fe)) (q (w 0x1f1c6a3801b1a8a 0x225400680170026 0x343d0872b02de 0x294a0b7c013002e) (w 0x8ae0af81590b7a 0x5640b7874b1109 0x141c199416f82be 0xb0c07088810a0a)))) (q (q (q (w 0x285c59c83bf0546 0x5bc4348cff0cee 0x5640ae81f1093a 0x3400b87c703fa) (w 0x1b840c040e18026 0x11544e7416f8d2a 0x38619780e083fb 0x8ae2d0822b1bbd)) (q (w 0xcbe0af81590e95 0x2e34199cb8f10c9 0x1eb450e832f0f3e 0x1a143f387dd0fb6) (w 0x4c00680170456 0x11dc21743bf81c2 0x15b42b884f90a06 0x11562818b0287c7))) (q (q (w 0xf8c29e8533085e 0x1bcc4e443e38dd6 0x7c4378449b8a06 0x1f3407082c702ba) (w 0x135e00680170026 0x1f743d68b6910f1 0x34115878f0d0a 0x19345c78013002e)) (q (w 0x8ae07084d70cb6 0xefc115832f1109 0x3841668cfe8457 0x5740ac822b10d2) (w 0x5640ae8cfe8457 0xf8a0aec869059a 0xb1c51b43bf8296 0x169c02085a487c7))))) (q (q (q (q (w 0x1d1c6cf874c8083 0x141c25644d784f6 0x1bc609d8ae48d43 0x14c4381c4f90ad9) (w 0x1d062f58cb08e57 0x1d2e28184f9085d 0x146429d897510a1 0x9ec17d8c6a8e9b)) (q (w 0x1e6e33984b08ea3 0xece1d989f50771 0x265a3d1c21915ed 0x47450048278296) (w 0xe565e48394908b 0x214633286590991 0x30ba02dc05b0b75 0x2ae426045bb92be))) (q (q (w 0x2b2243bc9f712be 0x27dc2dd48878252 0x96c08e83968b77 0x255650b8922911f) (w 0x7bc108821d07b1 0xf5448181ea932f 0x268e0ca8ab09207 0x292a54ec0330959)) (q (w 0xbec5424a9f8a8a 0x2ae630f8414950b 0x23845bb827b1509 0x1a142de8afa9593) (w 0x2a7427685bb0fba 0x2bde0b0802b0066 0x14c46fd894d1781 0x2536339849d0a6e)))) (q (q (q (w 0x2c7e0c480330961 0x2d9e2888501001d 0x2ba633f83f515d1 0x2a7428184f9001d) (w 0x2e0633784b096d3 0x26ac4a08577082d 0x5840c48b21079a 0x34242cb8939093a)) (q (w 0xafc2d681d8882f 0x42c09a82d30dea 0x118c5e08553087e 0x19bc26584c909ba) (w 0x2a74258864d0caa 0xac24e80bd0182 0x7bc108821d0066 0x105c0198b21030a))) (q (q (w 0x1f7a085cd090aae 0x12745b484b10a6e 0x61459c8188830b 0x25dc43d4185893a) (w 0x19dc2578d2b09f2 0x24bc0c280330312 0xce684849d0216 0x127429884f919dd)) (q (w 0x26ac68c86848217 0x197405287a8830b 0x138426384c907e2 0x1f740c241d989ba) (w 0x34642bb858b0f5a 0x12740b089ab1282 0x61668483cd1272 0x2f0431084dd152d)))))))) (q (q (q (q (q (q (w 0x104423c84830392 0x19fc1f78bdb081a 0x1bd20e4c5bd1a32 0x8444cb81e305a2) (w 0x8460c68b390316 0x1ddc2dd868f1081 0xf3c46584ed0a02 0x84400e8179153a)) (q (w 0x16a44c084390466 0x1eb450e858b0b0e 0x252c34287dd0fb6 0x25045e085771c26) (w 0xf7c1f483ef0906 0x1bc208841515f6 0x12740b089470bae 0xcc0c281c91272))) (q (q (w 0x1cac5e040339a12 0x2e020c2caf508aa 0x15e453e41c9893a 0x105e2508b388423) (w 0x23822d6c50719a1 0x23445c24325864a 0x5e43548d1909da 0x232c4af864502f6)) (q (w 0x2b245bc876717d6 0x2264430886d0166 0x252c180838902c2 0xc940be82a70072) (w 0xcc49184d1125e 0x242c02f87a882f7 0x2620bec56519f2 0x96c410814900da)))) (q (q (q (w 0x165c0178833049e 0xbe459848b02fa 0xbc04cc4d1125d 0x5ec01c894b0602) (w 0x1a12017c0331246 0xa64497417b9752 0x2104019892309a2 0x5043d14299805e)) (q (w 0x134449785070b5a 0xbc4208299064b 0x248a017c0331246 0x208214cc033064a) (w 0xa6442081231486 0x40214cc02f022e 0x2182080c0fd1586 0x47449783259b22))) (q (q (w 0x74c03588210252 0xbe01782991ae2 0x23d40e9c14b10e5 0xcc4918099005e) (w 0x16b65cd8ade8533 0x26601980991245 0x52c310ccd51195 0xbe01788f50132)) (q (w 0x1a3e147817d0311 0x141c420830715ed 0xe44a5868f153a 0xa6404c802f1246) (w 0x1cc4157402f8066 0x224413d81950166 0x218453b85cb1282 0x13e45e08a7508d2))))) (q (q (q (q (w 0x115424589c919ba 0x155c0be89390de6 0x52c1c480391166 0x52c31087cb1082) (w 0xc0409183968067 0x118420586388133 0x14fc0898ded0436 0x84c11080df06fe)) (q (w 0x2f0407b82df03de 0x141c28184f90546 0x128459c8d6b0512 0xb0c3cc87a9170a) (w 0xbc44c80bf017a 0xa6633b80330072 0x20cc230c17d0b2d 0x2104410830104b6))) (q (q (w 0x22cc08b81410292 0x2db2310c0391296 0x22cc12d812308c2 0x5f42cb868488c3) (w 0x257c017881282fb 0x252c17d817d0fba 0x188414c88cb0072 0x22ea347c03311ea)) (q (w 0x165c1d7c877075e 0x232c17d868f1272 0x18844a588b30532 0xcc47a817d0fba) (w 0xebc3ee40338072 0x165c14cc68502fb 0x37ea310c8b31272 0x18844a6879b1a6a)))) (q (q (q (w 0x1274690894b0216 0x21045bc83248d1f 0x141c47082d31bb2 0x25342578b9f18fa) (w 0xe2424e88990ce6 0x188434787a9051e 0xc9624e8d211296 0x7bc1bf81370225)) (q (w 0x2de407b82df10c2 0x119c3d482a3014a 0x34d46ec865d11c2 0x2ba46918481098e) (w 0x141c5e088410a6e 0x232c33b8a171a56 0x34841c4802f064a 0xcc491810b093a))) (q (q (w 0x232c50c884081ef 0x252c07b82fb0602 0xcc491849d1a42 0x52c379818481ef) (w 0xcc49180f711ea 0x3de2988a4a8067 0x1ea20c2c3ef0579 0x1aac21e828d12f2)) (q (w 0x345c24e8c411356 0x21041838620864b 0x232c33780f91296 0x12c46838035018a) (w 0xf5c6758bd100d2 0x5a44c981c0806b 0x1c542b288cb1272 0x304028805f0f52)))))) (q (q (q (q (q (w 0x26ac4a08dd9032a 0x238468b88b3006a 0x1344491849d064a 0x13744284035805e) (w 0x12ac6c48d651782 0xbc2e88a530cca 0x248a07cc67307aa 0x12ba07cc0f909a2)) (q (w 0x309c37e43258a02 0x83c4a582f30d0a 0x135c2588a690cde 0x119e0b4801d07ae) (w 0x188418385111081 0x764265894b15e6 0x12c4256864d0cde 0xb52255c49d1132))) (q (q (w 0x219c3d987ab143a 0x119c25583cd10f2 0x6e424e89470b2e 0x25042bb81a102d2) (w 0x24e426889231aa2 0x27b44a541a181f2 0x73c17d82d59082 0x53c21c819704fe)) (q (w 0x1eb450e8879184a 0x1f9c3ee87db0e1a 0x132c2cb83df0d0a 0xb1c6a888f51282) (w 0x5a40d088e10d06 0x248c24e80350372 0x68607c893909a2 0x161c62380270e25)))) (q (q (q (w 0x73e53489cb0b16 0x9fe17d82f905a9 0xf5c5e08af303f1 0x19bc20c84b109fe) (w 0xb5624e88991a8a 0x2f0426581d919d9 0x104c4f983d708f2 0x20ca21cc49d0822)) (q (w 0x18dc12782731866 0x10e41ef85a50c0a 0x1bd42c18a990bd6 0x73c13f82d51296) (w 0x1eb44af8a1d191a 0x1f743ed875b0e1a 0x15dc13d86850fce 0x23d44a088e10b7e))) (q (q (w 0xb446a882c900de 0x127401a8557128e 0x3e449c84d11246 0x6860d088b30bae) (w 0x2184174812110d9 0x19742a5876d0546 0x1a1469184c70fce 0x7642e08bc115e6)) (q (w 0x354416188f51282 0x2c844aa83d1059a 0x31b433b82cf1166 0x248c24e81a11196) (w 0x226407c893909a2 0x15aa01ac02f006a 0x19dc6a540f98a0e 0x34bc22c86cc8343))))) (q (q (q (q (w 0x29c01e89710f0e 0x31ac27a8765004a 0x354c1c98a85150e 0xd14344827b149a) (w 0x47469641cf8602 0x9fe3738bfa83b3 0x8d216ac5ff1b31 0x109c28b44398a06)) (q (w 0xfa40074467883a 0x10fc60844ab95e6 0x34ca26bc4dd08ba 0x1d544e043db87b6) (w 0x160e33489ac8a6f 0x30422d2c53d15c5 0x96c42246218a06 0x223424b8d5a8d1f))) (q (q (w 0x12ac26544978506 0x12746a28ac10a8a 0x1c4e62487648deb 0x2bd46c68b031821) (w 0x11f449947778da6 0x15b42b985310f0f 0x1e8c57a86208f47 0x31fa3d1c7a309f2)) (q (w 0x12dc39b88c90fee 0x1f6c4b886350c0a 0x1eae44d85c30d0a 0x1eac2f58a251961) (w 0x1f744af814b0916 0x230c44d85c30d0a 0x360c25b87371192 0x355c2b847ab8de6)))) (q (q (q (w 0x1fde4fc83b08f67 0x1374281853d1821 0x21162418cb29027 0xc3c35085071ba1) (w 0x1e6e24e879a861f 0x1e8e45f8a030f45 0x1a82436c11d0fe1 0x48c419487387aa)) (q (w 0x22464158b7d10f7 0x37723ffc5f70ffd 0x226624e8d091356 0x25ba45dcdfb0961) (w 0x1024256493394e2 0x253627c87868813 0x32f24aac4d1117d 0x19fc3164997809a))) (w 0x27e65be8b788c5b 0xffc560864d0961 0x22f4263849d09ae 0x1ffc4d709a2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,140204712976574),(2,1384608),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940888539839766533),(16,9408979023550479835298),(23,17047003262),(24,7674732831760427630725),(25,1144038011685601406),(26,17046683745),(28,2072663),(29,7261835529744121302002566739337220),(32,886463599641382996314285588558),(33,14020088513049668362285),(36,113260906021007),(37,13208422760010325221414),(43,140202833838287),(45,7674566198024459092103),(48,126113435359428612),(49,10738606213),(50,38085258972469627871150124),(73,4422080338314117699579800034803847),(74,1491011),(76,11806479192864883712017),(80,67),(81,1044962122244219013),(85,126112335646474244),(87,28317776302992558027903688022702974432708674076676),(100,1032478867289171909012273487901),(102,1753254225954763819422961832527388271059811970501207703556),(110,1876188),(112,1573027),(114,837766849014022289),(115,51177428023221085351112044226535464966),(117,3837341632337058996253),(118,11806335077677747380245),(120,8302025738899525206175),(123,135255031505111),(124,1013431975908999325),(128,623988277804270929959900651660),(130,1153027619761283231),(131,107598382910851807147368453),(133,15101288663),(143,711654512695975969),(146,127557309071505),(156,1148524020469325969),(167,1612345298226036774),(168,1612349146651205670),(169,1612345298225651719),(170,1148557008704037033),(171,12349415557),(174,12953346100),(183,140204712960188),(184,10773348923201055662084),(187,1099004218327802025),(189,468400752277356552),(190,113945870653127117714661417),(192,1153060609606852796),(193,810742502202318980),(194,127008694264004),(195,1026915284316102788),(196,1026919682362613892),(197,1026919682631049348),(206,4828255632155160073100154185134072239816556584),(207,869299193969500329),(208,14765432979),(210,8560329682331811217570),(216,819750800968704134),(217,1035927981531660455),(218,1035923583082487942),(219,1035927981531652230),(221,6491138615640223706682639711019045),(222,4686035998006323879967),(226,1044962121035686024),(227,1022421581300048037),(228,16980304068),(229,13208337187768711503919),(230,1711437685778645052),(231,314474552821352054828417941533),(232,123158255804585),(233,15101075625),(234,38388006895667805359087654),(235,29318849481636657039179805),(236,11806208975237504294929),(237,1153045214430617760),(244,1697890048424689700),(245,15369732306),(246,307041168638452088749129302044),(250,93091014645392451370721300),(251,1098979476296319037),(252,127557241979016),(253,9408965512753745158303),(254,2150170653798176453410861072367660),(255,139103322210464),(256,102266259734690),(261,13134550210374361653293),(264,8560329707622524969126),(267,1153052362061512877),(269,131401304367238),(276,108210298305266000844955695),(277,1335399),(280,1396146124410445839),(282,1802445),(284,128452426897000134244352014),(288,77380661420849018577494191),(291,76473118393298125115957410),(293,108313439240333),(294,140202430685341),(303,32038895664264827462058000),(307,1098986074171474101),(318,1387141674538803220),(319,9408884439714115485872),(332,4612154448317998604329),(333,103366442524836),(334,9408708773487171616928),(338,1139534413736353954),(340,9445872502352050094242),(346,104465954168998),(350,127008694124740),(357,25233776741),(362,1153049061714428077),(363,15237452002731508555814),(364,1013430326641557663),(368,12953518237),(369,1153061709118496990),(371,9224241334949502181530),(378,1711436584052023325),(388,2535603289261842429467073706270749),(389,127007553274052),(391,557131354769459175420297715856),(392,633901773380005391369460228258),(402,134155117150365),(403,702640713217089569),(405,9408978992213727133853),(407,1876131),(408,1135012671898681500),(409,12953346088),(411,126038633730647414276530217),(424,1720444882952609823),(429,2941281),(431,869299742987010207),(432,1148524020670759074),(434,11806353092076256960529),(439,860288145685758111),(440,1148522920622260386),(441,1148522919883980959),(442,1040432131183337631),(443,9298023808193663434908),(445,1507461),(446,864796144030818462),(448,16980385997),(450,1035950524204638342),(455,8301791526421677801502),(458,1000352269719158940294464241696),(460,626455997522896847766470008967),(465,70126220901799928511389858),(469,12953510048),(470,14430027959),(471,126035128849273409461723177),(473,77378373745327715944538272),(477,9298258019017411002524),(478,9297726534879094947892),(479,140202833617059),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(487,178125984538628),(492,77380624464302782478155950),(493,15369773261),(496,76775866442597092237435061),(497,118210453495971),(498,17614360195764928077432756408097587204),(499,1468220762757849094),(508,74357461319989074437668999),(510,1035945575865442438),(511,995410428694372404),(516,14765662345),(523,13154820243),(524,16980345047),(525,15053020595190753755202),(527,923326993851793540),(529,15101075639),(530,932334193106534532),(532,8783169755489673232327282944024617),(533,986377388634980484),(534,1134987379641188476),(535,119860593524899),(538,37480722203630075017445425),(540,1843405),(542,9039940542241825022120),(544,1107986125592977447),(546,127557309071495),(547,1144045712428351662),(552,13208337187768711651407),(554,140752589529248),(555,933445176853336177676560818217),(560,628941548233000000596975263761),(563,1135030266232430748),(573,1148541614467727558),(576,14899929271),(580,140752589668497),(582,1044961022732017800),(587,4501446954581060010003),(588,1783494729120989230),(589,123708817023136),(595,9224371956933029240979),(596,118209782169747),(597,981902929958592674),(598,1802436),(601,77078097843478995083387042),(602,16846323932),(607,108202919607636519708975187),(608,11363649245956354228265),(610,122060220711091),(611,14899929286),(614,14899929295),(621,15495837029652341907482),(623,9298167931629485858972),(627,15369732311),(628,134155519803549),(635,262472305979671133941301526556),(650,9445872513899338244253),(653,122408425186410819356295234),(654,1144031963700273247),(655,38388006873161902185701407),(656,1108013067185807526),(667,14130777965446639697951),(685,1387177408666705956),(690,1876115),(701,15436906723),(705,1108009217821139103),(708,881482220727887451853708238889),(711,4575283464424686755886),(715,1144039660952993897),(716,129757741392036),(719,421971238626495623837783361260723659489286),(722,1153061707440578720),(725,108202919607636518030991401),(726,73751596286482728707563682),(727,1445725307562344510),(730,1071984270166769830),(732,13208364209366676987945),(733,15385147558008749203492),(746,98965240840208),(748,140200686051494),(753,1107989974219120679),(754,140200686051506),(755,74357498236005667501957255),(756,14094442976987919147102),(760,1639370194458083372),(761,11806208975238309601309),(768,2576128490155799620174094575067180),(769,1135037413527748780),(773,1648378493358686254),(774,1648386740299874350),(777,9076843046387410395302),(780,15237582609869884022815),(782,51509329287318229683920250671667920900),(783,14631444613),(784,8302030248547540434996),(786,7181353014),(787,9408947491206262562978),(788,3121256),(790,127008492937414),(793,1396149973305188390),(801,1720444882952806462),(803,1035953271506542656),(805,32039854985043497856811012),(838,17114521807),(839,38388006850631808145678353),(841,11363649242107862032389),(844,9003056068993060733037),(846,114855037223830736656498795),(848,15101100189),(853,69521167673649961752740008),(856,9371954918371362455710),(863,1153060608667254972),(865,1098984424568430770),(873,16980386011),(877,1153061708313116862),(878,14093884498192089202719),(879,572025879132880958),(888,9445746393866908999839),(890,1139545960084684959),(891,11437553313092724973609),(892,16980386007),(893,1787965337157812228),(894,886396201694690895436865437737),(895,1751958533056086060),(896,1823994134176776196),(897,1153045214564933792),(898,115460868882579),(899,15385147558008749203476),(900,12655038443398636167190),(901,8302039248048467902494),(902,3547445),(903,9445602263833815408807),(904,1139533865859792992),(905,11843381704155617222678),(906,101167217836179),(907,3252503),(909,1008926177124515936),(910,3547421),(911,123709958095008),(912,3547423),(913,1071984270166614182),(914,3252517),(915,3568538476257635046128936893837132156448686086),(916,58830784634918),(917,1153045214363574432),(918,1148557008704381135),(919,9408852893623519715490),(920,93997782959210404992327709),(921,3547433),(922,1769972931565568044),(923,139102583685172),(924,1783483730447679532),(925,14499618272979467206722),(926,1819512527466643500),(927,1842030525603495980),(928,1711498159052529756),(932,5071211541165059762146859344232488),(933,123709890871459),(934,37389060891150720877375522711272226871),(935,1026940575633997924),(936,37781330218940160975044630),(938,3137847),(940,9371990951015598104741),(941,3547447),(942,14942340130748496445506),(943,1135008823070654518),(944,20771682440423528494610438377968091180),(949,8781695141205239062694),(950,3547457),(951,3187015),(952,9408974512256620175567),(953,77078356151936474907369655),(954,122060220211335),(955,77380587521265689953566772),(957,2150098843603716459575852614696964),(959,3318087),(960,140203236311206),(961,126035128804232467466305562),(962,1878068121400131634),(963,1013429776953016372),(964,125909182496964),(965,8302025738897511932049),(966,80273342496875),(967,756685010740740136),(968,3383639),(969,1013430876330262687),(970,314473646274736963223181254703),(971,12148088992),(972,1310855),(973,15369691332),(975,1026900988382969956),(976,864771401797632064),(977,9445701338621664559156),(978,1134987379439861884),(979,3514721),(980,1143994578694602878),(981,574473699764948415592690016308),(982,3416421),(983,1153060607593316540),(984,1148544912331382946),(985,77380661308245834894655648),(986,53498768002128574111096840),(988,609138438975003871658447847592),(989,3481959),(990,9445602261634188107936),(994,945824577910268267328631742508),(995,963850593599782998),(997,15101075613),(998,819735405523927094),(999,32947139744644019507281964),(1000,1035908187637710950),(1001,1860053722890649650),(1002,1008886589873487968),(1003,810728206269186100),(1004,657604719426961424),(1007,134705074331858),(1008,3137845),(1012,1040435979876753580),(1013,4612235510912603635741),(1015,100615985537171),(1016,4685941404820822032415),(1019,633883637795520632512958587042),(1020,12349341829),(1023,1099005318041018564),(1026,572025879535616062),(1027,128107534672053),(1028,9445795937860856701104),(1032,1099003665753481394),(1033,9408852910118408716340),(1038,1040432129908023431),(1042,135802304004277),(1043,1148541614937571521),(1048,13208332683068834127879),(1049,468410099401359392),(1054,89464347848994209547993124),(1057,9408978994413287415970),(1058,1153049063325278384),(1063,139102583783488),(1064,15235530967),(1070,140203236565190),(1073,9445881497455267430559),(1075,31133566403654604560826376),(1077,3837215530447175655441),(1078,4685941404820822024209),(1079,126459138875433),(1080,16980295843),(1081,15369773213),(1082,1108009217821393103),(1083,126035128835757662777286697),(1084,13134545706772720951337),(1085,3837215534295936114705),(1087,140754468380829),(1089,127006882168968),(1091,11806353092076122742801),(1093,16980385949),(1094,1396163716931960851),(1095,11806208974137992667153),(1096,445705566861856298027750653969),(1097,8412544059460740776068),(1099,123708011643016),(1100,118209580441652),(1105,107601666449312979251273769),(1111,77380661294713593186762816),(1117,1099004217791234254),(1123,14610298723676822274079),(1127,1107986125593821247),(1128,15503990919),(1133,1153045214430683343),(1134,106115490029732),(1137,1148557009711014095),(1138,68010121102126211715580006),(1144,88517128732700),(1148,1026938374059794518),(1150,1134992872366907445),(1151,981897982156013608),(1152,15101001885),(1153,8560320695474259820676),(1154,15369633928),(1155,118211594469559),(1156,31133566403654605366173704),(1157,15369773192),(1158,9408965508355497320607),(1160,15385071003414905503780),(1161,968375087236456583),(1162,125909181988997),(1167,1157565308946088000),(1173,15237560097920202006581),(1177,9408807866974168580148),(1178,140203236565158),(1182,9445881521098123124919),(1186,76775866352537745550262430),(1188,1157564204535513140),(1190,1013431426220458036),(1191,11806208974138932191261),(1192,123159665098806),(1193,1720444885033271358),(1194,123157382619188),(1195,981890832444645522),(1196,1148536116574019782),(1197,3383607),(1198,14093884498192760234015),(1199,3416445),(1200,1153061708313116883),(1201,16980345042),(1202,11363757328498919055401),(1203,115463853326531619990200342),(1204,1396149973036736534),(1205,11437373172956055117855),(1206,1720513060794261566),(1207,140202632470738),(1208,3383679),(1209,3137917),(1210,4686036001856560750623),(1211,15101255887),(1212,16376283269),(1213,123707407458440),(1214,101709120962600),(1215,106115221414024),(1216,13208364209916567396422),(1217,1396163717401862163),(1218,3137913),(1219,9408979022452780179644),(1220,37783433354935644885319712),(1221,13540387581146570522690),(1222,106113677393950),(1223,6789014361455290810398),(1224,140752589668572),(1225,2433128),(1226,1679539),(1227,882798446905458823),(1228,968365188880334983),(1229,9372054009105486356642),(1230,2287643992259098345492),(1231,1148519072331612319),(1232,1139544861513105604),(1233,11437445226701668032534),(1234,101709120978984),(1235,1004372544281444414),(1236,250083535267882063511752671273),(1237,15503909074),(1238,1108009217821393055),(1239,134155519803597),(1240,9445881522748867313852),(1241,14765670581),(1242,14899929223),(1243,14093884496543291547703),(1244,4612172464368527114300),(1245,1035953273654026336),(1246,88521222651934),(1247,2629943),(1248,11437553330685045162015),(1249,574474000815771167788012716168),(1250,9445602263833614033056),(1251,77380550686333686760472748),(1252,140752589652128),(1253,1387138925356941332),(1254,1153060609606779068),(1255,262470492037476332793191841836),(1256,9445602264933595545769),(1257,968383332164452484),(1258,4685909879623765975069),(1259,9445881489759491457183),(1260,810736454149341236),(1261,3088693),(1262,12349341831),(1263,9408668240540568223906),(1264,104465886945415),(1265,11437373174605322534943),(1266,114362498031749),(1267,17114521759),(1268,963872030854643752),(1269,10671595656),(1270,16980263069),(1271,756693250768879644),(1272,101708449873960),(1273,127557107761288),(1274,105015844151461),(1275,3416373),(1276,445705566861856298027951841309),(1277,1153060606586618013),(1278,11437553318590417354774),(1279,1679517),(1280,38388006850631808615448607),(1281,810736450055700532),(1282,963858837386477632),(1283,8560158546095726952584),(1284,88521222914112),(1285,88521222914078),(1286,1026919682362122292),(1287,3449209),(1288,3088705),(1289,2629736),(1290,127557309087913),(1291,14765711541),(1292,123709488013469),(1293,15100780680),(1294,3383655),(1295,1720444883154198590),(1296,116010826260646),(1297,1153045214564942029),(1299,140202833739935),(1300,9371806280889343991966),(1301,2576128491667288936085707345477676),(1302,140200686051509),(1303,9445804950007913750725),(1304,9445746390018014355616),(1305,1153060608667254963),(1306,106115221397640),(1307,118209849516195),(1308,12953395366),(1309,19647332235249081842450464),(1310,37783433305389451108974621),(1311,633899656173319997991035355296),(1312,14020088513049399828509),(1313,1310865),(1314,1711489367120257146),(1315,38388007008281438160666684),(1316,11437553318590417354790),(1317,135254830178519),(1318,38385793119740276106379296),(1319,38388006873149807692054560),(1320,15503482966),(1322,127557107744904),(1323,15570935944),(1324,274854729019115366590001463342),(1325,11806488217657465503775),(1326,9445881522749001547998),(1327,12953493673),(1328,1711498165360763002),(1329,1139514621721690274),(1330,134154513055837),(1331,127008023134406),(1332,1387141674270367780),(1333,3984960646211910934569),(1334,139099093852317),(1335,1396149973036736550),(1337,869298644079460514),(1338,140752589545631),(1339,77380550686333686760734924),(1340,262474118076930293647676858374),(1341,89464348029142593159110694),(1343,11437553318590417379366),(1344,12953518239),(1345,77378373745326616365777056),(1346,37781330218939061262123040),(1347,19647332235247982129446932),(1348,113945095885372421279391782),(1349,1139516821281816738),(1350,1148555905367113890),(1351,1148541615004549255),(1352,14020088513049064480837),(1353,9002880406064719110308),(1354,38387232159441056772317225),(1357,9408947493955041632418),(1358,14765301893),(1359,135254628819103),(1360,74357719601440902302277839),(1361,1098979476296319149),(1362,9408947485158948569250),(1363,1720444882952634419),(1364,9408947493956786569375),(1365,11437373174605322436639),(1366,9445881522749001547966),(1367,2150128559605231334346751075393563),(1368,1396146124611698710),(1369,16376283229),(1370,11806479192865823432736),(1371,8117414157133750182035),(1372,1044954973471834245),(1373,139102315258013),(1374,8117553784115428581533),(1375,11437274089915827929119),(1376,16510599383),(1378,140200014946463),(1379,1135000025568346166),(1381,7084252354570109820981),(1382,623995531359238163929329189020),(1383,1153061706232504479),(1384,633902075611559374769184178350),(1385,16376324292),(1386,631417429234200764237563052192),(1387,14093884496542821785631),(1388,11806208965891655467037),(1389,1153052362061488304),(1390,9445602264933327036576),(1391,106115355779234),(1392,314470321470415540720478142508),(1394,9445746393866908729503),(1395,1607853794636169276),(1397,135254360244371),(1398,118210789040275),(1399,1148544911525945506),(1400,9334921797192467628192),(1402,1153045214095073440),(1404,519972560299795235629690440237428496515116),(1405,127558449922184),(1406,14905446628855839596585),(1407,9002839869819446362245),(1408,14093884498192089145375),(1410,9445746396066401747101),(1411,9372081014208897974367),(1412,77380587606836832525205666),(1413,114854594393887676283191361),(1414,15237906878391454023718),(1415,1507463),(1416,9076843046387410083975),(1417,11806488200064943783967),(1418,15101116585),(1419,1153061707910340784),(1420,1022420481855627428),(1421,1013431976714690720),(1422,134155184332996),(1423,9003038044146103550117),(1424,14430011573),(1425,127558852305022),(1426,3456759802610970310560007358970267057571020804),(1427,1711437685778513980),(1428,38388006873161902521286687),(1429,8265145769249180598430),(1430,9445881521099733713007),(1431,135252212621487),(1432,13208364209916567396390),(1433,1044962121102721159),(1434,140202833797330),(1435,1139537163991171100),(1436,14094467253),(1437,65894242622850078675615876),(1438,127556637491333),(1439,127008694124680),(1440,8412679160296561352741),(1441,945896811412547758550583722047),(1442,1724914395572043808),(1443,1098999268310794397),(1444,1135011022027219100),(1445,134154512572549),(1446,1720444885033402430),(1447,127008693616775),(1448,14093884498192089227295),(1449,9297978754048064987190),(1450,269902968640626434001976442908),(1451,8560329705973257527465),(1452,9297978755151536250903),(1453,1950092727203282966),(1454,4686035992508094652447),(1455,77078245444448234050519202),(1456,1153061709319733421),(1457,11437553330685045284895),(1458,468407350286786580),(1459,121509860581509),(1460,123708883902597),(1461,468410099535675424),(1462,3837215530447645442077),(1463,4685941404821627338783),(1464,114362498228360),(1465,11806488200064943972400),(1466,9445881513402145570985),(1467,1144014365272825887),(1468,3837215534296405893149),(1469,1035953270835454006),(1470,810733703222796349),(1471,63777626210742465494925444),(1472,16980263108),(1473,11437553318590417379350),(1474,990891434696556676),(1476,633902377658542324192136994978),(1477,981897982156128310),(1478,8783169831047536958241606363160617),(1480,1720506457818873918),(1481,126035128867289459990429732),(1483,1000352269719158940293994381341),(1484,9445881522749001416894),(1485,1098981675722277045),(1486,122060220809399),(1487,122060220588179),(1488,118209647952019),(1489,968373436358566035),(1490,10921269719486788083750),(1491,106113677393948),(1493,11363649242107862130708),(1494,9408852910117267865652),(1495,9445872482558760181917),(1496,108202698242201285109932073),(1497,108202698242202934377373737),(1498,14093884489946423025695),(1499,140202162667727),(1500,16980263117),(1501,981897982156210240),(1502,14094708658021262041135),(1503,11437373169107428777991),(1504,1144034165945630846),(1505,9408708775685859311775),(1506,1107991623957405877),(1507,586853704731351957705168593062),(1508,14905446628856175190060),(1509,208924121587772),(1510,118211393142943),(1511,1711436584052072507),(1512,14094344325),(1513,1720444884831576111),(1514,11806488200064071442464),(1515,10921215642751927107592),(1516,1396185707433091110),(1517,15503966423),(1518,122060220399751),(1519,1107991623957405874),(1520,116011430297783),(1521,139101174423733),(1522,1148557009711120606),(1523,869299743725289634),(1524,134155183866016),(1526,933445176853336168330711982121),(1527,11437229051170506792998),(1528,1040432681274720425),(1529,13208337187768711176199),(1530,1135026966690889852),(1531,1035947774888738918),(1532,9298163434072474353694),(1533,9445881511203122577584),(1534,13134568226422474448964),(1535,1720444882952659003),(1536,1026941673601933480),(1537,1153061707843354814),(1538,1071986469256954001),(1539,105565331554464),(1540,140203236540631),(1541,15101100201),(1542,134155184300228),(1543,13135104156977221902372),(1544,981897982156111924),(1545,11806488233050628382752),(1546,108312969494662),(1547,1148555359436914878),(1548,1148557009576755388),(1549,134154513080457),(1550,77078356052853982623973535),(1551,14429184071),(1552,14093884496543492988990),(1553,9298258014618626179228),(1554,13134568225872583925796),(1556,15369633961),(1557,73753182900152591254454440),(1558,14020088505352482988085),(1560,33551602663459632861003820),(1562,1148553160413692070),(1563,1026921332502495364),(1564,1044962122311065775),(1565,140204712566957),(1566,981902380337037398),(1567,9408947493957323702462),(1568,118211594346631),(1569,11437445230550093045801),(1570,633902378433319108630298624204),(1572,15237582613718174720022),(1573,6198808639032118452264),(1575,13208332683068297371689),(1576,1099008066820260036),(1577,1044962121573073032),(1578,14899929159),(1579,127008023117960),(1580,163284389765161),(1581,4685941420764680347686),(1582,10920936392637465042952),(1583,2941239),(1584,1616826354777866278),(1585,8228216242957416915008),(1586,134152768102563),(1588,1130537659238097060),(1589,19647332235249081641074710),(1590,14429888645),(1591,1108003719927685279),(1592,1044949476047986823),(1593,13134550211474074664996),(1594,609136625549358428175966994566),(1595,1153061707239112815),(1596,127557309087877),(1597,15101075640),(1598,1040453574143000708),(1599,1720444885033402462),(1600,1153051262079860905),(1601,9445881521099733713071),(1602,140754603188429),(1605,9445881514501254799550),(1606,11437445232199360462895),(1607,11437445226701466550279),(1608,140202431144134),(1609,756685010942083112),(1610,1148553160413692102),(1611,14020088513050138124341),(1612,108313439436965),(1613,1153045213557817503),(1614,140204712960220),(1615,102266461036706),(1616,38387232159450402621153321),(1618,9445881521098727366875),(1619,633901773896676344572874629252),(1622,9445881521099197178046),(1623,123705863176220),(1624,1711437685778645084),(1626,1107986675685277831),(1627,9297915703655429546024),(1628,13135149190774271000644),(1632,7342560826347343609896),(1633,950348591616041092),(1635,1157564203729944616),(1636,604186074354943536044875022504),(1637,103366442524850),(1638,2150098845719558045365482201071620),(1639,16510542022),(1641,981897982155915292),(1642,12953493664),(1643,69520245219352135804977286),(1644,1153060608667295932),(1646,140752589668512),(1647,1153052361591488681),(1648,13909417040410885677094),(1649,9002898420463295701126),(1650,1153061707239112879),(1652,135255434215631),(1653,1802373),(1654,16577691858),(1657,486445941139456068),(1659,16376357019),(1660,15369773189),(1661,1153061707440578750),(1662,1148545463832297679),(1663,101167217918116),(1664,11363649248705133297709),(1665,2941032),(1666,8523251547150365376678),(1667,1876178),(1668,1876183),(1670,38387231988294922868613149),(1673,15100780689),(1674,1013402277819678736),(1675,1507497),(1676,1144040764491153513),(1677,1139548160517439645),(1679,123707340431519),(1680,16980386002),(1681,135254360342735),(1682,1302673),(1683,1139534415548121233),(1684,16980566241),(1685,16376283341),(1686,11806208975237504303121),(1687,14093884498192558989367),(1690,122060220784775),(1691,11806353092075787255839),(1694,1387141674270367764),(1695,63478060952964682481413056266532012092),(1696,11363487112521276694548),(1697,115464222261428487545389103),(1698,16980304077),(1699,16980304029),(1700,1044953324808372359),(1701,16376365203),(1703,1482921),(1704,1892567),(1705,38388006873149807557795872),(1707,1153061706366836926),(1710,15503909011),(1711,1153045214430601409),(1712,76775866442592694123798690),(1713,127558718456006),(1714,15369691343),(1716,11806353092076257116189),(1719,14020097521897922011165),(1720,1114145),(1721,15385147558008279416877),(1722,101165741252744),(1724,262470492332655769768214151186),(1726,4612154428526923341853),(1731,1013406682913554568),(1732,15369609380),(1734,9335065932723052249140),(1735,1098994319904645284),(1736,15101001887),(1737,8560325195776425787526),(1738,9445746381771073061040),(1739,140752589234336),(1741,11437373174605322559519),(1742,8117553768722198667404),(1746,9445881522749001294014),(1747,15503843494),(1749,9408979018605227597986),(1752,9408979015856448610466),(1753,1026943871617933408),(1755,8523265057949247439010),(1759,9445795942808659026095),(1760,38386863053417298511839264),(1761,1310853),(1762,16980385985),(1763,127557309087879),(1764,8191340761509778415773),(1766,1139516820879065248),(1769,1026913084621266974),(1770,126459139391593),(1774,1035953270701236276),(1776,1153060608063275196),(1779,1139532215585407016),(1780,16979828883),(1782,8301967182756507279505),(1783,15504023716),(1784,67405252188283597323616392),(1785,860289795288826018),(1790,1008928926440464542),(1791,1139532215585505332),(1792,122406174444905658178387972),(1793,8264843959344669630517),(1796,16980385952),(1799,262463237855265752723526688774),(1800,11363649245956488470569),(1801,16980336836),(1802,1144019320927789214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724502 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffe1ff894d117d 0x2c9a26bc3450d99 0x65462d494d8c52 0xffc67684ca944b) (w 0x1bc5b88a53893a 0x29f65f98c8e94e3 0xaa63778a8b0551 0x188e36086230d79)) (q (w 0x2a5e291834b0da1 0x2a662a2854b1821 0x330a561c8990e6d 0x2a642634ac980d2) (w 0x2ba633d8be495c7 0x2bce6ff84190e6d 0x226a57bc73707d2 0x131a538ca2514e2))) (q (q (w 0x348a581c73715ee 0x2dc657987370d06 0x2bdc5618a711185 0x2dc445a83570a32) (w 0x152c42485491196 0x2b0e39b8af31606 0x19fc2e583a30a41 0x11e439b88691586)) (q (w 0x152457443a395e6 0x12741d145218c2a 0x2d0c36743a38e6e 0x1b4c3c385689587) (w 0x1b8439b8d8d0a72 0x2bce26888bc95d3 0x2bde2b883ff0ad9 0x27e26c809f1af1)))) (q (q (q (w 0x299a26cc67b1549 0xa3415d4a6787f6 0x13942554aa58d06 0x21a42658ac1014a) (w 0x195432684ad07a2 0x1b7a581c49d095e 0xd5c5384b439132 0x16f44658a991092)) (q (w 0x371c33d851907a2 0x230c26584c7081e 0x22d402f89ab14a6 0x294e24e8c4107e2) (w 0xe8c4648899134d 0xe8c5a188c894e3 0x131c08584aa9533 0x1f7c4d7410b90d2))) (q (q (w 0x2a6429188bf0216 0x42e1ab8a71093a 0x34aa3efc34b0dbd 0xf7c2658ae30c9a) (w 0x1f6c2bb8a1d0b52 0x15940ca86851182 0x26ac44d87d71186 0x2124529806f00d2)) (q (w 0x16a645a8899093a 0x132c3ed85771619 0x65433d86851182 0x1f5c46188cb0aca) (w 0x1a44d5810b1136 0x12742d48a5300de 0x2242085c8b51132 0xb1c28888b704b6))))) (q (q (q (q (w 0x2bb426e86ab0956 0x2c0c0858481051a 0x26ac3eb88c91136 0x17541d1806f00d2) (w 0x226424e886914a6 0x16a64fc882a8217 0xbd45e789d91055 0x1aa4352820f0e6a)) (q (w 0x1f2439d868b09de 0x83e46288b90c1a 0x114c2ae84ed0469 0x10c405e8117041e) (w 0x1f943d387dd12be 0x53c11983a31192 0x24cc44c810b1302 0x146459a88bf0d8a))) (q (q (w 0x19ec26583df12de 0x83e3ed8a1d093a 0x132c10783ef1185 0x22ea107c49d0cf6) (w 0x348c10788c10ce6 0x12744b785430cf6 0x2322107c8990d0a 0x25c44a984538746)) (q (w 0x232c45a83570fb6 0x4d405e44ef841e 0x232469786a5916e 0x146427788490746) (w 0x1f6c4b888b50216 0x226410788cb0d0a 0x4ac5be8d528d57 0x12bc05e84ed022e)))) (q (q (q (w 0x42c35284530c9a 0x132410788cb116a 0x1e8a229c49d0d56 0x1a9645f88b70de6) (w 0xba44a485050d79 0x20ac2d48b791192 0x148c45f86a51436 0x195c229884909de)) (q (w 0x1a1435584c90c9a 0x2264085849d116a 0x1f7a229c20f1196 0x302277c5191132) (w 0x42c45b86a5858e 0x13be27788ca8d57 0x25323d1c9eb1055 0x21243d1830109e6))) (q (q (w 0x1aac44c810b09de 0x114c24083a31192 0x2dba277c20f1196 0x21244158b7d0232) (w 0x13bc45f89ad1436 0x1a0c1d188c90d56 0x2264085849d08a6 0x2b92085c20f1196)) (q (w 0x367209dc13b0de6 0x71c2ca420f8a02 0x114e3748c02838f 0x15aa277c6e11909) (w 0x13e431046ab8286 0x1f7e1a283648c43 0x84e16d82131be5 0x30d2202c4050995)))))) (q (q (q (q (q (w 0x16a44cc6510c9a 0x124086405b890a 0x12614580d1057e 0x20fa011c023079d) (w 0xe449b892d10e6 0x1e4c29a8bf4879f 0x30040b488c8890b 0x2d640598ac71162)) (q (w 0x237a439c85f0afa 0x5a44f188c9186e 0x130c1ef8b151162 0x190c320858b10e6) (w 0x1e444b88ad7154e 0x1f743ed875b0f5a 0x1464675857d0fce 0x217c1a5848b0ad6))) (q (q (w 0x252c24286850072 0x15ac1e683d10dce 0x50428384ad1392 0xe4496883f0916) (w 0x15f461b43cf879e 0xd2c1a183bd11be 0xcf437f43bd851e 0xfcc2f34485868e)) (q (w 0x13443ea45e78d02 0x29cc0bf8a928f23 0xf8233ac67517ce 0xf861428aa313be) (w 0x19cc2e981c70b31 0xf0c49541c787aa 0x1f2439d87350782 0x8b421d82090c16)))) (q (q (q (w 0x325c5e5845909aa 0x1b3c3668391164e 0x1c344b887670fea 0x1a2434f874713ee) (w 0x135452c43c385f6 0x1b3c366822d08b2 0x25c43f3876d0722 0x10ec34f8bcb0fb6)) (q (w 0xbec5938689192e 0x2922ccc7dd12be 0xf1447f84a101b6 0x1f12305c3d707a2) (w 0x11843448b2712e6 0x86c2d8865f121a 0x13b4159840b0226 0x1e4c6c888b1017a))) (q (q (w 0x168469081370a7e 0xfac22781af0d02 0xf5c61b889b05f2 0x69c692880b07aa) (w 0x12b415e84668437 0x1092230c0e307d6 0x20a405e87ef00d2 0xe4230884713de)) (q (w 0x23fa230cd51114a 0x229a39dc4f90a06 0x12b439d87c589a2 0x2f43f78c9290e7) (w 0x22ee42389ef1052 0xf5c1e2828d0c15 0x1f12305c84710e6 0x182c6a888a511a2))))) (q (q (q (q (w 0x3846a888a51b4e 0xa2c4fa48738712 0x2fc415a81e3121b 0x173c0d282c900de) (w 0x24ae12d80988b9f 0x24ce33b8ac51335 0xa3405281090571 0xaf43c841098942)) (q (w 0xdec4a4c3c7078a 0x374c17d8b6a92e7 0x45c08483391092 0x159414680bf0572) (w 0x2c3c4b941098e2a 0x4260dc86810212 0x172c15f86670bcd 0x6bc3408b6b0672))) (q (q (w 0x122c2688db28bcf 0x179c2de8dc70422 0x35c40d783f30372 0x1e8c424421180be) (w 0x8442f3c30105f6 0x1a1c0fd421180be 0x7ee59386a90b2e 0x12b43c983d10031)) (q (w 0x1e7c6d981fb09da 0x4dc0fd84ed19d6 0x7ee50682fb1b66 0x7ec3d1c13705b1) (w 0x1a1426885c51b66 0x1d9c3b4895f141e 0x8d43a741fb8372 0x37b440c42358f26)))) (q (q (q (w 0x140c41c874f1256 0x8d616c82350a0e 0x2f469280690fb1 0x1a43eb47698fde) (w 0xbec5be85e70fde 0x1f541e282bc8bcf 0x2f40948069078e 0x1da608b87ef0ed2)) (q (w 0x1f6600d81230fb1 0x20ac2e2816902f5 0x25ce12d81231072 0x1c3443b80ed03e9) (w 0x1f9c3ee838b03f6 0x5a4342817b0916 0x20642ea88030b8a 0x1f642b28973102e))) (q (q (w 0x144034806d064e 0x45c3b480bd0586 0xf1444140ed8d02 0x293c2cb41f5878e) (w 0x45419c837916d6 0x341c3288c390116 0x127c26e84e10962 0x6e42e584150c3e)) (q (w 0x33ac2768d2507ae 0x2f409b84670117 0x40c2f3869f19d6 0x33a452b8018822b) (w 0x4dc61186510b96 0xa3405280bd01b6 0x1a7c08a81f50942 0x4561c480e10d02))))))) (q (q (q (q (q (q (w 0x22f45a088f902f5 0x7ec1cb43278372 0x1a0449985e701da 0xc9c081838901c2) (w 0x10fc2248223049e 0x35441e884ad0896 0x62402f8051017e 0x2f403481b90aca)) (q (w 0x1a0449987ef0662 0x29406c82010d3e 0x38414683750942 0x96c43d41898712) (w 0x6e441a88f9102a 0xcc2e2894c864f 0x308c37384ed046a 0x85c15981fb17d2))) (q (q (w 0x18446d384790ca2 0x172c0c4801919d2 0x42407681150172 0x36c06c8201064e) (w 0x1fbc2f38d2506ea 0x12842b2828d014a 0x40c34f800b0022 0x1a040dc89331aa2)) (q (w 0x1042005c38901c2 0xf5c034808b07d6 0x3b400585cb1292 0x42449982110bce) (w 0xe2407086810206 0x2f409583268067 0xbec0348d250117 0x207404540b9917a)))) (q (q (q (w 0xbec05c87c700be 0x24cc6a88033117a 0x2c1c480e10d02 0x370c09583ba8017) (w 0x8740c18069122a 0x17246f783d50b2a 0x2c019c6730af2 0x1a04499869f0372)) (q (w 0x173a005c38901c2 0x1c4515408b834e 0x80c38e821b01de 0x8043fa8349067e) (w 0x31c06c8b27149e 0x48c05284ed1166 0x1e3c2578c230dce 0x199c3328a771016))) (q (q (w 0x38c1eb85cb0ca2 0x33a430884791a4a 0x22ec20e842708c2 0x6b40d782fb0c16) (w 0x21cc019889b114a 0x24cc005808b115a 0x40c34f86811aa2 0x2e1c480e10142)) (q (w 0x1a9c69f843b1315 0x1aa426a8689129a 0x257c3f3876d0d12 0x1a143ed89710fba) (w 0xce40286df08b2 0x57c1158c091111 0x13441df888080e3 0x1c61b0807110fa))))) (q (q (q (q (w 0x9fc171823d1519 0xe4410486a68173 0x8dc63f40c785fe 0x46450040d992a6) (w 0x3be3748ace81db 0x67a084c5050e21 0x19dc361411586c6 0x6262818a2282bf)) (q (w 0x19d20cfc5d11089 0x1bbc58441af86c6 0x8263778bae83f7 0x12ca108c67704cd) (w 0x1774618421b8cfa 0xee13d803a846b 0xc4211bcc651ac1 0x4c1cc42678dde))) (q (q (w 0xace21788e484ff 0xf82188c5c11511 0x514187432798ca 0xcc62e08b8c861f) (w 0x28921a4c5c10851 0x16fc42b43758b86 0x16fc49b438b90b2 0x92c0804399927e)) (q (w 0xeee0a58cdc8497 0x176c34e43bf8de6 0x10a61e987fe87c3 0x112e373869b1949) (w 0x52c1df84dd1391 0x1c4070837088c3 0x24dc2e288b08967 0x17265178a768b2f)))) (q (q (q (w 0xdda2e7c47d08dd 0x170c419437783de 0xf3e1e788f28bcf 0xf1c1e489070f99) (w 0x249443c89268c17 0x1a763898b128ceb 0x1e603c85ff0899 0x16a226cbef037d)) (q (w 0x1bb466c405b80ee 0x25c45c886388d87 0x26243b285bd0bd6 0x1c46344839316d6) (w 0x349a389c1231a59 0x246a0a1c50d0286 0x16bc589471d8072 0x23b408e85af8696))) (q (q (w 0x21644fd82e90646 0x250451185190a76 0x206c28686870d2a 0x37523b4c71d0286) (w 0xd2c5b585bd048e 0xc8c18b88ed023a 0x21644a089fb05d2 0x206c444853b0a72)) (q (w 0x1da428a871d0286 0x2fda0a1c50d1446 0x1434369814311b6 0x8020a1c6ed0e3a) (w 0x5de333828b02ee 0x1c0a123c0391161 0x181453b43178a6a 0xea191c57d0b72)))))) (q (q (q (q (q (w 0x13f4275450d8f76 0x28441b244eb81a6 0x1db40dd43658d0a 0xb441db41bb8eb6) (w 0x17e403844fd84e2 0x9c43748b751712 0x2be64680ae8a2b 0x2daa216c0690859)) (q (w 0x383c4e5470385d2 0x1ba45fd476994d2 0x2fd424f8d068f77 0x1594216841508f2) (w 0x24fc339842907aa 0x16f42cb88b10b86 0x207c0a48a428853 0xd0c50987130b2f))) (q (q (w 0x23cc3af84291162 0x284c38947d9859a 0x141c4a5883f068a 0x22542458be9144e) (w 0x1d7c692881f026e 0x10a445882cd11e6 0x26ca3ffc677059e 0x3262401c49f09f2)) (q (w 0x19dc67f8aa31a9e 0x20764d98669095a 0x1ffc42f82cf0fb1 0x24841e7881d0fb3) (w 0xb341678429142e 0x9da1e7c92d103a 0x164430147ff847a 0x12c43ff863b0c7a)))) (q (q (q (w 0x122436d896106fa 0x11f4373853d0c2a 0x141c3ec883e8963 0x12c21e7c92d079e) (w 0x10e45fa8677054e 0xc9a258c1031006 0x19dc25888df0cfa 0x24b2258c3cf125a)) (q (w 0x1eca2c8c3cf1b22 0x12c40a586eb15aa 0x10e45fa88950a7a 0x217c1e7892d1006) (w 0xf3c05f44b18b22 0x1ece50981d8879f 0x524479881f0696 0x12c44a583cf0296))) (q (q (w 0x217c49688b10852 0x308a1e7cd4f0b22 0x128438280db019e 0x155c05e842d0cee) (w 0x290c40f44b1879e 0x12c442f834306ca 0x1d7c16688f30852 0xf3c3cb88b1017e)) (q (w 0x2c40b587008963 0xac46398b97015a 0x1db43ad87ad107e 0x207c3f387dd027a) (w 0x237c0ca83650d0a 0x30dc49f88b1077a 0x35446a783cd126e 0x243c4a18b211a12))))) (q (q (q (q (w 0x10b21dec117079e 0x10b60608d170e2a 0x248463684290779 0xb3447983cf09a2) (w 0x217c258842d059e 0x2d2c0158d8e877b 0x13441e745918cee 0x22c42148a948ebf)) (q (w 0xf7c49f842d059e 0x1204263867f11be 0x308c4a584dd153e 0x248450b849d13ce) (w 0x4ac09a88f30ebe 0x155c33b84b1077a 0x193c63443bd879e 0x10a63298d8e879f))) (q (q (w 0xa72216c35712cd 0x1ccc62e429d859a 0x1d7e1a187b28963 0x1e5e2df857719e5) (w 0x2bca3d9c1a71385 0x122c51347d98216 0x20763ec88be8fff 0xffc20448458ffe)) (q (w 0x22dc5e483648813 0x1c0437386e9117e 0x22e446288310646 0x219c0b581651a06) (w 0xe8c1538c751186 0x11040e141659136 0x1f9c3b6873303b2 0x179445b825b0d0a)))) (q (q (q (w 0x59445a88451092 0x100c32686510caa 0x12bc1e683d10816 0x14408588bd095a) (w 0x230404d889b0baa 0x10240378565141a 0x1a402f87d70942 0x224428389548137)) (q (w 0xa342f288b704b6 0x22f41d188c9116a 0x283444d85d50216 0x1a402f87d70aca) (w 0x1e020b2c09b00de 0x230c0c688991836 0x70e0288c5d0386 0x22dc4aa8813077d))) (q (q (w 0xc8e08588bd04b6 0x59419189930385 0x12842b28a0d0136 0x17c2ea889b0fae) (w 0x136a04dc06f00d2 0xc242f68ae1155e 0x1a246588c7f01b2 0xbd4227853d1196)) (q (w 0x13b431085190e16 0x272457b849b1056 0x42c45e814b0f96 0x232445c88c50de6) (w 0x175c44d85bd0746 0x283c2e588c30aee 0x1f6c4b887dd12be 0x17bc10581cc82cb)))))))) (q (q (q (q (q (q (q (w 0x22f20e1c95f0f5a 0x2eb457b420b8216 0x179a184c6e708aa 0x226c461832384b6) (w 0xf4420a8c0b0b96 0x30444648b7d0136 0x158c299853d0e6e 0x280c0a081170a72)) (q (w 0x102645f8149101a 0x1b6c3c382170171 0x1b9c434860f0896 0x26e04d890a8173) (w 0x102e2de80b91bba 0x240a220c6e71321 0x31c226dc50719d6 0x6ac10045e787e6))) (q (q (w 0x15541b782bf0092 0x39613780e48093 0x6ae20e861514ed 0x35a2137cc291135) (w 0x19540bb4813868a 0xe8c00588c882ef 0x16f42ea848c908b 0xd2c34786df101a)) (q (w 0x2114424448d8a5a 0xe8c46488cb091a 0x17561638d90891b 0x123445b8a030755) (w 0x123645f810b117a 0x1bcc1db826d1b6d 0x22dc5018339058e 0x22fc4348b510dba)))) (q (q (q (w 0xede08588bd1196 0x22da422c4ed1299 0xedc42485d50016 0x283434287db12e2) (w 0xe8c46481b9091a 0x22a1d1c7d9117e 0xe8c44d808b90d2 0xc2420486da8747)) (q (w 0x183c3ec88bf0dce 0x122440643b78746 0x1a143f3876d03b2 0x2e637380b90b7a) (w 0x2e429e84391821 0x212444d881d0896 0xce41b388b706f2 0x22e1d1808b076e))) (q (q (w 0x2e639b852115d1 0x1a142e1826f1bb9 0x9be04588c30916 0x7ac0e384ed0e81) (w 0x230c2e18ddd1136 0x42c39b88c90116 0x2cc42f18784838f 0x1f6c50e87dd0aee)) (q (w 0xe8e2768b0a86f3 0x23042e881eb09b6 0x71c25f8d1f06f2 0x212450e87dd12be) (w 0xce463f88bd16a2 0x9bc3ed89710d9a 0x2324344808b1186 0x15aa0e3c10b0e6e))))) (q (q (q (q (w 0x146409b80f90746 0x23245a8884912a6 0xde608588bd0e6e 0x7ac57c80431181) (w 0x2c9c27684f109ea 0x22e4462882b16fa 0x42c39b88c90d12 0x195403c80488747)) (q (w 0x1c2c4d783d100b6 0x3e416c80f10fae 0x141c3f7813119d6 0xde419c86c90746) (w 0x71c30486070916 0x257c4b88b511092 0x21a413787dd0fb6 0x232445e86c51186))) (q (q (w 0x126045810b0e6e 0x12432684e91055 0x26ba02dc7d9117e 0x1f6445f80490c9a) (w 0x124385871e8093 0xc0459384ed026e 0x25c45a8884900b6 0x9bc3ee87db12be)) (q (w 0x232445e87d9117e 0x226a024c10b0e6e 0x2df43b885d70646 0x45c0a0880d0c42) (w 0xc24244809b0882 0xc2420488c90dce 0x22c461810b0e6e 0x20742ab80491196)))) (q (q (q (w 0x37742458d628093 0x55c5bf405b8b7a 0xa9c434889b13e2 0x103a03cc0490942) (w 0x26e67583d707fe 0x20ac0a4892b1019 0x1f9c50d87990eda 0x226c04d86850fae)) (q (w 0xf7c02d8b151592 0x2324250808b10d2 0x16e024849d0e6e 0xce418483791195) (w 0x63440682bf0292 0x2304415814f1256 0x21a4564890b1436 0x1e1c25086690cb6))) (q (q (w 0x1f9c3b6805b093e 0x25c450e87dd12be 0x1e42e186850fb6 0x1cdc464808b1186) (w 0x12640e8049093a 0xd9c02dcbe11739 0x4540bb82b880f3 0x1240e988b68137)) (q (w 0x22c46185c31136 0x22dc0a5830881e3 0x55e3ec88bf0092 0x1eac0b285d11181) (w 0x22c34281571196 0x22fc0788049116e 0x13f2024c20b0fb2 0xc2440e408b8dd2)))))) (q (q (q (q (q (w 0x16a405c88c881e3 0x10240a088490816 0x12445a80f1026e 0x1a7205cc81d0aae) (w 0x2cc29688c916fa 0x212408588bd0e6e 0x22d408b81370282 0x2e44658049103a)) (q (w 0x1bb43bb4157916e 0x120b2c81d0e6e 0x23443eb400582ae 0x2834461856519f2) (w 0x226c40e86850b86 0x2074245837882af 0x25c402488b5068a 0x55c3ee87db12be))) (q (q (w 0x22dc05c88cb000a 0x170c62a8bec800b 0x283c6cb81568173 0x22f43858b010ffa) (w 0x12445a810b0936 0x59446486f315ee 0xe2450180f11196 0x1640e8557000a)) (q (w 0x16b2024c5070d55 0x61a078c31d0ce2 0x198c334818117a2 0x2f8c665829b1c2a) (w 0xec442183b9026a 0xb34377831d01e2 0x21f415281d110fa 0x55e0a581d08217)))) (q (q (q (w 0x1ef451c4165938a 0x21f40b28a7302ae 0x1bcc0e84157859a 0x196c683415782ae) (w 0x1d6c399844c82cb 0x99c35d4177831e 0x1afc109863a8303 0xa7400241c78bf6)) (q (w 0x82e1838d3c83a7 0x67e6c48ba5033d 0x183c2bc85c70f71 0xb1c51f42678cf2) (w 0x13e4299882684df 0xa965398004853b 0x30f2085c10b0009 0x71a16cc4dd0a1e))) (q (q (w 0xb8c61e85630ac2 0xc225860f0e5a 0x30f20e3c69510fa 0x12171c4fb0a12) (w 0x10dc5484309863a 0x14cc29e8c3c863b 0x11a453086348647 0x521bcc47d03b6)) (q (w 0xc9a1d1c0f710ea 0xede329865b0586 0x9405680b10155 0xffe5428a8718d6) (w 0x1e7c24f82dd0149 0x214040874f0402 0x1cc442810d010e 0x1dc079812d00ea))))) (q (q (q (q (w 0x14d429f874e8103 0x152c2a2874e821b 0x102426889188813 0x43c08689250817) (w 0xdcc16d837f010a 0x3cc040835f06de 0x1dc03a812d110a 0x23e047846e8103)) (q (w 0xfdc1218249009e 0x1e7c06980150226 0x1cc0968ab701fe 0x1dc20480850102) (w 0x3d607a810e81e7 0x1dc096840901e6 0x11c04740f3810a 0x13c22d8096811f))) (q (q (w 0x90c124823d011e 0x1e7c06980150226 0x4b407a8ab701fe 0x214040807300ee) (w 0x1ce2808abc809f 0x434042c4d11249 0x1dc0798919009e 0x102c068810e809f)) (q (w 0x34407f8507124a 0x1d4442804f0402 0x204039874f010e 0x29a2027c077025a) (w 0x33fa03ac70d0376 0x291a03bc2850586 0x17e41ec40818d12 0x23e1cd835f06d2)))) (q (q (q (w 0x8e2068c53509d5 0x8c430481990452 0x2ef411c40f386aa 0xd5411886090332) (w 0x150c25389d281eb 0x228c256410d8d36 0xf92087c4ed0d46 0x9ec4b482af045e)) (q (w 0x19ec2a18a4a8227 0x6ee1f6840c825b 0x8a633b8ce315a5 0x732118c7f70571) (w 0xfbc63c42398c52 0xc1c11c423d8b96 0xb6e13682d48493 0x335a15ec3eb0579))) (q (q (w 0x15ca1aac39f0752 0x224a1b4c57109ba 0x180a1b7c2c1050a 0x17fc568437383de) (w 0xd745f3836315be 0xb144e8437f883a 0x8361068296873f 0x12bc0d08a9d0791)) (q (w 0x29cc0af41a18cee 0xb043418a37165e 0x5941b74297850a 0x55c33b837b046e) (w 0xa5c36282c109a2 0xdec1b74297800a 0x5945e242c18582 0x297c44082c1035e))))))) (q (q (q (q (q (q (w 0x5960028423052e 0x108c01a8a2d125d 0x5960028165145a 0x120c16a85cb06fd) (w 0x51c03d41af86ce 0x6bc58f822312f2 0x19841ae8adf17ce 0x1aec1b182a915e2)) (q (w 0x2f9c2fe86bf0a26 0x202203dc2c70dde 0x1ea0a3c55308f2 0x1ee0b2828f0cde) (w 0x175c1ec806f0f65 0x2b7c2fe807b058a 0xd8c1ae86ef17ce 0xe41f1887c80f7))) (q (q (w 0x6bc545807a835f 0xd4497407b86c6 0xa5e01c89168447 0xd52154c6830de9) (w 0x7ec27089570022 0x2b7c326865705ce 0xb1c6e683b10462 0x46377807b073e)) (q (w 0xb1c1d8826d0fd1 0xb1c1d841fb8dde 0x1ec0fd80108583 0x6b433382be8023) (w 0x6b62e586811872 0x1bbc00882650581 0x2d04612401180f6 0x1eb426888a51232)))) (q (q (q (w 0x1c7414b86850fba 0xdec21541fb9baa 0x1ad4335828d0956 0x132c2bd85fb0d5e) (w 0x137451942c18d06 0xb040a3c1470572 0x1a0c02d8be104fe 0xb1c0828dcd03f6)) (q (w 0x2a2c0d682650dde 0x4140a3805a83f7 0x1a0c13286ef058e 0x13447098c3c828f) (w 0x18ec23c8483080e 0x246213fc2970c6e 0x191426042c18072 0x134449188a50d96))) (q (q (w 0x25c413f86050582 0x1a143f387db0e1a 0x4140a382970a3a 0x6b46ea81fb0bd6) (w 0xba403d86ef0846 0x5940088a8b04ca 0x19643338bde820b 0x174433685f51992)) (q (w 0x1ec0b2828f020a 0x2a2c08a80110642 0xd62008c1af0022 0x2e2a03dc7350ec6) (w 0x151c6e441058f26 0x51e3228c96822b 0x2e4a080c1310201 0x43e0b487ad021e))))) (q (q (q (q (w 0x1cfa0d6c11d101d 0x51c14941af85fe 0x7ee1e888fe828f 0x18e213fc4690b69) (w 0xfd42da42d586e6 0x33a45b342e78c22 0xd564bc8ceb0cca 0xa8a110c2210c05)) (q (w 0x1641e443598512 0x34f202cc0bd00c6 0x89c0ce435d85f6 0x2d4012870086df) (w 0xa441498d011792 0x1c3453782af111a 0x9ec15380950eb6 0xdce4af8c2c816b))) (q (q (w 0x17c21bdc61b1915 0x1f0c0f382511352 0x10ec22c875d14b2 0x325c69786cd09aa) (w 0x1fd44008b271796 0xa9c04a868900ea 0x39a0f3c2fb04f6 0x1d6c3868177177e)) (q (w 0x5a413d82a7012a 0x8a6114800481cf 0x79a192c49f0649 0x2c4459941e7868a) (w 0x79e34f81e686ff 0x2cea1cfc5131069 0x312c45843a9801e 0xc0441a43d9913e)))) (q (q (q (w 0x85403f43e591ce 0x135a03fc0970122 0x541d440918eaa 0xea61758a78842b) (w 0x24634480911705 0xa4a1fbc3430ea1 0x9ec0e78b2701d2 0x141c6a541cf8602)) (q (w 0x9ec1a28a868813 0x134468488a48817 0xf5c6c9440f9baa 0x10de2898cea8857) (w 0x258a226c53111fd 0x379c4e6445b89fe 0xc6e18d8004891b 0xc5c24d8c9b11fd))) (q (q (w 0xe3e1c48847071e 0x15244ac846514b9 0x8424644a78cf6 0x229433d849d094e) (w 0x219437286950072 0x12fe24e8c22891b 0x1bec0cc84510931 0x29f40a789810aba)) (q (w 0x1f943ad8a1d0f4e 0x29c05487e70fb6 0x37542bb8b650d0a 0x22841ef83ef1156) (w 0x22a4183827b09e6 0x1425f8673199e 0x23fc08d83d11642 0x14642a68543108e)))))) (q (q (q (q (q (w 0x19ec45880e30aae 0x12744b741999166 0x22cc246819908a3 0x666459849d176e) (w 0x1236330869b1845 0x66424cc4d11149 0x1a142738dd48333 0x150c4ff88fe897f)) (q (w 0x20a4260c4510a92 0x136e5b38cea89ab 0x1264459819909a9 0xe244d282e08333) (w 0x13a64ca85e489ab 0x1e42a1854911fd 0x66424c889d09d2 0x14f439d40799166))) (q (q (w 0x15b20ccc5710ae6 0x11f439d88ff0a66 0x1bac0a584550332 0x1e64598079114e) (w 0xefc23083790aa9 0x1b7c4af85bd0296 0x14b458083570ff6 0x91c344838f0206)) (q (w 0x1bcc03c86c5114a 0x6120ccc423113a 0x26446ea853103f6 0x1bcc24e873b03d6) (w 0x269c45841858332 0x1e41ab83810312 0x211c211889d030a 0x664379848b0de2)))) (q (q (q (w 0x6142268990830b 0x6160cc86f30e76 0x6640c2814b15e9 0x126445341858de6) (w 0x37520c4c4cd030a 0x17c3c78d5d1aca 0x16f423c8c790826 0x229c24c818908c6)) (q (w 0x10644524189830a 0x254c45882470333 0x7ee3ed897100f2 0x227426a8011196d) (w 0x1b1427681fb06ae 0x1e40c288a70a46 0xa4219864a86f3 0x17ac2ae85870b0a))) (q (q (w 0x19bc41481810236 0x1a1c3208cc70a26 0x1b3c50f81fb1162 0x219445688a112a6) (w 0x148c23c844f0712 0x1f6c4b887dd0f5a 0x62434287e50f4e 0x60603c8185114e)) (q (w 0x6041ab83ad1139 0x3594454868506f2 0x229c26888a507d2 0x6060c48079030a) (w 0x12640c4c3e91799 0x6144538181108e 0xde46a884be8303 0x10f43a4437989da))))) (q (q (q (q (w 0x26943418c410bd2 0x7ec4b88357113a 0x35442bd84bf0fb6 0x229c291838919d6) (w 0x139c24e8079030a 0x214434c8cb083f7 0x37544af867307aa 0x257436f87fb0b7a)) (q (w 0x2e745ed889d06ae 0x7ec6f388b10d62 0x604362849d06f2 0x61445385230206) (w 0x614453849900f2 0xe244be80be83f7 0x2943c74379826a 0x194c32a805f01a6))) (q (q (w 0xf445f480bd11fe 0x34e4328ceb095a 0x1cc107831f00f9 0x662097c421025e) (w 0x66645882471bce 0x20a43ee895f1add 0x4d403c80d3097e 0x13444528d5106f2)) (q (w 0x6040fd88470332 0x3752107c185114e 0x1fcc50786851a12 0x35441bc80791ade) (w 0x211c0cc84d1114a 0x614453818103f6 0x27fc28088fe830b 0x60410781851052)))) (q (q (q (w 0x4dc39d871e8303 0x10e447f4185914e 0x229c0c285350333 0x7ee6ea8684830b) (w 0x1cec453840f0d09 0x83e0fd84e71aca 0x33e42b28cc10f11 0x229c34285bd15f6)) (q (w 0xf5410788a509a2 0xf645bc420f83f6 0x1218fc829113e 0x152c47f43799432) (w 0xa261448004871f 0x121d6c0391285 0x335400242cd859a 0x5ce0b98004881f))) (q (q (w 0x12150c2a10009 0xc34002429f853e 0xc6618c8004861b 0x12151c2a30009) (w 0x19c4002429b8536 0x10ce33b80048843 0x12167c2cf0009 0xb0c002417982f2)) (q (w 0xa1614280048587 0xcb219ac28f0669 0xa1c002432d851e 0xc4e1898004850f) (w 0x1218ac3150009 0xa3c169417f82fe 0x60e147818285a7 0x120c5c28f0315))))))))) (q (q (q (q (q (q (q (q (w 0x26cc00243298652 0x113659c8004887b 0x12230cb210009 0x2b3400244999546) (w 0x13365318004897f 0x1226acaff0009 0xa3c5a444e79632 0x13ae55d800489d3)) (q (w 0x1227dcba30009 0x2e1400244fd9736 0x14c65f180048a13 0x1229acc3b0009) (w 0x2f4400245618e2a 0x15b640380048ac7 0x122bccce30009 0x204400245a99742))) (q (q (w 0x175638280048b5b 0x122f1cc6d0009 0x74400245e9942e 0x17f643f800483a3) (w 0x12303c72f0009 0x30740024237846e 0x192e41280048c43 0x30aa0afc15f0009)) (q (w 0xa3c5e34661851e 0x84610880048cd7 0x120fbc1f70009 0x237400244df89be) (w 0x19de1478c068ce3 0x1234ccccb0009 0xa3c1f04417882e 0xc9e193800487c3)))) (q (q (q (w 0x12125c28f0495 0xef4002469d9006 0xf3e1e78004877b 0x12214c4290009) (w 0x1dc00245918b22 0x55e0ab800480ef 0x121dbc3b70009 0x684002435986b2)) (q (w 0x1607880048343 0xfda078c28f0201 0x170c36f41018166 0xfde133891a851f) (w 0x2dc1a683530e79 0x1e00387010e32 0x16e2351c423122d 0xa8a355c19518c2))) (q (q (w 0x37a189c2870626 0x28745d844e189c2 0x6be17781ae8d5f 0x51e4fb895f028d) (w 0x9ec4c485811509 0x1ad617d8689068a 0x1aee24e8ced01ed 0x1afe24e8ced10e9)) (q (w 0x10e435f86bb0565 0xacc11583c48567 0x19341d184ad07ae 0xace21c849d095e) (w 0x21d415980f70031 0x127421c84af0c9a 0xe8e1f38bb08567 0x1aee37982711901))))) (q (q (q (q (w 0x140c27c89770031 0xc1c23046bf8566 0x1a143ee895f0d52 0x10345e085bd0d12) (w 0x334c1e383c508f6 0x543a5800f17ea 0x141c35f848b12ee 0x13b428284f90a06)) (q (w 0x4ea159c49d0566 0x19245d8413b8916 0x1f6c3ad8a1d0556 0x16ec3ee447b8fce) (w 0x384235fc3070d0a 0x150c36a46c993b6 0x2eea372c67b0d36 0xa82378c50309f2))) (q (q (w 0x11ea37ac64d0cba 0x31dc2d5447b832a 0x1f6c23d8a1d0672 0x64c05882ae8b57) (w 0xf4c2fb8c508327 0x9ec17c8c6a8bef 0xbe41cf89208e0b 0x10ec2f8439f85f6)) (q (w 0x17c617d86a9192e 0x302385c19503a9 0x1c562b28d071592 0x2afa38cc2f91069) (w 0x28ea38fc94f137e 0x84c31b472f85f6 0x9c01d4213955a 0xee13d8bab10f2)))) (q (q (q (w 0x22942e183f711f1 0x1c5643e871487ef 0x1fe20e847f00fd 0xac401f8283016d) (w 0x6542e1847b1492 0x1d6c39c82350e2e 0x234a05bc3450fce 0xa0e13c827b0bca)) (q (w 0x23e417481e90d09 0x2bbc49a8bc31682 0x310c155891b031a 0x24620f4c8a510fa) (w 0x16f42e386850d92 0x2f0c61e82e915b6 0x114c577860f0a8e 0x3bc1b686e910fa))) (q (q (w 0x151c0cf8c3c883b 0x58c003803f0b56 0x2d94148801f013a 0x1ba447b891d05d2) (w 0x2ac414181e901de 0xec48c81950eb6 0x1ccc38687dd0f5a 0x1a143ed8a1d0fce)) (q (w 0x74c20e891b0b86 0xdb404588a510fa 0x45441a403f826a 0x362404e8c3d0416) (w 0x1540298161000e 0x248462e81bf12ca 0x2f0c0b78815049e 0xec48c803f0272)))))) (q (q (q (q (q (w 0x1eb450e81e91562 0x1f6c3ad87330e1a 0x170c34287e70fba 0x247420e891b032a) (w 0x22c45280ef11ee 0x4d40e9828306da 0x19f4137403f90fa 0x4d41b6803f11a6)) (q (w 0x86a01fc6e910fa 0x1afa045c87d0b96 0x2762eb85d11682 0x11c42d3835b0ab9) (w 0x17642bb863f031a 0x7ac30289190442 0x2cac34d84e30dae 0xfc28c8dfd0aa2))) (q (q (w 0x22c48d83670d46 0x2c5c33e887d0042 0xb6c61e40ef8dd2 0x3bc49e88af0d36) (w 0x13cc0b2809d162e 0x21f41d280211242 0x19f421186a30dd2 0x239c09f8835022e)) (q (w 0x3be1638230813b 0x16fc452809b1231 0x246c163809d0b86 0xd9c33e808b01de) (w 0x9bc43e88e70dd2 0x1ba443e83670cfa 0x58c003408b91ce 0x9ec5b28291003e)))) (q (q (q (w 0x259402a80068137 0x9d44908c5d102a 0xba41da816f049e 0xec05689190136) (w 0x28746218ab10326 0x1d6c399870d0f5a 0x1a143f387dd0fb6 0x23dc48e81950b86)) (q (w 0x198202ac27b0dd2 0xa443538b410bd6 0x1f9c3ee870d12be 0x355c61e409b85d2) (w 0x1a142de87bb15b6 0x193c343869b0136 0xc65683b51242 0x15448d8aef0c1e))) (q (q (w 0x229413d86e910fa 0x17ac2e5863680ab 0x2eac3b480ab020e 0x183c13389191682) (w 0xaac48d80ad031e 0x1eb46218193055a 0x1f9c3ee875b0e1a 0xe6c1b583f70d0a)) (q (w 0xb4445280550672 0x24740e980bf04f6 0x214c37488f710fa 0x1da202ac8d3007e) (w 0xaac133818f1682 0x23dc48e833906d6 0x26e469827b114a 0x32b449086871481))))) (q (q (q (q (w 0x257c0c9809b0006 0x1f9c3ee875b0e1a 0x2294374827b0d0a 0x1ee204dc60f11a6) (w 0x88410e81ef09ce 0x1ec42e58637138e 0x26c166810b0e2a 0x21f457786790c1e)) (q (w 0x281401f88530dd2 0x239c02a813f106a 0xaac13c815e8137 0x1f9c3ad83b10672) (w 0x13f204ec2cd0d0a 0x27456f8a9b0c9a 0x27616686e910fa 0x1aa435682250ec1))) (q (q (w 0x181404e82e9054a 0x287417a8b31189e 0xc443ee87db12be 0x248448c84f30d0a) (w 0x2474166810b0e2a 0x22940ca88f710fa 0x58c0b38006813b 0x64c1a980ad0ed2)) (q (w 0x1d6c3868c431562 0x27413d86850fce 0x247404d891b032a 0x281401f885311ee) (w 0x239c02a813f106a 0x30f204dc8d3114a 0xfac6568adb0d36 0x21741b582650c2e)))) (q (q (q (w 0x170c47c83f71236 0x1ba4452809b0b7a 0x1bc0f2409b91ce 0x2b6c6d88603043a) (w 0x183c28a8b750b9a 0x9c416886e910fa 0x2ac40568006813b 0x161c0c6816d14de)) (q (w 0x175c31b85eb0cd6 0x1eb450e869314fa 0x1f743ed875b0e1a 0x16fc2bb86850fce) (w 0x1ba447b891d1232 0x9c4168803f10a6 0x27448d815704f6 0x2ae473813f106a))) (q (q (w 0x2cac33983d51639 0x1c436d8d57187a 0x18dc31e8adb0bf2 0xfc37480ab0ba6) (w 0xfe47382710296 0x28e403789971b25 0x2ae04e85d307aa 0x28740a8818d1471)) (q (w 0x24642df86850fb6 0x246c01f86050156 0x234c02a809b013a 0x1a1201fc8e70116) (w 0xbec4a6405591f2 0x229444f88b3048e 0x26e32286a68117 0x276416830711bd))))))) (q (q (q (q (q (q (w 0x15941978ac91209 0x10fc23c82148157 0x2ae2b2849f0156 0x41e18384f30e0d) (w 0x2ae68380ab01b9 0x6ea06ec505052d 0x111208ac01508f2 0x354a08ac1150906)) (q (w 0x127c10a41398602 0x196461f41578942 0x1ba4641416f8a9e 0x6ee1b886d6833f) (w 0x74e3598dbf0999 0x375207cc48b01f1 0x18c42b841e98156 0xc44f2812508c6))) (q (q (w 0x52423f807f012e 0x2c0403c831e8063 0x91c34287db12e2 0xc6036803080ff) (w 0x22c0f982e516bd 0xeac05289f101be 0x1094250828d017e 0x1fc44e842710ca)) (q (w 0x18c4528039108e 0x21c041856b09da 0xacc018846b08da 0x2272018c14908fe) (w 0x2b5c580889f0756 0x14f442388b30d12 0xc428380490f16 0x1a143ed89710292)))) (q (q (q (w 0x11fc15988a5048e 0x12602b88b28063 0x1802031c6e719f5 0x22cc4a684f509e2) (w 0xe4c12c833900c6 0x227c1ec81230132 0x20a422788a1115a 0x1f9c3b680390302)) (q (w 0xacc45282470d0a 0x76a018c0311016 0x141c03fc1450de6 0x4c458d40838062) (w 0x1a2456b88470a7e 0x20c0248087913e 0x1f6c4b880310a0e 0xacc45282470d0a))) (q (q (w 0xbec4f880be8063 0x4740c683931382 0x16d43b6875b0696 0x118c0f48801108e) (w 0x2c6c043853f08d2 0x91c0a080571166 0xc42de82b3114a 0x38c68a889f0a0e)) (q (w 0x1c42024c50700fe 0x1fe076834b049e 0x45c03f8137108d 0x46403f4083848e) (w 0x20c2b5853f108e 0x22cc0c0889f07b2 0xe4123847d00ae 0x12441482b3114a))))) (q (q (q (q (w 0x22400581b08107 0x157c59485cf108e 0x1dc42e480451166 0x2cfc6d3889f07b2) (w 0x60405583eb057a 0xacc45282470072 0x20c27680490b7a 0xc40f4861108fa)) (q (w 0x87c036824a8063 0x1a7407e80ff017a 0x15ac069855509ca 0xe424586a10282) (w 0xc439d82b3114a 0x1fa024c6c50302 0x229412381190916 0x61203fc8290566))) (q (q (w 0x1fc42380310aae 0xacc452803907b2 0x1260c0889f0092 0x22cc22085330331) (w 0xc6018873b0092 0x11cc12e40498f8a 0x14642f6855d139e 0x1c943a1848102e2)) (q (w 0xd1c4638485113a 0x1e9c6b48397129e 0x22b43f387e50eda 0x13cc02488a51142) (w 0x1fe01888a7024e 0x1a142c080ab1151 0x16ec6b980a900fe 0x229c27982fb020e)))) (q (q (q (w 0x35440f4407f8062 0x1fc3ee80838d0a 0x191434589e7108e 0x13cc61682f50d52) (w 0x1244528031114e 0x1e444f82fb1166 0x12426088a480f3 0x1e645980791052)) (q (w 0xd4203fc545071d 0x120433b40878a46 0x6f442389ef00fe 0x20a44ff8181113e) (w 0xc445380791ade 0xc9a03cc049114a 0x1fe21986830586 0x211c5ee84fb1829))) (q (q (w 0x25c44db895d0a32 0x83c17487db0546 0x19ec4598689164e 0x2572044c65d0cfe) (w 0x22cc4f7820f130a 0x348c33f867b0112 0xc9447f807f113a 0x229c559846101c6)) (q (w 0x229424e8d2b0062 0x227c03c84330092 0x13744b788b280ff 0x1fc1ec8c23164e) (w 0x10cc55985e90d3e 0x229424e803100f2 0x229203cc1810092 0x1fcc50780490106)))))) (q (q (q (q (q (w 0x6246f3407980f2 0x12445280791162 0x287c21a855c80ff 0x1f943f889710f4e) (w 0x37541e687970fb6 0x354423088ab03f6 0x211c4ea834b0a46 0x22cc05588a900fe)) (q (w 0x20a4227868d024e 0x228427685131bce 0x1244528031114e 0x60444f80791162) (w 0x229403c88b10832 0x2cc38240318092 0xd2c5a240498686 0x814534407996a2))) (q (q (w 0x14a4297841a80ff 0x29bc01e89688107 0x1f2430680408113 0x32e436040418efa) (w 0xfa045c6870c82 0xb4401840978712 0x34e22f8aa08133 0x12206fc3b70879)) (q (w 0xd344b540498232 0x41e1a2859881db 0x3c2092c2d1140d 0xc1c35440f18406) (w 0xc491414589da 0x1a5437186b88007 0x13bc191844082e3 0x340418a41818a0a)))) (q (q (q (w 0x8cc66f8a79193e 0x2a9c368803d0c0a 0x25c462489f717fe 0x1d9c2e285bf11f2) (w 0xe4c5b58dc10eca 0x1bb443e891d05d2 0x24646e288e7068a 0x1e5c674871c830b)) (q (w 0x195c34b83cd187a 0x378435e87af0bd6 0x45c28c81850d86 0x24644e483811322) (w 0x248c376866f0a0a 0x60605588d30302 0x1bb431a84651629 0x302a0c2c5d708fa))) (q (q (w 0x6142f58585079a 0x246434287dd0f5a 0x292446941858156 0x16d44918b57031a) (w 0x1c7439683eb0c22 0x61432485750aee 0x1a143f3875b0bae 0x371447380ab1232)) (q (w 0x175c1fe8a14830b 0x19f46d2815513c2 0xce449188d30062 0x17cc589894f111e) (w 0x20d424586ed05f2 0x52440a81171116 0x1c720aac13710a6 0xb3c2bc41998596))))) (q (q (q (q (w 0x2c4c02a82e91816 0x55421081c71246 0x1bb408b813710a6 0x1f740cc88d10ece) (w 0x15670480ab1232 0x10843f3876d02a9 0x17ec0e381710332 0x1bb41718c3d03fe)) (q (w 0x55636980ab1232 0x16fc3af81850061 0x122438e88d3102a 0x238c29e872d0cfa) (w 0x1bb4513885302aa 0x55624580ab1232 0x16340b081a50301 0x190430286350bd6))) (q (q (w 0x302c36786d1079a 0x16fc47c89710e3a 0x2c4c5b787650b7a 0x1eb4055891910fa) (w 0x15a428c811700aa 0x214c1a5848b0dda 0x55449181ff026e 0xbe421086bc80ab)) (q (w 0x155434b805505d2 0xb8c0ff8569026e 0x222c41a848b0dda 0x16fc686405582aa) (w 0x1c7406e818101be 0x214c332811919d2 0x34a402a8a751a42 0x222c41a81551246)))) (q (q (q (w 0x155c37680ab1232 0x2cac49e40558712 0x5c601f892282ab 0x25c44ae8a8110a5) (w 0x248c49086850fb6 0x59401f810b11a6 0xb3438a81d111f2 0xfe1c4855711ce)) (q (w 0xe2401f8a05017d 0x13842d4403f859a 0x15e41e2831b061a 0x11842f4843302ba) (w 0x145a085c2cd1502 0x333c26e864b0612 0xb840a580470eea 0x110c16680bf0182))) (q (q (w 0xc20c2c5e908c2 0xc2414f41a583ca 0xf3c36b41c78842 0x1944333829e83b7) (w 0x7a6138803083cb 0x208c41689751081 0x6142c8810a83d7 0x19a414f410b859a)) (q (w 0x8ac44441858ca6 0xfe085803e83f7 0x302085ca5103e9 0x2ec201fc03f059a) (w 0x61426541f598be 0x103a023c0c1008e 0x198c14f4185826a 0x9041d841ff8c9e)))))))) (q (q (q (q (q (q (w 0x249a101c3610402 0xfa107c8d50d56 0x183c107821589a2 0xec419c82790c0a) (w 0x5cc018808515be 0xa1c374820302fe 0xa14166864b03fe 0x19c40ac860702be)) (q (w 0x101c1084085807e 0x87404286370c76 0x192c3748adf0406 0x19c40ac82cd03fe) (w 0x1a62042c15f050e 0x2d6a0b9c2cd050a 0x1b3c0af880104f2 0x1a2429683570166))) (q (q (w 0x854497885511aa 0x2140c2803f02e6 0x28e42b18ca682e7 0x19a414383870e1e) (w 0x1429881c70762 0x5cc1de84210dde 0x56416681ff030a 0x57a002c0850ce2)) (q (w 0x52c37983b3050e 0x161668671000a 0x271a042c2cd18f5 0xc6415286170156) (w 0x22220afc0050612 0x57a0b9c22b1646 0x14186817315be 0x138c21e415f8d8a)))) (q (q (q (w 0x5ce6ab8b2b0aa2 0x180c2c986f503b5 0x33946fe81730c76 0x12dc15283610c2e) (w 0x141848319007e 0xb344eb815f010a 0x574002830d15be 0x12bc64c842882bf)) (q (w 0x2b720b9c433095a 0x4d40ae82a506be 0x5760028319059a 0x147c0e884ed02e5) (w 0x134449788d510aa 0xc6417482cd007e 0x5740af8309077a 0x1f5201fc005010a))) (q (q (w 0x7444ee85610ff2 0x1401f83a7059a 0x160b28085042a 0x357a01fc05d0061) (w 0x2ac46b405d8a16 0x1f341f1860a810b 0x57e0f0803082bb 0x42a0b2c58f14f5)) (q (w 0x133a085c4b71aba 0x183c2a483f512c2 0x1c6a0b9c6e90cf2 0x183c37281730f62) (w 0x4920b9c8810dd2 0x5a4607412580de 0x4940188db30f72 0x144b487530f5a))))) (q (q (q (q (w 0x172c31b85eb043a 0x1ba433c860f0afa 0x1c419c888115de 0xdb442a80b306d6) (w 0xd9c46a8173122e 0x249428a8266824b 0x22041b58367024a 0x1eec6ab871a824b)) (q (w 0x1a6c4408aef15b6 0x183c33c81250dae 0x29ba092c5cb0dd2 0x26ea0b9c75b06de) (w 0xb1c15a417f8156 0x33a44f9871a830b 0x220433284e31592 0x313c1d141c78b96))) (q (q (w 0x151438d41d18aee 0x116c25541db8a96 0x8d20f0c49d1a8a 0x80e26b81ff88b2) (w 0x182107c645154e 0x4844114061804a 0xb0c05f4211824e 0xe441a4215822e)) (q (w 0x87e159892e8437 0x2e02112c03911a5 0x2682115c3c50792 0x171c0fd42318cda) (w 0x9fc3a54241878a 0x52c2b985711462 0xf140ad824103f6 0x12120c48b0de6)))) (q (q (q (w 0x1a143e687e701ce 0x6c01885c50846 0x1e7c30187cb0d76 0x7c43c68dc50482) (w 0xf4415987c7078a 0x7ea073c3c501c2 0x1e420f8c3c514a2 0x233a073c1f101ce)) (q (w 0x172c0fd41f18d06 0xb9c709842e8483 0x56c07381fb10e2 0x143c606887082b7) (w 0x39c337824102b6 0x56e3d2822b0f4a 0xd620fdc5d70061 0x14e4191422b8866))) (q (q (w 0x91e2a58d348483 0xf820edc53b03b5 0x141db42598bc2 0x67e1b5819e84cf) (w 0x6ea0acc1590341 0x176c3e741a18cfa 0x7de17d81f68377 0x27a137c6090f29)) (q (w 0x177452c409f8782 0x9fe08c8d0c84e3 0x37a0a3c2fb028d 0x55c22640df800a) (w 0xa1e3448d428507 0x84a02cc13d00b1 0x1adc0e942138dc2 0x60b3800083a7)))))) (q (q (q (q (q (w 0x56a003c0a1000d 0x43c1d742a58e9a 0x9a61348030821f 0xc2135c26b0061) (w 0x984018417582ea 0xaf62e6803084c3 0xc2162c2c50061 0x98c018427384e6)) (q (w 0x1ae035803084c7 0xc2037c06f0061 0x5e4018406780ce 0xb26164803082f3) (w 0xc20d1c1a30061 0x69c01841a98352 0xb2e1678030834f 0xc20eec1dd0061))) (q (q (w 0x77c01841e383c6 0x6ce0dc81b28063 0x6d20d8c1b90361 0x6e40c341b58372) (w 0x60e0dc8182830f 0xb4a0efc1b904ed 0xa0405b41b98372 0x165410e8182816f)) (q (w 0x39c3cd42778b36 0x7ec0378410859b 0xb4605588ea859f 0x3ba169c6791929) (w 0x1e8433e83670dd2 0xec17482fb0f9a 0x1c343d683af143a 0x1f9c3ee87db0e66)))) (q (q (q (w 0x113416785bf0d0a 0xb4c3e880ab0f3e 0xf240ad83cb01ce 0x29942dd40ef878e) (w 0xb9619980e085c7 0x39c17283c7059d 0xcc44d587d0859f 0x1f743ed87ad143a)) (q (w 0x2ac3cf86850fce 0x1f1c0ae849d059e 0x1714055879e82bb 0x1a140be879e85cb) (w 0x5743d082fb059a 0xb3c172815b0f8e 0x5f61d7815a82bb 0x16742f58a651859))) (q (q (w 0x1e7c33982e302c2 0x1a143ee895f02fa 0x1e8407082fb0792 0xb940ad83cb01ce) (w 0x13b435f417d859e 0x52c379801b1392 0xb94073815b0d42 0x2ac3cf816902fa)) (q (w 0x6e0ae8791059e 0x56e14282c30d31 0x38420f84250505 0x6e073801b000a) (w 0x38615285390f51 0x183c59183c70b61 0x39e15e87a90796 0x5320aec499030d))))) (q (w 0x122c629417d84e6 0x34140ba8be68507 0xa8a0bac2c502be 0x98c10042a58866) (w 0x24215426384d6 0x13 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,9335092950471451590742),(2,1581108),(3,2150148362716445149295238034014212),(4,1044961571749560453),(5,1040432129907859521),(7,119860593524869),(8,139654956851383),(10,119860593524871),(12,119860593524883),(13,9798992004),(15,10920940888539839766533),(16,9408979023550479835298),(17,178125984538633),(23,17047003262),(24,8560081975006121230376),(25,2576175536713955090868480648921148),(26,17046683745),(28,2072663),(29,7261984144513478249273217291558953),(31,9195020328),(32,7951590967784583843016944327966766),(33,14020088513049668362285),(35,9076766461551426199604),(36,3210026233041367851037),(37,13208422760010325221414),(39,8412431456273702166628),(42,1139534415144861761),(43,140202833838287),(44,950348592354312337),(45,999917327729803447),(46,1153045213423870109),(48,166648580919173126),(49,140202833731774),(50,38085258972469627871150124),(51,9195003944),(53,9731907624),(55,1122344),(56,140200686117036),(57,986391683225870493),(58,130868618329269356340879401),(59,12282265652),(60,38388006850631809420754975),(61,262462633466165444101101944862),(63,11363464595622852960301),(64,4686036004055584063548),(65,123315119551120690450546719),(66,12214632502),(67,1720444883153936415),(68,1396149973036736519),(69,7221164290312465483973489165377604),(71,42540448171630335369731882764370985119),(72,38388006954214600514904086),(73,4422080338314117699579800034803847),(74,1491011),(75,140202095419478),(76,12953526312),(77,1711436585125773363),(78,9297978754047796494389),(79,32040039488516880866050069),(80,67),(81,1044962122244219013),(85,229),(87,3456759802611396243640586916833859183545827332),(90,8782545832198088765692615363829798),(91,34438048578032491633065003509288149041905070841886),(92,933473892936837304670130462761),(99,114859759342613973703311405),(100,1032478867289171909012273487901),(102,1753254225954763819422961832527388271059811970501207703556),(104,9224385467181551575197),(105,9076843046387410673871),(108,1720444885033271343),(110,139103053725792),(111,14765449268),(112,557140423225622190197937340471),(114,102266460979345),(115,74357460959660969791832104),(117,3837341632337058996253),(118,11437373171306787676191),(119,1148506975220318340),(120,5111724359635903712645982817001517),(121,8620910540316525224013882622099503),(122,1052364497245899770231578312751),(123,135255031505111),(124,123709957603485),(128,37782141889190203077427231),(130,557139516642199178836859674678),(131,933445177628094913627862523957),(132,139103053660256),(133,1040449720550473860),(134,631415919036265032420110344324),(135,126035128867289459990110249),(137,421967749342159459622661977496996930535428),(138,127557980160135),(143,711654512695975969),(146,1148544913606451296),(150,17114554583),(151,8080543186434577793156),(156,38388006873149807222063133),(157,123709488111775),(161,1139537164662710374),(162,14020520860264572559389),(163,15385147566805177770004),(167,1612345298226036774),(168,1612349146651205670),(169,1612345298225651719),(170,42540468498603966751893253323924889758),(171,14161658060),(172,120957353115700),(173,12617965620),(174,604183654732187158591085903913),(175,8560118003803140194344),(178,402914927679365975791050091122586361864230),(183,9408911459111648346271),(184,117656200593472),(185,4828255632155160073100154185134072239816581160),(186,38552297592281173938271068807295442984),(187,130870057143776410199203876),(188,90718635196456),(189,468400752277356552),(190,67706930245369193586458664),(191,126458870440032),(192,1139534415145648214),(193,774709854475821097),(194,106115624263846),(195,1026915284114505769),(196,14430101663),(197,1026915284114505781),(201,11437229051169969790983),(204,1693492563549012069),(206,4828255632155160073100154185134072239816556584),(207,1148555360443310255),(208,77380661420844620061180066),(209,127005338427432),(210,8560118009300698333224),(211,127005875298344),(212,127004801294376),(213,77380661429848523801231567),(214,6715263396914370191391),(215,15089999660526313381934),(216,819750800901324841),(217,1035927981531652137),(218,1035923583015108649),(219,1035927981531652230),(220,864792845494951977),(221,4021840609816753848364),(222,4686035998006323879967),(225,126035202730826948493983789),(226,1044962121035686024),(227,609136323059635603835756626016),(228,16980304068),(229,13208337187768711503919),(230,1711437685778645052),(231,7708078258839841491549495354630173),(232,7261909806448783873882737955119110),(233,626467785730337810705343070260),(234,38388006895667805359087654),(235,29318849481636657039179805),(236,11806208975237504294929),(237,1004420928095117408),(238,8560118009300832780328),(239,7084346957107567919145),(240,139102650949794),(241,8560118009300832550952),(242,124807187726388),(243,38388006918185803495940137),(244,12953460776),(245,628928551911639402836749172764),(246,307041168638452088749129302044),(248,968374537145335871),(250,93997819861729392307134505),(251,9002839868166621372477),(252,127557241979016),(253,1908776),(254,2150170653798176453410861072367660),(255,4095636603756207259692),(256,102266259734690),(257,63473212966837597392507728418763554860),(260,1139516819469754525),(261,11363757329598631878676),(262,11363685274753373151252),(263,63473212917308812039744446391174676524),(264,711654509541597217),(265,631425893670504636228209975458),(266,12281348129),(267,1153052362061512877),(269,139102583488540),(271,139652406165600),(272,1135037413527748797),(273,17047486590),(274,139102583701558),(276,968377286326796340),(277,103365100068916),(280,139103590695108),(282,4095636594410358423596),(283,9372054009105553481780),(284,572025879401398332),(286,127008023117957),(288,1148541615004549206),(291,118211392823431),(292,4686036004056255078429),(293,5111711973284187454607561636053045),(294,140202430685341),(300,1711473419906539573),(303,32038895664264827462058000),(304,106114751782952),(305,102266460979240),(307,14161469492),(308,106114751766568),(309,11879686184),(311,38387896246749454301323311),(312,33551455035463848864268334),(313,11879456808),(315,604184865318429929678664278057),(318,1387141674538803220),(319,4685941404821157568541),(321,1044962122244219016),(322,12282388532),(323,115464222261430136812830767),(324,12013690932),(327,4686036001306804994089),(331,139103255052384),(332,4612154448317998604329),(333,103366442385460),(334,140202833830081),(335,1098981675520901172),(336,1098979476094877748),(337,1098981675118133300),(338,103366039732276),(340,1139528915506970783),(345,1843415),(346,104465954168998),(350,15638257704),(352,139103523487844),(353,12416639028),(356,12416639016),(357,12415565864),(360,12885721152),(361,140203236540614),(362,623993719446414914264226988207),(363,15237452002731508555814),(364,9335056925524334592086),(365,1153049061714567341),(368,12953518237),(389,127007553274052),(391,68009198580256246999523472),(392,13909308957866978517030),(393,1098981124422737972),(394,139100906020916),(395,1153045214363123871),(398,1711436586065436741),(402,16376357021),(403,9076897068139643592756),(404,139100905775156),(405,9408978992213727133853),(406,7084401006900166230069),(408,1072164286016540534145626316841),(410,9298010295745312423989),(411,126038633730647414276530217),(420,1072164276793168497290850508841),(424,1720444882952609823),(426,1108019664255164549),(430,11363757335096324431892),(434,3837359652233730662417),(436,1153045214363517088),(441,15385147566806989807669),(442,4685936917165052977193),(443,1135012671898640540),(444,123709487816756),(445,9445881510652964102334),(446,864796144030818462),(447,9076843046387410665607),(450,1035950524204638342),(453,1035953269224841246),(458,1000352269719158940294464241696),(460,1135033565236396137),(463,8154424698183241670709),(468,17614339910880350967769306588158156806),(469,12953510048),(470,8322375767),(471,126035128849273409461723177),(477,140752589668545),(478,16912449588),(479,15101313217),(481,93394205601230858849075253),(484,950348591616016516),(493,15369773261),(498,7896071240446439505981),(499,1468220762757849094),(508,74357461319989074437668999),(510,1035945575865442438),(511,20770505944286248660761481791565717532),(514,1108013615867904137),(516,134155519369363),(517,38385793119740276307656724),(523,13154541620),(524,16980345047),(528,16980549684),(529,15101075639),(530,932334193106534532),(534,115463853326531619520241686),(537,2007092),(539,16979828869),(540,1843405),(542,14765670452),(544,140202833854684),(547,1144045712428351662),(549,140203236532443),(550,14094467124),(552,17114579159),(554,140752589529248),(555,933445176853336177676560818217),(563,1135030266232430748),(573,113945095885355379990126633),(576,14899929271),(582,9408974522703054373020),(587,4501446954581060010003),(588,1098979476094951476),(589,123708817023136),(595,9445881522746920943823),(596,118209782169747),(597,981902929958592674),(598,1802436),(600,15975344268833882185736),(601,140200551833772),(602,16846323932),(607,623995531359238163929127682100),(610,122060220711091),(611,14899929286),(618,9002839868168970739764),(619,14093884496544365289527),(620,9408839394919600980130),(621,13825712261),(623,9298167931629485654068),(624,995397782834741403),(628,1135011021691519029),(629,139102315061300),(631,17114833101),(635,262472305979671133941301526556),(637,968361341596360756),(644,990880987457028148),(646,1052338497703708889209842769924),(653,122408425186410819356295234),(654,1144031963700273247),(655,38388006873161902185701407),(656,140204712845519),(666,140204712501300),(667,14130777965446639697951),(685,1387177408666705956),(689,14093951028),(694,128107534671924),(700,9002898420463295316020),(701,15436906723),(705,1108009217821139103),(708,881482220727887451853708238889),(711,4575283464424686755886),(712,101164264759348),(715,138553565610000),(716,933445177628094913627862581301),(719,421971238626495623837783361260723659489286),(722,1153061707440578720),(724,118207835955252),(726,1099003665753456692),(727,38387896201692564555038751),(730,1071984270166769830),(732,13208364209366676987945),(740,77380550686333686760734917),(743,8781663611061588770958),(746,115459056885812),(748,140200686051494),(753,14429495348),(754,140200686051506),(755,1044962121102794887),(756,14765711412),(760,940944446718709452740103675948),(761,11806208975238309601309),(763,134155788370125),(766,140754468184116),(769,1135037413527748780),(777,9076843046387410395302),(780,15237582609869884022815),(782,51509329287318229683920250671667920900),(783,14631444613),(784,77078356052853981348880436),(785,9335178535360335151292),(786,7181353014),(787,9408947491206262562978),(788,3121256),(790,127008492937414),(793,1396149973305188390),(801,1720444882952806462),(803,1035953271506542656),(805,135802304004148),(826,881482829618542753614930550825),(827,105565331390517),(838,17114521807),(839,38388006850631808145678353),(841,11363649242107862032389),(846,15101288500),(848,15101100189),(849,963876435411075158),(850,12953510024),(855,124825428261902436262141993),(856,9371954918371362455710),(858,314474552784620701765276704800),(863,4612154443369726378013),(878,14093884498192089202719),(879,572025879132880958),(888,1013431426019229760),(891,11437553313092724973609),(892,16980386007),(893,1787965337157812228),(894,886396201694690895436865437737),(895,1751958533056086060),(896,1823994134176776196),(897,851237508540252192),(898,19647332212729982784610326),(900,12655038443398636167190),(901,314474552710815711071929016361),(902,3547445),(905,11806208975237504278545),(908,7895909072372920459317),(909,1008926177124515936),(910,139103657705574),(911,19647258425753688349073437),(912,3547423),(913,1071984270166614182),(915,3568538476257635046128936893837132156448686086),(916,58830784634918),(917,1153045214363574432),(919,37781330218940160975093792),(920,93997782959210404992327709),(921,3547433),(922,1769972931565568044),(924,1783483730447679532),(926,1819512527466643500),(927,1842030525603495980),(935,1026940575633997924),(940,9371990951015598104741),(941,3547447),(942,14942340130748496445506),(943,3837215531546687299601),(948,6247244621162348395399592877989894),(949,8781695141205239062694),(950,3547457),(951,3187015),(952,9408974512256620175567),(953,77078356151936474907369655),(957,2150098843603716459575852614696964),(959,3318087),(960,140203236311206),(961,126035128804232467466305562),(962,1878068121400131634),(969,1013430876330262687),(971,59380540940356),(972,1310855),(977,123709756670111),(979,3514721),(982,3416421),(984,1148544912331382946),(986,53498768002128574111096840),(995,963850593599782998),(997,15101075613),(1001,1860053722890649650),(1002,1008886589873487968),(1007,96718751479049957876768785),(1008,3137845),(1013,4612235510912603635741),(1015,100615985537171),(1016,4685941404820822032415),(1023,17114603679),(1026,572025879535616062),(1033,96718751479049958212427805),(1048,13208332683068834127879),(1049,468410099401359392),(1054,89464347848994209547993124),(1058,995365345026703420),(1063,139102583783488),(1073,9445881497455267430559),(1075,31133566403654604560826376),(1077,3837215530447175655441),(1078,4685941404820822024209),(1079,126459138875433),(1084,13134545706772720951337),(1091,11806353092076122742801),(1095,11806208974137992667153),(1099,123708011643016),(1100,140204176105638),(1128,15503990919),(1144,88517128732700),(1150,1134992872366907445),(1152,15101001885),(1156,31133566403654605366173704),(1158,860288146155643045),(1160,15385071003414905503780),(1161,968375087236456583),(1167,1157565308946088000),(1173,11806479192864413949969),(1182,9445881521098123124919),(1186,76775866352537745550262430),(1190,572025879132864572),(1192,123159665098806),(1193,1720444885033271358),(1197,3383607),(1198,14093884498192760234015),(1199,3416445),(1200,1153061708313116883),(1202,11363757328498919055401),(1205,11437373172956055117855),(1206,1720513060794261566),(1208,3383679),(1210,4686036001856560750623),(1211,15101255887),(1212,16376283269),(1213,123707407458440),(1215,106115221414024),(1216,13208364209916567396422),(1217,1396163717401862163),(1219,9408979022452780179644),(1222,106113677393950),(1223,6789014361455290810398),(1225,2433128),(1226,1679539),(1228,968365188880334983),(1230,2287643992259098345492),(1231,1148519072331612319),(1233,11437445226701668032534),(1234,101709120978984),(1237,15503909074),(1240,9445881522748867313852),(1242,14899929223),(1244,4612172464368527114300),(1245,1035953273654026336),(1246,88521222651934),(1252,140752589652128),(1253,1387138925356941332),(1257,968383332164452484),(1258,4685909879623765975069),(1259,9445881489759491457183),(1265,11437373174605322534943),(1267,17114521759),(1268,963872030854643752),(1270,16980263069),(1273,127557107761288),(1278,11437553318590417354774),(1279,1679517),(1284,88521222914112),(1285,88521222914078),(1288,3088705),(1293,15100780680),(1294,3383655),(1295,1720444883154198590),(1296,116010826260646),(1300,9371806280889343991966),(1301,2576128491667288936085707345477676),(1306,106115221397640),(1310,37783433305389451108974621),(1313,1310865),(1314,1711489367120257146),(1316,11437553318590417354790),(1317,135254830178519),(1318,38385793119740276106379296),(1322,127557107744904),(1323,15570935944),(1325,11806488217657465503775),(1331,127008023134343),(1332,1387141674270367780),(1333,3984960646211910934569),(1334,139099093852317),(1335,1396149973036736550),(1339,77380550686333686760734924),(1341,89464348029142593159110694),(1342,886458763716739102561779728391),(1343,11437553318590417379366),(1345,77378373745326616365777056),(1347,19647332235247982129446932),(1351,1148541615004549255),(1355,14093884489946423107615),(1359,135254628819103),(1362,968375087236694163),(1363,1720444882952634419),(1364,9408947493956786569375),(1365,11437373174605322436639),(1366,9445881522749001547966),(1370,11806479192865823432736),(1372,1044954973471834245),(1375,11437274089915827929119),(1376,16510599383),(1377,115465919361883271307444302),(1380,116009349562505),(1381,7084252354570109820981),(1385,16376324292),(1387,14093884496542821785631),(1388,11806208965891655467037),(1392,314470321470415540720478142508),(1395,1607853794636169276),(1397,135254360244371),(1402,1153045214095073440),(1405,127558449922184),(1406,14905446628855839596585),(1408,14093884498192089145375),(1410,9445746396066401747101),(1411,9372081014208897974367),(1419,1153061707910340784),(1426,3456759802610970310560007358970267057571020804),(1427,1711437685778513980),(1430,9445881521099733713007),(1432,13208364209916567396390),(1435,1139537163991171100),(1438,127556637491333),(1439,127008694124680),(1443,1098999268310794397),(1446,1720444885033402430),(1447,127008693616775),(1448,14093884498192089227295),(1449,9297978754048064987190),(1450,269902968640626434001976442908),(1452,9297978755151536250903),(1454,4686035992508094652447),(1456,1153061709319733421),(1457,11437553330685045284895),(1458,468407350286786580),(1460,123708883902597),(1461,468410099535675424),(1462,3837215530447645442077),(1463,4685941404821627338783),(1465,11806488200064943972400),(1467,1144014365272825887),(1468,3837215534296405893149),(1469,1035953270835454006),(1473,11437553318590417379350),(1483,1000352269719158940293994381341),(1484,9445881522749001416894),(1486,122060220809399),(1487,122060220588179),(1491,106113677393948),(1493,11363649242107862130708),(1496,108202698242201285109932073),(1497,108202698242202934377373737),(1498,14093884489946423025695),(1500,16980263117),(1503,11437373169107428777991),(1508,14905446628856175190060),(1509,208924121587772),(1510,118211393142943),(1513,1720444884831576111),(1514,11806488200064071442464),(1515,10921215642751927107592),(1516,1396185707433091110),(1517,15503966423),(1520,116011430297783),(1523,869299743725289634),(1524,134155183866016),(1530,1135026966690889852),(1532,9298163434072474353694),(1534,13134568226422474448964),(1535,1720444882952659003),(1538,1071986469256954001),(1545,11806488233050628382752),(1547,1148555359436914878),(1548,1148557009576755388),(1551,14429184071),(1552,14093884496543492988990),(1553,9298258014618626179228),(1566,981902380337037398),(1568,118211594346631),(1569,11437445230550093045801),(1570,633902378433319108630298624204),(1572,15237582613718174720022),(1575,13208332683068297371689),(1579,127008023117960),(1580,163284389765161),(1581,4685941420764680347686),(1582,10920936392637465042952),(1583,2941239),(1585,8228216242957416915008),(1591,1108003719927685279),(1593,13134550211474074664996),(1596,127557309087877),(1598,1040453574143000708),(1599,1720444885033402462),(1606,11437445232199360462895),(1608,140202431144134),(1611,14020088513050138124341),(1614,140204712960220),(1616,38387232159450402621153321),(1623,123705863176220),(1624,1711437685778645084),(1626,1107986675685277831),(1638,2150098845719558045365482201071620),(1639,16510542022),(1648,13909417040410885677094),(1652,135255434215631),(1653,1802373),(1659,16376357019),(1662,1148545463832297679),(1664,11363649248705133297709),(1666,8523251547150365376678),(1673,15100780689),(1676,1144040764491153513),(1677,1139548160517439645),(1681,135254360342735),(1682,1302673),(1685,16376283341),(1687,14093884498192558989367),(1690,122060220784775),(1691,11806353092075787255839),(1696,11363487112521276694548),(1698,16980304077),(1699,16980304029),(1700,1044953324808372359),(1704,1892567),(1707,1153061706366836926),(1710,15503909011),(1716,11806353092076257116189),(1719,14020097521897922011165),(1720,1114145),(1722,101165741252744),(1726,4612154428526923341853),(1731,1013406682913554568),(1732,15369609380),(1736,15101001887),(1738,9445746381771073061040),(1741,11437373174605322559519),(1746,9445881522749001294014),(1747,15503843494),(1749,9408979018605227597986),(1761,1310853),(1762,16980385985),(1763,127557309087879),(1780,16979828883),(1783,15504023716),(1784,67405252188283597323616392),(1792,122406174444905658178387972),(1793,8264843959344669630517),(1799,262463237855265752723526688774),(1800,11363649245956488470569),(1801,16980336836),(1802,1144019320927789214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724502 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1603781fb0825 0xb82166c067112d 0x19c06042cf858e 0x1ae03580c285c3) (w 0x1b1411e84791289 0xb8e1f7867f0206 0xb8c4d581c718f9 0x220433f83ef1aba)) (q (w 0x23a404c80c0838f 0xdd46a3883704fe 0x249c4dd8975125a 0x23541ab8519038e) (w 0xb8e02f8ccf0d06 0x1f52172cad3122d 0x12a2173c5e3082e 0x1f5466784ab09ca))) (q (q (w 0x22041eb83d10992 0xbd624e8c410d06 0x10cc4ff83250e35 0x3244280810c8613) (w 0x1c6a086c68d09b6 0x2204086830d8d1a 0xce415f88d4821b 0x282417d8b6b0202)) (q (w 0x1344dd80bd022e 0x494474404d87e6 0x35606a80a48633 0x2204201804d01de) (w 0xa5c49689170156 0x55c18484db021a 0x93442a8501095a 0x1c6c19286550c9a)))) (q (q (q (w 0x282407f404d93fe 0x2352077c2e905f6 0xb240c688e9157e 0x7ec0d280310132) (w 0x19d4639816104c6 0x3fe4928881124e 0x692131c1a90b6d 0x366c12788d50592)) (q (w 0x3f408b8a091066 0xb140fd848f00fa 0x7cc06b816101de 0x249c33a80ff18e6) (w 0x1f743ad87ad05a6 0x17c49286850fce 0xf3402680d50faa 0xc943288655095a))) (q (q (w 0x1c6c280824d10aa 0xa5c496830902ae 0x2ac4ff810d122e 0x98c4dd407d89b6) (w 0x1f5403e85bd0b8a 0x2ac492804d01aa 0x1944326815709b6 0x27fc38d83250caa)) (q (w 0x282404c80c4809b 0x404505407d91d2 0xb2446a80bd022e 0x245c037807d0182) (w 0xa6203ec297125a 0xc6406ac5c505f6 0x23541638a8281af 0xebc50e803b05d2))))) (q (q (q (q (w 0x1f6c399870d0f5a 0x220434287e70fba 0x1ba406a88e90b8a 0x23a450480d7124e) (w 0x2ac492807d01aa 0x27fc0868297125a 0xb5c0e580648077 0xc4425e84b90562)) (q (w 0x15dc0ca8bb10b72 0x1f6c50e87e70eb6 0x215406785d480cb 0x371c3328aab0036) (w 0x172c1698355031a 0x249c1f586790f02 0x1a143f3875b00ca 0x249436289290b8a))) (q (q (w 0x10cc22789170156 0x13423c89ff021a 0x1f601d800511d2 0xf5c2bc80fb0a11) (w 0xb1420a80c507da 0x10cc03782cb03f6 0x3ec26a40cf88f2 0x86465a818702b2)) (q (w 0x1dc161815b050a 0x33c03e88d50cfa 0x10cc02680ab1102 0x4b4186403b8076) (w 0xabc25e8bb0809b 0x1f60ca895b143a 0x247c4c384a70211 0xbe449688e90cde)))) (q (q (q (w 0x33e24e82e9060e 0x308c33980d51249 0x127449680fd825a 0x42425740ff8632) (w 0x3fc6a2871a821b 0x24b207fc68d025a 0x249407f829701ae 0xff420640ff8156)) (q (w 0x1c6c1e88483022a 0x219c2ec88d4849b 0xf3430b8051036a 0x249420685c90826) (w 0x1d1a131c6e9124e 0x15dc13d8e1100fa 0x1edc0a8407d8b82 0x1b5c0c683370c0a))) (q (q (w 0x1a6c49e85d909ba 0x1ba418385c1049a 0x35447483670cfa 0x2ac492892d124e) (w 0x9346ab81aa849b 0x1ba403e88d506ce 0x2ac49280d511d2 0xc1c07f8927122e)) (q (w 0xa5c01d8837125a 0x23543da863e8357 0x265425685e50892 0x98c20a83df00a2) (w 0x23a43748483022a 0x35141e8892d01aa 0x6ac346812d0e36 0x24940b480ff124e)))))) (q (q (q (q (q (w 0x74207fc03b0156 0x1cc40c98747143a 0x30208ac27b1c22 0x45446a82c7080a) (w 0x23a4269879d0ede 0x127425b85bd01aa 0x2ac4924115924e 0x19ec07f81150357)) (q (w 0x215401d8837019e 0xc6208ac92d13ce 0xec496811501fa 0x148408640fd893a) (w 0x3f624e80fd0cde 0x6343318b2d02a1 0xd9c33e85d90bca 0x2ac49283370f6e))) (q (q (w 0x456327848c821b 0x43408a846702a9 0x19f4163862713ae 0x249c374807d11aa) (w 0x249406a80d711d2 0xa5c49680ab060e 0x20dc44080fd122e 0x1f607f85bd0076)) (q (w 0x1274611856d1921 0x6d415b40d78866 0x56c65a84bf06ee 0x1433e82c3050a) (w 0x313c03240fd8866 0x172c49380fd11aa 0x249434287db143a 0x24a448b82970156)))) (q (q (q (w 0x16f403e803b0d8a 0x3fe290810880cb 0x1f403285e901ae 0x4b461140658076) (w 0x10cc2f480ff093a 0x15dc5d888d481af 0x1f6c50e892701fa 0x171406b82970d0a)) (q (w 0xe4419c8c1681ff 0x10f4127869b09ba 0x71431c871b02ae 0x26e42f580ff0c1e) (w 0x104c1e683d107be 0x205c036848f082a 0x1a143f3876d1256 0x2ac18089250b8a))) (q (q (w 0x19406b8297125a 0x20dc03e800511d2 0xb244cf40658076 0xa4c5b2827911aa) (w 0x35e16480c080fb 0x93c01840ff91aa 0x2bc0c681610722 0x9ec05a8a691a02)) (q (w 0x1f405480a701fe 0x1d6c3b6892911f6 0x1a143f3870d03f6 0x2ac4928301122e) (w 0x1bc4f38297125a 0x3fe16580c080fb 0xec41b806f00fa 0x5fa03ec85500ca))))) (q (q (q (q (w 0x30203ec07d0b42 0x6a42da410d80de 0x294073411587e6 0x1994611897919ee) (w 0x1b1444c85b30e46 0x29630781150cf2 0x128407383d71571 0x1cbc19c8aa91846)) (q (w 0x43416580bd022e 0x45403786790d8a 0x39e052818d0c1e 0x1cbc0a8c1170ced) (w 0x295c38d8aa90672 0x39c328843319d2 0x2c46a80a5031a 0x1bc4f38297125a))) (q (q (w 0x21541c4803b0c1e 0x249c03285bd0cf2 0x2d4219415580fa 0x1f9c05280e7031a) (w 0xc04005868511aa 0x24940aa892d057a 0x279c0558917052e 0x24a442a807d124e)) (q (w 0x1f6032803b106e 0x53411082731809 0x10cc26f80c50af2 0x1bc52b80ab0596) (w 0x69c164876a816b 0x45405a804911aa 0xe2441b82bd0c1e 0x12614b89170206)))) (q (q (q (w 0x235405ac2c90219 0xc0402489bb16f2 0x2ac41b8297125a 0x33c5bc88d48093) (w 0x26ec06082cb0592 0x1246a8806f0156 0xec03e8065106e 0x2cc462f8a6e8093)) (q (w 0xce41b3860511aa 0x86410e83b10c6e 0x78c0d2818b031a 0x7ec49389bb0012) (w 0x249409286e903d2 0x26400280ab00de 0x2602488e900ca 0x1ba403882db0099))) (q (q (w 0x27cc1f881b6809b 0x150c16e871b0572 0x86427484d9066a 0x69402683b10042) (w 0x1bc0fd8b1703c6 0x49433d80051102 0xec04c86e903d2 0x2402488e900ca)) (q (w 0x864ba88548013 0x10cc2578a45053d 0x14640ed80208077 0x1261e882e48043) (w 0x263a026c2f505cd 0x18ea032c09900de 0x9b424185ff0742 0x2f9c25580c3088e))))))) (q (q (q (q (q (q (w 0x292c5cf8ac906c6 0xb1c3418b9d00b6 0x12b202dc3e907de 0xfa409a86b105ea) (w 0x220400488e900b6 0x1a0c66788e90756 0xb1c48980c080b7 0x215402481da80e3)) (q (w 0x2ac66782e30c9a 0x1425b8009125e 0x1261f884c711d2 0x6c63c8a9f0c3d) (w 0xfbc33f85cb10aa 0x2449781c71aba 0x263405e407d8092 0x33e0f481a48187))) (q (q (w 0x432073c0691679 0xd5c1ba81158132 0x16c46a8009125e 0x146403e892711d2) (w 0xf344844125898e 0x17dc2068051124a 0x1940ed848313e6 0x193432c812510aa)) (q (w 0x39c3ea84c715d6 0x23a4002805b11aa 0x39e03e89270092 0x26743ab801f0a19) (w 0x14406183571886 0x24940b48c590382 0x16f40fd85d1032a 0x16c46a8009125e)))) (q (q (q (w 0x1f449388e9000a 0x5560fa8c42824b 0x6341558c5f029d 0x55404c81e903c6) (w 0x1413d85bf0aee 0x23a402d88d50356 0x39c1ef807d124e 0x11ec342417f824a)) (q (w 0x23540bf806f0b86 0xf7c03e892700b6 0x36220bfc12501ce 0x1324010899317ae) (w 0x9dc118864d125a 0x1940ca85c3000a 0x24497817f06ae 0x235403e892711d2))) (q (q (w 0x39c201805100b6 0x1a43ea84a5024a 0x1d640c140218092 0x2a7c2558d890093) (w 0x220403480210cb2 0x494073807d000a 0x5fc1ab885500ca 0x16c46a8009125e)) (q (w 0x5fc1ab80c311d2 0x16c46a8009125e 0x144061402191d2 0x24940b48c590382) (w 0x1942e181950042 0x1f4493817f06ae 0x24497805b11aa 0x1c6a010c8e9000a))))) (q (q (q (q (w 0x2154493812f1b4e 0x254c46a83570692 0x2e9c51589ff0756 0xc1c2f6818d106e) (w 0x28744b881c10ab6 0x1ccc38683af021e 0x1f743ed825704a6 0x205c342817b0fce)) (q (w 0x1b403485c502d2 0x24a447d805100de 0xa5c496892f000a 0x245c05589250012) (w 0x2f402dc8e90042 0x24b448b8b5d131a 0x244978021052e 0x5d2010c8e9000a))) (q (q (w 0x9840c582010516 0x69c0f1815f04d2 0x1a9446a4065857a 0x86474805b0042) (w 0xe449680d501ad 0x288202dc9250042 0x1f616489ab034e 0x30e49285c51376)) (q (w 0x4f41a581d9102d 0x24497883711e2 0x380c19b40e78042 0x354496810913da) (w 0x42601086850fba 0x30c24e8d2301ae 0x249402d89170d06 0x16c16180c080b7)))) (q (q (q (w 0xf4c2e88a5480b7 0x16e055805a81af 0x45c47882f916d5 0x1c6c25581f8824b) (w 0x128c4d541759102 0x5d662b848302ea 0x5fe05585bd1376 0x1c0a0bac5cb02e9)) (q (w 0xb2c062829b022e 0x2b4666417982f2 0x2f408b812516d6 0x9ec5c1808901e6) (w 0x1f8c1a2892911f6 0x1f6c50e87e70eb6 0x8402d88d50d0a 0x3382079c009125e))) (q (q (w 0x5e40ca80b90a32 0x740ba892701e6 0x23540bf8685068a 0x24497802100b6) (w 0x87427086c081e7 0x1084151818703e6 0xba440b892d0266 0x2dac07187130602)) (q (w 0xa2405e811701ce 0x25b43f3876d0b52 0x1f6c4b8834501e6 0x16c46a817f0d0a) (w 0x2449780210156 0x6341fc894482eb 0x299c1fd8a490cca 0x744493820f0cfe)))))) (q (q (q (q (q (w 0xbb43bf88170266 0x2e5c5ea871315b2 0x24a408b80e716d6 0x1d6c3b684b7068a) (w 0x1f6c4b88a1d0fce 0x16c46a817f0d0a 0x24bc01080ab124a 0x1f5405e80370012)) (q (w 0x30201bc0f302ea 0xe2401b80e78372 0x20da01bc02100b6 0x2ad413f892d1a8e) (w 0xd1405e8117024a 0x5fc34287e70eda 0x24bc010805b11aa 0xde01b80ff0012))) (q (q (w 0x28ac2f6831d0b09 0x31c32482810466 0x1eb44af89fd0562 0x1f7425d876d0eb6) (w 0x1a1436f88050fce 0x1ad2079c689068a 0x171407f81259ae2 0x245c14b892d01e6)) (q (w 0x23540558925006e 0x24bc49488fb00b6 0x13201bc0210012 0x2b4a026c49d1882) (w 0x12c4493402d805a 0x1a1412d8d5d0fce 0x24942e288170faa 0x2ac037806d00d2)))) (q (q (q (w 0x16e01b80510042 0x24940618d230211 0x127401b80ab00de 0x16c46a804d0d06) (w 0x10cc1618236809b 0x13402f803680b7 0xae412181b4809b 0xa5a061c28d154a)) (q (w 0x57403b40ff809a 0x1a421982850586 0x15f401b802101aa 0x42607f892d0356) (w 0x42446a85c501e5 0x23ec0d580ff125a 0x84004892f1252 0xda010c04d122e))) (q (q (w 0x86010803780de 0xad415d890d03c5 0x32340b98726809b 0x1d404483911306) (w 0x1d6c3b6834104f6 0x171453d40f38e1a 0xa401389ca81ff 0xa6179827c804f)) (q (w 0x95457e8bc90c65 0x136026815e8213 0x260463f81cb03f9 0x1a242bb8ae10d9a) (w 0x17bc0b685868267 0xc142f78ae702bb 0x704029825e82bf 0x1da4053877b14f6))))) (q (q (q (q (w 0x2eac0bb830305e2 0x1a4c3998e1102d2 0x62a029c27b0e1a 0x1ccc0b241738432) (w 0x5543df834d06a6 0x2fd41ef84311762 0x15dc33d812d0996 0x1a3424e8a6b032a)) (q (w 0x6d2096c9e710be 0x198c0cf86d70c1e 0x19ec1b381850bca 0x596055839882ab) (w 0xee41d881351c29 0x68c30941758642 0x6400d4179857a 0x3172007c00f002a))) (q (q (w 0x8fc0ef401584b6 0x2640a583b88033 0x60e04c8d9482ff 0x52c22a829d001d) (w 0x13e4299856e830b 0x68e23e800e833f 0x6a624385ff0c75 0x217c0d5c3571885)) (q (w 0x6d64a5893f11be 0x2bd43958455001d 0xc5c29f800e836f 0x2c1402e800e838b) (w 0x60a02ec14b15ea 0x5fc21181dd1452 0x71415e81e90132 0x60e0a583bb08aa)))) (q (q (q (w 0x3a0e3c53d0309 0x122c0cf85710a7a 0x14cc00741cb88aa 0x714234855483a3) (w 0x126c2b8836914ee 0xfc033801a83b3 0x250a033c28d007f 0x48c5b541db84b2)) (q (w 0xa40dd81468247 0x1bc16480c4828f 0x38045e441dd8282 0xbe46b48d410d26) (w 0x1bc04c889683bf 0x22410383a883c7 0xd0c69b82270726 0x26c20facabf0242))) (q (q (w 0x19e43708dab0426 0x9ac0d441f98c1e 0x197c36a81a10482 0x183c33c81a70b66) (w 0x2db20d0c6e7057a 0x5dc3b441a98232 0x1a143f3870d04f6 0x59c00f89ca82ef)) (q (w 0x268c0ca80ad000e 0x64c38687331886 0x2332003c75b04f6 0x9ec4b2401f800a) (w 0x7f600288ea82cf 0x1d2084c1090729 0x2f84620420185f6 0x556374836702aa)))))))) (q (q (q (q (q (q (q (w 0x17a435980470451 0x83e27f800e808f 0x5c00680130035 0x20e406a882e801b) (w 0x5e225800e8027 0x84e219849d1a55 0x46c4798d47105d 0x1bc52b42198242)) (q (w 0x16041b9421d83f6 0x87400742218ece 0x11442a48543044f 0x1f742c789108463) (w 0x20cc3428347067a 0x26ac49f857716d6 0x24dc47e85c502d2 0x351405588f317f2))) (q (q (w 0x10c424e86c513fe 0x11442a48543001e 0x8fe17d8aca846f 0x9543ee81bb06e5) (w 0x20cc3428347067a 0x13cc06a885716d6 0x2ac218854d0026 0x150c00789ff047e)) (q (w 0x4e11b84510a92 0x1afa11fc3ef0615 0xb44417816909e6 0x150c00789ff0026) (w 0x4e11b84510a92 0x4c4378483047d 0x150c00783d10156 0x4e11884510a92)))) (q (q (q (w 0x55449f812d11bd 0x8c405589370f62 0x150c007801309de 0x4b600684510a92) (w 0x235c11bc167000d 0xebc5e588571262 0x1f744af87e70e1a 0x1bf441d423f8d0a)) (q (w 0xc1c179809d1072 0x1f6c50e823f060a 0x27fc3d881550d0a 0x153425b812d0156) (w 0x3c00984ef0462 0x3422885490a86 0x2ac3d8886e825b 0x15242a1800f025a))) (q (q (w 0x34009823108a2 0x20bc08d884c8027 0x290c08f411b8422 0x150c007854d13fe) (w 0x4c08b84510a92 0x15242a1800f0426 0x114429c800908a2 0x177426b86248013)) (q (w 0x7c455340138bc2 0x8b411a411f84f2 0x55609e8a42825b 0x29fa0f8c23b0365) (w 0x50c4934211832a 0x1ae0a4806a8287 0x8b650e89710265 0x6da118c46b1be1))))) (q (q (q (q (w 0x1720dbc14b0de6 0x1404007405d8de6 0x136c00d423f8a22 0x1a0c3f78c4118de) (w 0x2a7c0074243893a 0x25dc07b800e849b 0x94e00683c881ef 0x12aa12bc00d0849)) (q (w 0x34310425f801a 0x98e006832a84c3 0x2fa2134c00d14d9 0x34104426b801a) (w 0x9f60068b468413 0x2b22140c00d061d 0x340724289801a 0x23e006808e81cb))) (q (q (w 0x162145c00d0551 0x342844059801a 0x74e00681d2851b 0x218a14cc00d13a5) (w 0x340f0429b801a 0x7e600681f883c3 0x682032c00d00c9 0x2a430e400d801a)) (q (w 0x122054c27b014e 0x174406b8d8900d2 0x11e41f482c48093 0x2c405686fa81af) (w 0x68612382568163 0x204a123c503001d 0x6f4425425785f2 0xa7e32784b4853b)))) (q (q (q (w 0x122c05581cb03b1 0x98c60c41d98de6 0x2c9c5aa86a684c7 0x141c22042a38d12) (w 0x5d4170818a8553 0x2ee01f80ba82eb 0x8740ab83ed1b8d 0x19c026418b83f6)) (q (w 0xaf40d3804d8576 0x2ea033c2c90d02 0x2ee164812b0fde 0x72a131c51304c5) (w 0x32c3c142af8dd6 0xb246c840cb8a4e 0x46608c8078856b 0xa5215bc14b055d))) (q (q (w 0x24da14ac2911c1e 0x2ac49842bb8156 0xb5e055893885a7 0x18c30a82170965) (w 0xb6e38e893e842f 0x239a10dc21b107d 0x252a16ec9211b8a 0x26c14942e18072)) (q (w 0x234c00488e08137 0x2504004891a85c7 0x176c2ef858885cb 0xc142f781cc85cf) (w 0x214c004886085e7 0x23d400488e685eb 0x245c004892e8607 0x68e24381a28613)))))) (q (q (q (q (q (w 0x23ca112c22511bd 0x83404d430b909e 0x1fc5b9409b860a 0x224030407f85ee) (w 0xd3c2ad82ad041b 0x834534430584f6 0xd145c181cf06ba 0x15dc0af41cf85f6)) (q (w 0x8cc117880482bf 0x1f9c3998bd301fe 0x1a2434287db12e2 0x836287820e81ff) (w 0x50e49f81431075 0x1f74148857f0f09 0x245a107c7e70e1a 0x2448c422f85ba))) (q (q (w 0x4446942339272 0x186c0b7401191ce 0x172c0fc416f99fa 0x5846f7893683f3) (w 0x247216eca691c22 0x2410f430d875a 0x15a42778240843f 0x37449186e30916)) (q (w 0x90610f82970072 0x18240c8804b0d95 0x210400488348323 0x1f9c386809a852f) (w 0x3a04dc7dd12be 0x1e4c14f815701a2 0x2ff2068c5070872 0x234a187c31d0bda)))) (q (q (q (w 0x4c406843178566 0xaa402b81d081a3 0x10e428380d110c2 0x3c27c84408263) (w 0x210441187710a82 0x10e40fd80ab0262 0x91e27c824683a3 0x13d43ed833f0459)) (q (w 0x1a145b5815f09e2 0x1a2417d85bf129a 0x11043b8824682bf 0x21ba116c1fb0156) (w 0x156c03d42479aa2 0x14640b480ff12a6 0x1c341218ac11072 0x91c3ed89710fce))) (q (q (w 0x30843ae42a98d06 0x1ec39e85ed143e 0x5a407f810f0ab6 0x1a24154885700f7) (w 0x25c43f3870d0fba 0x235a07fc2470fb6 0x1f7434480ff00f6 0x1f6c4b887e70e1a)) (q (w 0x26c0a3407b848e 0x26e3f3870d0fba 0x3fe42b80d11071 0x2f320a3c0b10e71) (w 0x106427f820d04be 0x2d3c1eb801a848f 0xfe0fd803f15f6 0x1320ecc98d03b1))))) (q (q (q (q (w 0x1360d386810592 0xacc48d425f8b7a 0x97e12f82a9924e 0x3c22581251245) (w 0x78c59f88e707d6 0x97c010891911a6 0x604490821d00de 0x49612f8d510042)) (q (w 0x844908055045d 0x97e1398d8680ab 0x49605581250551 0x104a0dbc1b711d9) (w 0x214a139c3eb08ee 0x25ec41a892304fe 0x1bc16481dd001a 0x89a006c1e311ce))) (q (q (w 0x1a1408389230896 0x9cc473800d11a6 0xaf4050806f03c6 0x5cc0c1400d9236) (w 0x7a437982cd02fe 0x1520bfc09902e7 0x360928021001a 0x60e15e806f0505)) (q (w 0x28413f80a91a81 0xd14044827b0e1a 0x89e34287e70eb6 0x9ce46f8dc51199) (w 0x21620c1c1830019 0xce41a582b90b06 0xbe409142838d06 0x206c14185990286)))) (q (q (q (w 0x1a1405082c900d6 0x73c113814280d7 0x1c344af806b11b2 0x1a143f387dd0eb6) (w 0x6dc172893b024a 0x36010800d0306 0x23403c825f0359 0x5e403387a31096)) (q (w 0x13e4257864d0ca2 0xfc1f584a1001e 0x23442458b3f043a 0x3401082fb00de) (w 0xfc03388de807f 0x233201fc00d0072 0x1b14010806702e6 0x67201fc03f134a))) (q (q (w 0x160464b87f501e6 0xbec050885710b6 0x3ce09b867680d7 0xf0c3428a6900d6) (w 0x1a2408382fb16ba 0xa9c00680210142 0x190a035c3450712 0x1c24261875b1002)) (q (w 0x3cc5ac8b071706 0x12dc0378b3f07be 0xe2401c82a70d8a 0x34010806b068a) (w 0x48e079884c80d7 0x7141dd412583c6 0x50e0a586f30936 0x5fc4798b5d0249))))))) (q (q (q (q (q (q (w 0xa9c362802100d6 0xfe0068039007e 0x183c245821d14ed 0xaf403388e10dce) (w 0x2084046825e80cf 0x1934328811d02f2 0xb8443084af0202 0x3c0ab844b09f2)) (q (w 0x234459f821d07d6 0xa9c079406b80de 0x8401f803900ce 0x19c0358389001a) (w 0x34010803f0072 0x23d41f5801680cf 0x1bc0f18b3f043a 0x2ac010803f00ce))) (q (q (w 0x85c54783fc802f 0x874373822d0826 0xfe037848b03f6 0x216441d81191282) (w 0x8438e82b503ba 0x12dc00b82db05f6 0x3cc42c4067801a 0xe2425b82db16ba)) (q (w 0x2a3c1c2406b91b2 0x104c0358941045a 0x1c7424581fb043a 0x3401084b7002e) (w 0x23b2006c06700de 0x8400b800d03c6 0xaf402688d2801b 0x4ac33b40179aa2)))) (q (q (q (w 0x342688016809b 0x134400640178b42 0x32035c5a100cf 0x184149408d83ea) (w 0x156404040618522 0x2a2040c6b50b02 0x2a1c3b2895b0112 0x40c00183391ad2)) (q (w 0xbe4093827b0142 0xc40be86768007 0x1c7c0eb818d02c2 0xbe400182f50686) (w 0x1684006855701c6 0x5c13d82a70712 0xe6a882bd00de 0x27b43328cfd02ad))) (q (q (w 0xaf4001829713fe 0x3a001cd511246 0x1cbc19c816f1552 0x5c2ab80a5031a) (w 0x183c10e8679057a 0x1684006812701c6 0x2de411081d6814b 0x29417a83430be6)) (q (w 0x9ec2d0800d09e6 0xc49082fb1246 0x5c6a880ab1232 0x4841a183fe814b) (w 0x29414b804d05ea 0x34001892105f6 0x9ec15383890b42 0x342688d51002e))))) (q (q (q (q (w 0x256c05440038b42 0x29342058765007a 0xbe44ea82570e0a 0xd1413d80a1024e) (w 0x94c069837e807b 0x10dc32d866502ae 0x86c4ff89ed1bd2 0x20434240a59242)) (q (w 0xbec2cc83c30522 0x28448c803d014a 0x2ac13d85a1001a 0xc1a282bd1aa2) (w 0x168400684d1002e 0xc6a881708007 0xbc0d2401780d6 0xc6a888e68103))) (q (q (w 0x58406740a580d6 0xaf451a8835147a 0x29404c8d5100de 0x5c2d0800d0d12) (w 0x692006c27b00d6 0x2640f486ef02ea 0x354403782bd1242 0xa9c00680a50156)) (q (w 0x3603580170d8a 0x5e473807d1199 0x3544037806511a5 0x344d280170156) (w 0x932001c00300d6 0xe240b8400d8312 0x1963ff884c802f 0x1b9c0e5406b91ea)))) (q (q (q (w 0x29c089407d995e 0x2cc03e820b0d26 0x1eb40ae806b01da 0x1f9c3ee875b0e1a) (w 0x191c16886850aee 0x9ec05088ef11ea 0xa9c0a8406b8156 0x2ad410280ae80fb)) (q (w 0x744053807d1066 0x366c53481db004a 0x1db43ad870d12be 0x1a145b287e70fba) (w 0x1ac17d827b0142 0x1ae001803900ce 0x8743b885330e9d 0x16f468c85bf045a))) (q (q (w 0xc268802100d6 0x19e01c80670156 0x217c26880f30041 0x1f9c3ad8d9b00d7) (w 0x19c0b288f30d0a 0x19e01c82a70006 0x19c03ec1e30041 0x5441cb406789a2)) (q (w 0x2c940c68031049e 0x29a40b0802503f6 0xa9c05082fb06ba 0x29f43b6891d00de) (w 0x1f6c50e85770eb6 0x1c3413d88e71a02 0x8cc2df86850fce 0xc03382e50156)))))) (q (q (q (q (q (w 0x340405081de804b 0xba4045403184f6 0x4841a187d316d6 0x12b44298493079a) (w 0x86c289826913da 0x2484120866f0062 0x1db448e88e7004a 0x29f43ee87ad0e1a)) (q (w 0x28742bb87e70eb6 0x8cc2df86850fb6 0x19c172827b0156 0x5e03380170006) (w 0x2334268803f0041 0xe400b800311ea 0x2a3c1c28412804b 0x1344010822d0916))) (q (q (w 0xc47081fb043a 0xc60378039002e 0x1bc0fd803f0101 0xe4419824f0592) (w 0xb2405f811705f6 0xc01284d10042 0xfc68c40258062 0xc42688021004a)) (q (w 0x9605580390006 0x94018c0b50449 0xadc4a84025802e 0x1344010403f91c2) (w 0x5c01f842300cf 0x19bc1314025804a 0xcb42bd8772807f 0x188c0ab8c9d16c2)))) (q (q (q (w 0x2e645568da505b2 0x20d417c8d690672 0x19f427786e1007e 0xfe34a866f11ce) (w 0x5c01280b511a5 0x149407584f6802f 0x2dac2ed843b0a56 0x28411c894d0dbe)) (q (w 0x1344091834505f6 0x3cc1c5402596ba 0x13440108b5d004a 0x9600180170156) (w 0x212c09b87a30209 0x1f6c276897116a2 0x1a144a6821d0916 0x944668b7b05f6))) (q (q (w 0x5c00184d10042 0x134403e40258156 0x2d8c0354025804a 0x89434287e70eb6) (w 0x2644bf406b8072 0x1d6c5b1885f00d6 0x59411286850fce 0x5c001806f004a)) (q (w 0x27a012c0b50072 0x20142f6820f08b2 0x1a1411c8b650dbe 0xd1405589190b7e) (w 0xbec344891d04f6 0x214c05d883480d7 0x45c2df815f16de 0xb2405580bf1232))))) (q (q (q (q (w 0x28417d806b11a6 0x9448d891d002e 0x454473406b8006 0x62a035c02500d6) (w 0xc9400d8c3d08f2 0x10dc4ff8de913da 0x16fc33782270436 0x2ac48c891b002e)) (q (w 0xc012806b1242 0x10b40b6814680fb 0x14743b48693010e 0x28d44bf883510a6) (w 0x1f4473822f0132 0x28744b880f514fa 0x1f6c3f1875b0e1a 0x16fc2bb81990fce))) (q (q (w 0x9ec055806f1232 0x247400b86c50142 0x1ac49080031236 0x5e0358031004a) (w 0x28446c810711d9 0xc60048034804b 0x131a01ac017043e 0x20fa035cc6303c2)) (q (w 0x12dc113885f009a 0x19da037c035002e 0x35bc4ae882f137a 0x1f6c4b887dd12be) (w 0x1ac426407d919a 0x10b2035c49d1772 0x1ac2918087028e 0x20bc349876902da)))) (q (q (q (w 0x29f403e88f31a8e 0xb4413d80f50aee 0x28447688ef119a 0x1f9c386875b0fc6) (w 0x1a143ed8971143a 0x20601a8003002e 0x6f4416804d1095 0x1c343ad81cf1ade)) (q (w 0x4c3ee895f0fce 0x1a143ed89710102 0x22e00b84b7006a 0x351c5dc82471045) (w 0x89c045849d00de 0x5c01a8081096e 0x1b042fa883880df 0x1e5c15d866f1a8e))) (q (q (w 0x11d42ae84ed0876 0x1cd4013874504ba 0x2b407a80cd15c2 0x23469b8523176a) (w 0xba4175806f0432 0x22450f806112da 0xd14113807f1706 0x1db43f180a104f6)) (q (w 0x1f9c38687210eb6 0x20400987e50f4e 0xd434287db12e2 0x4e0458017096e) (w 0x20b44ea82471095 0x4c46f8d471772 0x5c24e80810116 0xacc0104013806a))))))))) (q (q (q (q (q (q (q (q (w 0x20e2009c0170026 0x12740b280ab13da 0x9e2df80170006 0x9a01acb37127d) (w 0xd400b84b7007a 0x5c25b8003007a 0xacc01b40278026 0x9e0138035802e)) (q (w 0x4c01bc0ab16f5 0xb42013c0270006 0xc037c8ed0b7e 0x182013c013004e) (w 0x168c0488b4d0fc2 0xd1413d82fb0336 0x2164026883a80c3 0x7540de803d00c2))) (q (q (w 0x4c0018017096e 0xc01b8035004e 0x4c001806f0026 0x9c0558d18804f) (w 0x5c00480030026 0x20ea001c0b5022a 0xc416882f0422 0x5e07380028027)) (q (w 0x9403e870b0539 0xc0958de9036a 0x35743f3875b0012 0x221c40740258cee) (w 0x9e001825705f2 0x40c013806b11e5 0x94009814d1ade 0x1f9c3ad876d0cee)))) (q (q (q (w 0x1a146ae87dd12be 0x1a402f801b00da 0x544104013802e 0x4c4a082e30606) (w 0x1a402f801b1aba 0x12dc00b805100da 0x2434287e70e66 0xa62009c0210006)) (q (w 0x1ac42728ceb0952 0x207a00ac4810aa6 0x23f4443881901aa 0x5414582431a4a) (w 0x333c00480030156 0x1db4341849d1a46 0x9600986850fce 0x90c08f8295105d))) (q (q (w 0x64400a818d032e 0xb444768169029e 0x189400480a11aa2 0x1f9c38684b7054e) (w 0x1a143ed8971143a 0x146424e8d230006 0x1a0c66783df0902 0x4e01080250026)) (q (w 0x4c0048031125d 0x21ac00140138566 0x1a4417880c8802b 0xab40bb80ad0b3e) (w 0x28413d83570326 0x1a143f3875b0fba 0x357406140258006 0x1a0c00180690036))))) (q (q (q (q (w 0x251433f82d2804f 0xfc4263841308ba 0x170c2e285bd0012 0xb4a018c05f0006) (w 0x170c2e2849d14ce 0x357416940358006 0x170c2e280690036 0xd400b80378006)) (q (w 0x357400d40178026 0x28c085403580d2 0x1714169403d806a 0x186001804d8b86) (w 0x2f6c209845d1289 0xc401b806107de 0x3522018c5bd0012 0x21ba01bc5bd00be))) (q (q (w 0xdc01e80618092 0xc2de800901ee 0x184001403d8d06 0xd41f789f280c3) (w 0xc4006803700c2 0x1a0c2de8009007a 0x2152009c0170026 0xc2449388d50356)) (q (w 0xd5c42b40178006 0x1d6c0018c430662 0x28743ee87ad0fce 0x193469140318fb6) (w 0x12742568ad3047e 0x35bc0e481b4806b 0x21e41e68035105a 0x1d6c055803111ae)))) (q (q (q (w 0x1f744af87ad0fce 0xc600180090d0a 0x6540b1883d14d1 0x251c17a82e3000e) (w 0x1c3439984b70062 0xc00486850fce 0x81c028817a800f 0x167c53481ed017a)) (q (w 0x20ec04480ad027e 0x941ab86f7085a 0x24ec291808712ba 0x1c42c894111b2) (w 0xe2425b80a1002e 0x1f9c386875b0026 0x2434287db12e2 0x7aa003cd510006))) (q (q (w 0x1bcc28c89c9028a 0x1f744af805d077e 0x1c0a580090d0a 0x6d400bc6890026) (w 0x2434287e70eb6 0x4c0038dc50006 0x250411b82e28063 0x6d4018894705ea)) (q (w 0x1f9c386875b096e 0x371400180090d0a 0x382018c013000e 0x4c1df88d1047a) (w 0xc401ac48b1aba 0x5c1394037800e 0x1c0098389006e 0x5c01a82e2802f)))))) (q (q (q (q (q (w 0x1e25b80070062 0xb1c03880270181 0xc02680070026 0x349409740079aa2) (w 0x5e4ff84db001e 0xc49f8331126d 0x28743ee87ad0fce 0x351412340278fb6)) (q (w 0x2ac00380270063 0x20ec1988838806b 0x2ac00b80351ade 0x1c0c480130006) (w 0x1f744af87ad0fce 0x23a00bc7db143a 0x100c088897f073a 0x131c00d827701b6))) (q (q (w 0x19642a28dc3136a 0x1744006800f0c9a 0x4d400480030092 0xd600381890026) (w 0x3a00bc0170d09 0x1c0c48e131a8a 0x35bc179807a806f 0x21e41e6803711be)) (q (w 0x28400b88d711b2 0x1c08180130712 0x1eb401a82e712be 0x5e00186850fba) (w 0x235449383311249 0x1eb43f38035002e 0x1a143ed8a1d0fba 0xd411940178006)))) (q (q (q (w 0x5c4a082e30662 0x1f743d687e7096e 0xc34287db143a 0x1c09d8d510012) (w 0xd443740178026 0xa244f940358006 0x35741f789ab001a 0x1c2de80350cfe)) (q (w 0xd41d58016806b 0x1e0098007026a 0x217a009c0531045 0x5e00388530072) (w 0x9c16d83310581 0x1eb43f380070006 0x9e3ed8a1d0fba 0x9aa01ac0070615))) (q (q (w 0x248410d866f027a 0x278c2f98815073e 0x1db41a1875f00ea 0xc34287e70eb6) (w 0x384201bc27b000e 0x248448c82690e32 0xf605580070006 0xb7447e812b017d)) (q (w 0x2ac013803d0072 0x5c3f3870d0006 0x8940dc8035006e 0x9e00180070d0a) (w 0x86c337851304f9 0x1d6c5b180251242 0x1c18686850fce 0x942688170804b))))) (q (q (q (q (w 0xb02012c389000e 0x20d402980358156 0x5c18680a10412 0x134449087e7004a) (w 0x1c00186850712 0x960138007044a 0x845b18143002d 0x1d6c0038389045e)) (q (w 0xb8201bc6850fce 0x841178037056e 0x8940138389004a 0x73c4734025800e) (w 0x1f9c386875b000e 0x9e3ee895f04b2 0x384401bc0ab1231 0xc00388e705f6))) (q (q (w 0x1a1426887e70e1a 0x1c2ab8951004a 0xd0c6c882f4807b 0x1c47380270402) (w 0x9e00186850fce 0x405388f1017d 0xd741a0833b14d2 0x1d6c10089e305f6)) (q (w 0xc34287e70e1a 0x3644426404984f6 0x2404417404d96c6 0x14601080030372) (w 0x82c0bb80a70001 0x25ac076835300a2 0x9ec5df870d0142 0x9c02487e70eb6)))) (q (q (q (w 0x257c12c803d0042 0xc0dc86850fba 0x13447a8065004a 0x1f9c3ad80270092) (w 0x1f744af82590372 0x8401280030d0a 0x3540424001807a 0x940018001119a)) (q (w 0x1c4ae81708003 0x9e34287db12e2 0x2b0a014c3050051 0x1cc28d8c3d089e) (w 0x384408782e90bda 0x2ac4ff89190662 0x25c450e87ad0142 0x1cf441a86890fb6))) (q (q (w 0x35bc01487350f92 0x1d6c37b87dd12be 0x1c340b38007123a 0x214c00186850fce) (w 0x4d40b88007004e 0xe24003802710a6 0x2ac42b402789a2 0x14644ba88528053)) (q (w 0x1c37983bb0286 0xe240b880270042 0x1f2c009403d800e 0x1f9c05081430052) (w 0x841c480030d0a 0x1f9c3ad8b63004e 0x216a009c03d0d0a 0x9c01080130286))))))) (q (q (q (q (q (q (w 0x1a143f3875b16c6 0x2ac07f4013807a 0xeec0e382d68093 0xabc420404d8de6) (w 0x9d413682650502 0x384402982e9076a 0x25ac19c804d0de6 0x1f9c386875b0142)) (q (w 0x52c1c480030d0a 0x4c01e80270042 0x61201ec0250002 0x1bcc0a188610b4a) (w 0xabc4a3404d8296 0x840a5804d007a 0x940008013004e 0x9e00389510027))) (q (q (w 0x2143e5809d075d 0xc34287dd004e 0x4c00080250d3e 0x4e00380548003) (w 0xf3422788790259 0x21c54b8a5b05ee 0x5c19b84ad02ae 0x9a428989ed13fe)) (q (w 0x1f743d687e70eda 0xc34287db12e2 0x20546928016804b 0x9441a801504fe) (w 0x248400082a70022 0x2ac16086c5000e 0x4600380211242 0xb0401f8a110331)))) (q (q (q (w 0x25c33780ab03f2 0x40088923000e 0x4600380211242 0x4600885570025) (w 0xc12d81291065 0x2052009c01105f6 0x20d4009802582aa 0xb3c0004013800e)) (q (w 0x1c009883511ce 0x14fc1c140138042 0x15ac0f781f3057e 0x15c23e824b008a) (w 0x55c3e380591436 0x12bc204865b0cd2 0x50433983db07ba 0x1a8400385570d46))) (q (q (w 0x35400140278a0e 0xf40138918807b 0x239c41a80110d3e 0x400985570d46) (w 0x35448c4013800e 0x4400380030156 0x5c43148d6e804f 0x239c35180130022)) (q (w 0x4601380070002 0x21b4170401380ce 0x3444e480170dce 0x96c28381410022) (w 0x4401c881f0006 0x1c10d801302aa 0x11540cf800e802f 0x122013c6e70b4a))))) (q (q (q (q (w 0x1f9c3b68819111e 0x35405582fb0d0a 0xf600980170006 0x10ec0dd804f01e1) (w 0x25341438bff10ae 0x146434481cd15ae 0x1244013856b1272 0x20e40a08507007a)) (q (w 0x257c3f3876d0156 0x1a143ed89710fba 0x35417d83890072 0x5c00180110026) (w 0x9c2728554802f 0x122c07c868119d2 0x162c07788ed0aea 0x5a41d7887901a2))) (q (q (w 0x1f743d6800705a2 0x32bc2ab80030d0a 0x23cc35083cd0a0e 0x5c0098001059e) (w 0x20ba01ec0110072 0x5c0098caf0756 0x165a00bc03d0002 0x4401c88f3002a)) (q (w 0x4c0008423002e 0x2b6460981ba802b 0xa1c27a809b01d2 0x1f9c3b68249129a) (w 0xc34287db12e2 0x10e4007403d860e 0x1a1c36c8533007f 0x1bfc03187c10be2)))) (q (q (q (w 0xcf419c834704aa 0x1ffc0148d7d0352 0xe44af81db0dce 0xb4401e82d70cfa) (w 0xc1c00983af0846 0x1a143ee8017002a 0x600080030022 0x460a48491004d)) (q (w 0x42e280070069 0x1c01b40138006 0x5600180010b8a 0x1b9c622401789a2) (w 0x2d740ec82d0806b 0x10e401a82d703ce 0x16f4055886f0916 0x171400982bb0b86))) (q (q (w 0x8400a80030002 0x20e2003c007002e 0x1a3c08c88191a26 0xa421c803505ae) (w 0x2ac437848b0016 0x21421182d105f6 0x5400b8021000e 0x17142de80130576)) (q (w 0x2e2000c0030002 0x2bac00d40038a32 0x1e33f8a6707ea 0x346a005c68300b5) (w 0xa92009c0010652 0x419484eb0cd2 0x144c14f8012802b 0x9e40b082a48027)))))) (q (q (q (q (q (w 0x8d40c78a49037e 0x31c17482ef025a 0x1d6c399895f0066 0x1f9c3ee84570eda) (w 0x25440286850bba 0x41a28689054e 0x125427880ca802f 0x304c1018d2e8053)) (q (w 0x32c201ac68917aa 0x2d4c422403789ea 0x7c171843d007b 0x2a022c0010d3e) (w 0x148c2d7400b8002 0x13ec0d0823e8093 0x136000849d087a 0x13e00085070879))) (q (q (w 0x170c34280030dbd 0x1b1c1554003868a 0x239a025c6450096 0x18f2028c001000a) (w 0x91411d85cf0abe 0x23441f58da70362 0xa82029c61108fa 0x421940578002)) (q (w 0x16e000828480b3 0x10f202ec0010629 0x44f440618002 0x1a6000844c80cb) (w 0x12fa035c0010931 0x426a406d8002 0x1c6000853480df 0x16a2039c0010ac5)))) (q (q (q (w 0x42d640758002 0x1f600085e280f7 0x17f203fc0010bd1 0x400240818002) (w 0x2160008260800b 0xde2043c0010c95 0x419340898002 0x23600083bc8117)) (q (w 0x1da047c0010b21 0x411440778002 0x25e00082668123 0x56204cc0010455) (w 0x434e409b8002 0x27e00082c2813b 0xc4a051c0010519 0x40e940a58002))) (q (q (w 0x2a600082ca814f 0x852056c00103c9 0x406f40af8002 0x2e6000815a8167) (w 0x3f201dc0010075 0x415240bb8002 0x30e00081fc8183 0x11a00fc001003d)) (q (w 0x410940478002 0x31e29b86dc8003 0x201417782ff03fd 0x11ea064c0330dbe) (w 0x12c4b886cf183e 0x28743f3875b032a 0x1e5c48c404b8fb6 0x18bc1e6837f1236))))) (q (q (q (q (w 0x199424e85eb0c56 0x4c256809b0cb6 0x144c040801513da 0x7bc04940138156) (w 0x26640a681b303e2 0x26200ac79900be 0x13840f982df030e 0x17e055807f00ea)) (q (w 0x6c69a846b0029 0x403e847900be 0x1fc27f820d002b 0x1fc06b820c8037) (w 0x148c147401b8036 0x212a02fc6c516ee 0x1a1202fc05f0006 0x213432383570096))) (q (q (w 0x12e02f80ab003e 0x21642e2852312e9 0x2ac025893111b2 0x17e174894c8097) (w 0x12c049c67f1a45 0x1274289823f011a 0x5204cc07f0152 0x13fc054849d0126)) (q (w 0x2f6a00ac07f041a 0x234611804b09ba 0x1fc0548099002a 0x31200ac49d00b2) (w 0x35c11f409381f6 0x13140fb409980fe 0x164024807d0532 0x4e4411409b8d12)))) (q (q (q (w 0x1fc276809b1096 0x308c67b84dd00ea 0x1fc24e80590236 0x24404780928137) (w 0x2640258a67000e 0x12e03f849d047e 0xec03e82990989 0x1d44ae87fb12be)) (q (w 0x33dc26e801f109a 0x1a240258c230136 0x1fc24e8059011a 0x18ec072814c8097) (w 0x17435b80c508ba 0x11c048808f0c5a 0x299c003861107ea 0x27b4106801b0cfe))) (q (q (w 0x5424e807f0096 0x56674800e800f 0x246c1928087015a 0x20d41748065043a) (w 0x1fac02485c50b7e 0x246402c86890dbe 0x28a00dc0ab0242 0x179c6d3801d041a)) (q (w 0x1ce448d80b10b96 0x6340ca848f1892 0x1f6c17e82ed04a2 0x2dbc3f88c5b102a) (w 0xd142e2875f0d0a 0x2ac48e89190242 0x74032810c803b 0x6c04680130436)))))))) (q (q (q (q (q (w 0x239c429851d068a 0x254362800711a6 0x13441d40078042 0xc24e807d1356) (w 0x23434487eb0152 0x1ea001c031068a 0x164000800d0cba 0xe001800d8156)) (q (w 0x4ac026802d0179 0x1714018808d008a 0xc46b800d0152 0xe0558059093a) (w 0x1f7c009cd251029 0x171434287e70eda 0x2ac48c80650037 0x7400d810c803b))) (q (q (w 0x2ac00188d31232 0x15dc35787da8007 0xf7c2e288ed0d0a 0x318c26380a917b6) (w 0x7c4738001001a 0x1c055800311d6 0x1b1400580018042 0x96c6ba88148007)) (q (w 0x2dbc419802b10a6 0xba405a85c5030e 0x1dc05c809f00d6 0x246402c80af00b6) (w 0xe00080030156 0x4001800b11cd 0x626880050d8a 0x16c0d3806d1a09)))) (q (q (q (w 0x61a001c82d1076 0x29c0d880c103de 0xfac23c80079b8e 0x12bc039820d1b4e) (w 0x2e055865b0cba 0x199424f83d10029 0x1a006c061095a 0x33a423c866718f2)) (q (w 0x341068da707d6 0x232003c0ab0016 0x1ac0c3400b8072 0x2ac1608936802b) (w 0x600080208037 0x24dc05589190df2 0x12dc00d401d8156 0xacc48c401d803a))) (q (q (w 0x2015c0ab0002 0x364442b402d8566 0x240441c83010232 0x2ac00080c30152) (w 0x11e2e18ca08063 0x31c0c68da7007d 0x1d3a01fc001013a 0x172c21c826b00a6)) (q (w 0x2ac09b809d00b2 0x11c498803f10ae 0xc406182a7068a 0x2ac00e802b0002) (w 0x364403c88568063 0x16c057809f03ee 0x16400e803111ae 0x2ac01580010186))))) (q (q (q (q (w 0xae37c8180803b 0xa8a018c5bf061d 0x35f42948083035e 0x177436f80010aae) (w 0x1a143ee895f100a 0x11e054810c807f 0xc4524803f016d 0x1774050819504de)) (q (w 0xd1436f880508b2 0x10c3d687e70eb6 0x171434287dd12be 0x30201fc01d0d12) (w 0x6fc524816104f2 0x3241c682e9031e 0x10c01f80350066 0x1d6c399895f12e2))) (q (q (w 0x1f743ed85dd0eda 0x171434288050fce 0xac0468689008e 0x28400082a7068a) (w 0x1be402a402b803a 0x112019c557011a 0x1ea01ac8d3093a 0x418b805b0592)) (q (w 0xd201fc0ab00b2 0x211201ac8d30112 0x16c04f80b303ee 0xcc01f85c5006a) (w 0x7400080590056 0xac01680508057 0xb61f5800e8057 0xce05489010001)))) (w 0xc045b58117017d 0x186401c882310be 0xac34287db068a 0x6b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,5111771392894620658347804184608796),(2,193),(3,9335151507164963979305),(4,2089175),(5,1015895),(6,16510673116),(7,14631420108),(8,17114603665),(9,117658415185936),(10,73752887540550190257700905),(11,314474552747664170370571100201),(12,7084346956006177234985),(13,14362312804),(14,1040484),(15,12214337590),(16,1835104),(17,178125984538633),(18,117658280968208),(19,140202833739936),(20,15385147557460805148701),(21,1040470),(22,127008224411847),(23,17047003262),(24,114861087508187283341484109),(25,10537132072),(26,55616417576031602092810295),(27,14020097521898660405277),(28,2072663),(29,14020471353108023189626),(30,5111714444629465833558716698861622),(32,7951590967784583843016944327966766),(35,40),(39,15101214877),(41,70126220946841972032061481),(42,117656066457686),(43,134152768077988),(44,245),(45,1499315),(47,851250156950847580),(49,140202833731774),(51,1835095),(52,1720516),(53,134152768077997),(55,1098979476094845061),(56,17114833069),(59,1499300),(64,17181941917),(66,1148557008100360351),(69,1108019661638140087),(70,2064508),(75,1728695),(78,1843419),(79,1515703),(80,67),(82,134152969289885),(84,1515560),(85,229),(89,1802423),(92,1540279),(93,9408974511154088083497),(104,15100797085),(108,1720444885033271343),(110,139103053725792),(114,12483698833),(124,123709957603485),(132,67132504925766283405657929528910331936),(140,38388006850631809420746781),(152,123705595248670),(153,34897343597550057887119129673395410492580658888748),(169,1612345298225651719),(204,1693492563549012069),(209,15101280465),(216,819750800901324841),(225,126035202730826948493983789),(251,9002839868166621372477),(262,16980353230),(273,17047486590),(274,117659959001142),(280,8228180198765087563912),(281,125352782102614),(309,16376365216),(311,38387896246749454301323311),(312,33551455035463848864268334),(324,14161166473),(331,85770363387932),(333,1153061706232332447),(345,1843415),(354,13960265768),(362,623993719446414914264226988207),(368,139646433460311),(370,126452293746774),(385,105561572687936),(392,13909308957866978517030),(402,16376357021),(424,1720444882952609823),(434,3837359652233730662417),(445,9445881510652964102334),(446,864796144030818462),(453,1035953269224841246),(498,7896071240446439505981),(499,1468220762757849094),(516,134155519369363),(529,15101075639),(540,1843405),(587,4501446954581060010003),(601,140200551833772),(631,17114833101),(655,38388006873161902185701407),(769,1135037413527748780),(780,15237582609869884022815),(803,1035953271506542656),(888,1013431426019229760),(896,1823994134176776196),(916,58830784634918),(921,3547433),(922,1769972931565568044),(926,1819512527466643500),(927,1842030525603495980),(941,3547447),(943,3837215531546687299601),(950,3547457),(952,9408974512256620175567),(959,3318087),(982,3416421),(1023,17114603679),(1048,13208332683068834127879),(1049,468410099401359392),(1063,139102583783488),(1152,15101001885),(1173,11806479192864413949969),(1192,123159665098806),(1199,3416445),(1200,1153061708313116883),(1208,3383679),(1265,11437373174605322534943),(1279,1679517),(1294,3383655),(1408,14093884498192089145375),(1448,14093884498192089227295),(1460,123708883902597),(1468,3837215534296405893149),(1497,108202698242202934377373737),(1516,1396185707433091110),(1575,13208332683068297371689),(1593,13134550211474074664996),(1599,1720444885033402462),(1682,1302673),(1687,14093884498192558989367),(1736,15101001887),(1747,15503843494),(1763,127557309087879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724502 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x12dc4258b510449 0x234276805e807f 0xfc01c80b30172 0x1a143ed8971006a) (w 0xcc6c880358056 0xea019c0a90002 0x2c0400f805b012e 0x2346c88689109a)) (q (w 0x12dc0008005109e 0x1f6c4af89710066 0x2a401586850fba 0xb1421c802c8067) (w 0x2741c5802d8916 0x3441d40438156 0x147c08c865b09da 0x278c13c81f70076))) (q (q (w 0x186440087ed0eb6 0x234344804316a2 0x448080590072 0xc1808118801b) (w 0x16401c8043011a 0x3400089010712 0xb2001c0011b22 0x140018647013a)) (q (w 0x405480330b7e 0xe055802b003a 0x5a005c00b0055 0x1f6c4b88d2f0a56) (w 0xac00e85c50d0a 0x34401e826a801b 0x409b80590d3e 0x1f6c4b8800d007e)))) (q (q (q (w 0x7401585c50d0a 0x36001800b013e 0x364400089010069 0xc2e28001001a) (w 0x14426400d803a 0x7040118c72802f 0x1cf43bc870102d6 0x1ca424b8bd90e7e)) (q (w 0x9bc01881950386 0x1ccc3ad85771062 0x1f744af87ad0fce 0x171434287db143a) (w 0x8e344802b003a 0x3a016c005105d 0x10e42e5826b00a6 0x1404e813711da))) (q (q (w 0x17b401b403180b2 0xd600288ee8067 0x2c0400b80230061 0x1f6c4b88001003e) (w 0x7400185c50d0a 0x34050800b0056 0x8e04f8900803f 0xc62bb81c30265)) (q (w 0x113c21186f10165 0x31fc014803104e2 0x429680d906a2 0x2843ed8971143a) (w 0x1f744af8033006a 0x7401585c50d0a 0x5c04f8d90803b 0x7c011802d003a))))) (q (q (q (q (w 0x2c00680030002 0x2ac00a80568003 0x3c2a380848007 0x1b84038829b041a) (w 0x4020400b89de 0x4111400d8e6a 0x5e004801a802b 0xf9a00dc6e10101)) (q (w 0x313c3bf82b102a6 0x287408483431766 0xc44429876d0eb6 0x2c09387e70fb6) (w 0xc0c48e82970332 0x11c0ca85c10b42 0x8400280390002 0x1a005c08d0012))) (q (q (w 0xe4023891b0b96 0x16400d80090016 0x89400a8017011a 0x8ca003c0150012) (w 0x2e00080ab09a2 0x361a0833b0019 0xc4400683650049 0x171448e8577032a)) (q (w 0x3602387db143a 0x371c0d8823b05a9 0xb942e58da707d6 0x113c23c8615001a) (w 0x1a1419289ff001e 0x1a7c02c83030b8a 0x402380ab0012 0x214a006c00b09a2)))) (q (q (q (w 0x20cc5bc825b0026 0x171414b83e5024e 0x2c00080470012 0x418180150042) (w 0x54003800d00ce 0x2542003c0050042 0x1e00a80070012 0x164002809f0115)) (q (w 0x1e00380150cfa 0x3e441080e50461 0x504052875f0512 0x1640988409009e) (w 0x10e4007800511ea 0x171403b88e1013a 0x2ac02380011272 0x218469288208017))) (q (q (w 0x21041808b791256 0x1a143f3876d0016 0x248c47082e10b8a 0x14159807711ea) (w 0x40038939005e 0x9a005c0ab008e 0x3604e81410346 0x1ffc2e28b7910a5)) (q (w 0xc0c11983e5106a 0x1c2ab88d300aa 0x2ac0238009000a 0x6423740018002) (w 0x1a430184010c76 0x18543b8896106fa 0x1b9c00887ff00c6 0x3c29e848b000a)))))) (q (q (w 0x2ac023809d0872 0x1c00680010072 0x159c1bd40018016 0x2da403784b30176) (w 0x2cc001806b01ba 0x402d809f00ee 0x155c00680590012 0x2380070016)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h74 h75 h76 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724502 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1847 100),Z2796⟩,⟨⟨Z331,Z4000,Z331,Z331⟩,(R u57 Z1248 57),(R u100 Z2048 100),(R u121 Z3040 121)⟩,⟨⟨(R Z723 u74 74),Z4088,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1516,(R u106 Z2362 106),Z3325⟩,⟨Z929,Z1602,Z2554,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1338 u74 74),(R u121 (R u106 Z2100 106) 121),Z3166⟩,⟨⟨Z787,Z4131,Z787,Z787⟩,Z1541,Z2390,Z3467⟩,⟨Z968,Z1642,Z2594,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨(R (R u76 (R (R Z615 u74 74) u75 75) 76) u108 108),Z4042,(R (R u76 (R (R Z615 u74 74) u75 75) 76) u108 108),(R (R u76 (R (R Z615 u74 74) u75 75) 76) u108 108)⟩,Z1421,Z2188,Z3209⟩,⟨⟨(R u76 Z816 76),Z4153,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1558,Z2418,Z3540⟩,⟨(R Z1013 u28 28),(R u37 (R u1 Z1677 1) 37),Z2651,Z3810⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3980,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1213,(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4064,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1487 85),(R u101 Z2311 101),(R u120 Z3292 120)⟩,⟨Z883,Z1583,Z2465,Z3606⟩,⟨Z1039,Z1782,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u100 Z1857 100),Z2824⟩,⟨⟨Z346,Z4004,Z346,Z346⟩,(R u121 Z1271 121),(R u120 Z2053 120),(R u57 Z3106 57)⟩,⟨⟨Z753,Z4092,Z753,Z753⟩,Z1520,Z2369,Z3333⟩,⟨Z933,Z1606,Z2564,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),(R u101 Z1896 101),(R u120 Z2893 120)⟩,⟨⟨Z476,Z4026,Z476,Z476⟩,(R Z1362 u28 28),(R u106 Z2160 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z797,Z4135,Z797,Z797⟩,Z1545,Z2398,Z3500⟩,⟨Z972,Z1649,(R Z2618 u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3964,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨Z621,Z4048,Z621,Z621⟩,(R u76 Z1428 76),(R (R Z2219 u75 75) u108 108),Z3231⟩,⟨⟨(R u76 Z821 76),Z4161,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1562,Z2425,Z3564⟩,⟨Z1018,(R u101 (R u65 Z1703 65) 101),(R u100 Z2676 100),Z3820⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3984,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1219,(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z684,Z4070,Z684,Z684⟩,Z1500,(R u101 Z2322 101),(R u120 Z3299 120)⟩,⟨Z898,Z1587,(R Z2482 u108 108),Z3616⟩,⟨(R u21 Z1049 21),(R u100 Z1796 100),(R u101 (R u85 Z2746 85) 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R (R u100 Z1868 100) u108 108),(R u120 Z2838 120)⟩,⟨⟨Z401,Z4008,Z401,Z401⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2057 120),(R u57 Z3118 57)⟩,⟨⟨(R Z773 u75 75),Z4100,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1530,(R u106 Z2373 106),Z3351⟩,⟨Z943,(R (R Z1628 u28 28) u64 64),Z2579,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),Z1905,(R u120 Z2903 120)⟩,⟨⟨Z529,Z4032,Z529,Z529⟩,(R (R Z1366 u28 28) u59 59),(R (R u106 (R Z2167 u74 74) 106) u108 108),Z3198⟩,⟨⟨Z807,Z4141,Z807,Z807⟩,Z1549,Z2409,Z3512⟩,⟨Z983,Z1654,Z2641,Z3780⟩⟩,⟨⟨⟨Z141,Z3968,Z141,Z141⟩,Z1187,(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨⟨Z647,Z4052,Z647,Z647⟩,(R u76 Z1437 76),(R u60 (R u44 Z2229 44) 60),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1569,Z2430,Z3572⟩,⟨Z1027,(R u106 (R u100 Z1749 100) 106),(R u120 (R u100 Z2685 100) 120),Z3830⟩⟩,⟨⟨⟨Z262,Z3988,Z262,Z262⟩,(R u120 Z1226 120),Z2011,(R u121 Z2979 121)⟩,⟨⟨Z701,Z4074,Z701,Z701⟩,Z1506,Z2339,Z3306⟩,⟨Z906,Z1592,(R Z2486 u108 108),Z3632⟩,⟨(R u85 Z1061 85),(R u100 Z1800 100),(R Z2776 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u37 Z1878 37),(R u120 Z2842 120)⟩,⟨⟨Z405,Z4016,Z405,Z405⟩,Z1325,(R u57 Z2083 57),(R u121 Z3138 121)⟩,⟨⟨Z780,Z4125,Z780,Z780⟩,Z1537,Z2382,Z3427⟩,⟨Z954,Z1635,Z2590,Z3722⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3953,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1154,(R u37 Z1911 37),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z608 76),Z4036,(R u76 Z608 76),(R u76 Z608 76)⟩,(R Z1390 u75 75),(R u44 Z2172 44),Z3205⟩,⟨⟨Z811,Z4147,Z811,Z811⟩,Z1553,Z2414,Z3521⟩,⟨Z989,Z1658,Z2645,Z3787⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3974,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1196,(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z656,Z4058,Z656,Z656⟩,Z1470,(R u37 Z2287 37),Z3260⟩,⟨(R u85 (R u65 Z862 65) 85),Z1574,(R u44 Z2442 44),Z3578⟩,⟨Z1033,(R u100 Z1754 100),Z2700,Z3854⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,Z1235,(R u120 (R u100 Z2043 100) 120),(R u121 Z3036 121)⟩,⟨⟨Z712,Z4084,Z712,Z712⟩,Z1512,(R u106 Z2356 106),Z3318⟩,⟨Z923,Z1598,(R u121 Z2516 121),Z3641⟩,⟨(R u85 Z1066 85),Z1810,(R u120 Z2792 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3896,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1076,(R u100 Z1848 100),Z2804⟩,⟨⟨Z333,Z4001,Z333,Z333⟩,(R u57 Z1251 57),(R u120 (R u100 Z2049 100) 120),(R u121 Z3041 121)⟩,⟨⟨Z724,Z4089,Z724,Z724⟩,Z1517,(R u106 Z2366 106),Z3327⟩,⟨Z930,Z1603,Z2560,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u101 Z1892 101),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z450 65),Z4021,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1339 u74 74),(R u121 Z2102 121),Z3178⟩,⟨⟨Z791,Z4132,Z791,Z791⟩,Z1542,Z2392,Z3488⟩,⟨Z969,Z1643,Z2601,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3961,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1166 85),(R u101 Z1936 101),(R u57 Z2924 57)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z4043,(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,(R u76 Z1423 76),(R Z2196 u59 59),Z3210⟩,⟨⟨Z818,Z4158,Z818,Z818⟩,Z1559,Z2420,Z3545⟩,⟨(R Z1014 u28 28),(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60),Z3816⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3981,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1215 120),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,(R u85 Z1490 85),(R u101 Z2313 101),Z3293⟩,⟨Z894,Z1584,Z2470,Z3608⟩,⟨Z1040,Z1784,(R u101 (R u85 Z2736 85) 101),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u100 Z1860 100),(R Z2829 u56 56)⟩,⟨⟨(R Z349 u69 69),Z4005,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R u120 (R u100 Z2054 100) 120),(R u57 Z3111 57)⟩,⟨⟨Z760,Z4093,Z760,Z760⟩,Z1524,Z2370,Z3337⟩,⟨Z934,Z1614,(R Z2565 u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1132 21),(R u101 Z1898 101),(R u120 Z2896 120)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4027,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R (R Z1363 u28 28) u59 59),(R (R u106 Z2164 106) u108 108),(R Z3183 u58 58)⟩,⟨⟨(R u76 Z804 76),Z4136,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1546,Z2399,Z3505⟩,⟨Z979,Z1650,(R Z2619 u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1171 85),(R u101 Z1940 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z622,Z4049,Z622,Z622⟩,Z1431,(R (R Z2220 u75 75) u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z822 76),Z4167,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1563,Z2426,Z3566⟩,⟨Z1020,(R u101 (R u65 Z1704 65) 101),(R u120 (R u100 Z2679 100) 120),Z3821⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3985,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u120 Z1221 120),(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨⟨Z687,Z4071,Z687,Z687⟩,Z1501,Z2325,Z3300⟩,⟨Z899,Z1588,(R Z2483 u108 108),Z3618⟩,⟨(R u21 Z1053 21),(R u100 Z1797 100),Z2753,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R (R u100 Z1869 100) u108 108),(R u120 Z2839 120)⟩,⟨⟨Z402,Z4013,Z402,Z402⟩,(R (R Z1311 u28 28) u58 58),Z2064,(R u57 Z3124 57)⟩,⟨⟨(R Z775 u75 75),Z4101,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1532,(R u106 Z2374 106),Z3412⟩,⟨Z944,(R (R Z1629 u28 28) u64 64),Z2580,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R u37 Z1906 37),(R u120 Z2904 120)⟩,⟨⟨Z531,Z4033,Z531,Z531⟩,Z1372,(R u106 (R Z2168 u74 74) 106),Z3200⟩,⟨⟨(R u76 Z808 76),Z4142,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1550,Z2411,Z3515⟩,⟨Z984,Z1655,Z2642,Z3783⟩⟩,⟨⟨⟨Z147,Z3971,Z147,Z147⟩,Z1188,(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨⟨Z648,Z4055,Z648,Z648⟩,(R Z1442 u124 124),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),(R Z3237 u59 59)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1570,Z2432,Z3574⟩,⟨Z1029,(R u100 Z1750 100),(R u120 Z2686 120),Z3833⟩⟩,⟨⟨⟨Z284,Z3989,Z284,Z284⟩,(R u120 Z1227 120),Z2020,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,Z1507,Z2345,(R u120 Z3310 120)⟩,⟨Z920,Z1595,(R Z2487 u108 108),Z3635⟩,⟨(R u85 Z1062 85),(R u100 Z1801 100),(R Z2777 u56 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),Z2849⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,(R Z1335 u74 74),(R Z2086 u42 42),(R u121 Z3143 121)⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,Z1538,Z2385,Z3445⟩,⟨Z956,Z1637,Z2591,Z3724⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3954,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u37 Z1913 37),(R u120 Z2909 120)⟩,⟨⟨(R u76 (R (R Z612 u74 74) u75 75) 76),Z4037,(R u76 (R (R Z612 u74 74) u75 75) 76),(R u76 (R (R Z612 u74 74) u75 75) 76)⟩,(R Z1391 u75 75),(R u44 Z2177 44),Z3206⟩,⟨⟨Z813,Z4148,Z813,Z813⟩,Z1554,Z2415,Z3522⟩,⟨Z990,Z1659,Z2646,Z3789⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3975,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1199,(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,(R u85 Z1475 85),Z2299,Z3261⟩,⟨(R u85 (R u65 Z868 65) 85),Z1577,(R u44 Z2448 44),Z3579⟩,⟨Z1036,(R u106 Z1755 106),(R u37 (R u21 Z2710 21) 37),Z3858⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3997,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1239 57),(R u100 Z2044 100),(R u121 Z3037 121)⟩,⟨⟨Z713,Z4085,Z713,Z713⟩,Z1513,Z2358,Z3321⟩,⟨Z924,Z1599,Z2537,Z3642⟩,⟨(R u85 Z1068 85),Z1811,(R u120 Z2793 120),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3897,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),(R u100 Z1854 100),Z2806⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,(R u121 Z1265 121),(R u100 Z2050 100),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z747,Z4090,Z747,Z747⟩,Z1518,(R u106 Z2367 106),Z3328⟩,⟨Z931,Z1604,(R Z2562 u58 58),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u101 Z1894 101),(R u120 Z2888 120)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4024,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R Z1340 u74 74),(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,Z1543,Z2394,Z3491⟩,⟨Z970,Z1646,(R Z2615 u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4044,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,Z1425,(R Z2217 u108 108),Z3211⟩,⟨⟨Z819,Z4159,Z819,Z819⟩,Z1560,Z2421,Z3546⟩,⟨(R Z1015 u28 28),(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60),Z3817⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3982,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1217 120),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z677,Z4066,Z677,Z677⟩,(R u85 Z1493 85),(R u101 Z2317 101),Z3294⟩,⟨Z896,Z1585,Z2476,Z3614⟩,⟨Z1041,Z1785,(R u101 (R u85 Z2742 85) 101),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R (R u100 Z1865 100) u108 108),(R Z2830 u56 56)⟩,⟨⟨(R Z352 u69 69),Z4006,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1277 121),(R u100 Z2055 100),(R u57 Z3112 57)⟩,⟨⟨(R Z771 u75 75),Z4094,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1527,Z2371,Z3339⟩,⟨Z936,Z1620,(R Z2566 u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u101 Z1901 101),(R u120 Z2898 120)⟩,⟨⟨Z524,Z4028,Z524,Z524⟩,(R (R Z1364 u28 28) u59 59),(R (R u106 (R Z2165 u74 74) 106) u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z805,Z4139,Z805,Z805⟩,Z1547,Z2401,Z3508⟩,⟨Z980,Z1651,Z2627,Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z1957,(R u121 Z2930 121)⟩,⟨⟨(R Z643 u5 5),Z4050,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u76 Z1432 76),(R (R Z2221 u75 75) u108 108),(R (R Z3233 u59 59) u64 64)⟩,⟨Z827,Z1565,Z2427,Z3568⟩,⟨Z1021,Z1712,(R u120 Z2680 120),Z3823⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3986,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u120 Z1223 120),(R u101 Z2000 101),(R u121 Z2977 121)⟩,⟨⟨Z690,Z4072,Z690,Z690⟩,Z1503,Z2329,(R u120 Z3304 120)⟩,⟨Z901,Z1589,(R Z2484 u108 108),Z3619⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z1798 100),Z2770,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R (R u100 Z1870 100) u108 108),(R u120 Z2840 120)⟩,⟨⟨Z403,Z4014,Z403,Z403⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨⟨(R Z776 u75 75),Z4102,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1533,Z2375,Z3417⟩,⟨Z945,(R (R Z1631 u28 28) u64 64),Z2588,Z3719⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3951,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1143 21),(R u37 Z1908 37),(R u120 Z2906 120)⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R Z1388 u75 75),(R (R u106 (R Z2169 u74 74) 106) u108 108),Z3202⟩,⟨⟨(R u76 Z809 76),Z4143,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1551,Z2412,Z3517⟩,⟨Z985,Z1656,Z2643,Z3784⟩⟩,⟨⟨⟨Z153,Z3972,Z153,Z153⟩,Z1193,(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨⟨Z651,Z4056,Z651,Z651⟩,(R u21 Z1449 21),(R u37 Z2278 37),Z3258⟩,⟨(R u21 (R u1 Z847 1) 21),Z1571,Z2434,Z3575⟩,⟨Z1031,(R u106 (R u100 Z1752 100) 106),(R u100 Z2689 100),Z3835⟩⟩,⟨⟨⟨Z287,Z3990,Z287,Z287⟩,(R u120 Z1228 120),Z2026,(R u121 Z2981 121)⟩,⟨⟨Z706,Z4078,Z706,Z706⟩,Z1510,Z2349,(R Z3313 u124 124)⟩,⟨Z921,Z1596,Z2488,Z3637⟩,⟨(R u85 Z1064 85),Z1808,(R u120 Z2790 120),Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,(R u85 Z1109 85),(R u101 Z1889 101),Z2850⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1336,(R u121 (R u106 Z2093 106) 121),(R u121 Z3144 121)⟩,⟨⟨Z785,Z4127,Z785,Z785⟩,Z1539,Z2388,Z3458⟩,⟨Z959,Z1639,Z2592,Z3725⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R u120 Z2910 120)⟩,⟨⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u108 108),Z4040,(R (R u76 (R (R Z613 u74 74) u75 75) 76) u108 108),(R (R u76 (R (R Z613 u74 74) u75 75) 76) u108 108)⟩,(R Z1392 u75 75),(R u44 Z2179 44),Z3207⟩,⟨⟨(R u76 Z814 76),Z4149,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1556,Z2416,Z3524⟩,⟨Z993,(R u37 (R u1 Z1666 1) 37),Z2647,Z3791⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3976,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1205 u56 56),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨⟨(R Z666 u69 69),Z4060,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1478 85),(R u101 Z2304 101),Z3262⟩,⟨(R u85 (R u65 Z873 65) 85),Z1580,(R Z2459 u64 64),Z3591⟩,⟨Z1037,(R u106 Z1758 106),(R u37 (R u21 Z2716 21) 37),Z3859⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3998,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R u121 Z3038 121)⟩,⟨⟨(R Z719 u74 74),Z4086,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1514,Z2359,Z3322⟩,⟨Z925,Z1600,Z2541,Z3644⟩,⟨(R u85 Z1069 85),Z1817,(R u120 Z2794 120),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),(R u100 Z1856 100),Z2823⟩,⟨⟨Z335,Z4003,Z335,Z335⟩,(R u121 Z1268 121),(R u120 Z2051 120),Z3105⟩,⟨⟨Z748,Z4091,Z748,Z748⟩,Z1519,(R u106 Z2368 106),Z3331⟩,⟨Z932,Z1605,(R Z2563 u58 58),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3942,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),(R u101 Z1895 101),(R u120 Z2892 120)⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,Z1341,(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z793,Z4134,Z793,Z793⟩,Z1544,Z2395,Z3495⟩,⟨Z971,Z1648,(R Z2616 u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,(R u76 Z1426 76),(R (R Z2218 u75 75) u108 108),Z3226⟩,⟨⟨(R u76 Z820 76),Z4160,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1561,Z2424,Z3563⟩,⟨Z1017,(R u101 (R u65 Z1698 65) 101),(R u120 Z2674 120),Z3818⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3983,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1218 120),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z683,Z4069,Z683,Z683⟩,Z1496,(R u101 Z2320 101),(R u120 Z3298 120)⟩,⟨Z897,Z1586,Z2477,Z3615⟩,⟨(R u21 Z1044 21),(R Z1787 u36 36),(R u101 (R u85 Z2745 85) 101),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R (R u100 Z1866 100) u108 108),(R u120 Z2837 120)⟩,⟨⟨Z392,Z4007,Z392,Z392⟩,Z1288,(R u120 (R u100 Z2056 100) 120),(R u57 Z3117 57)⟩,⟨⟨(R Z772 u75 75),Z4099,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1529,(R u106 Z2372 106),Z3341⟩,⟨Z941,(R Z1627 u28 28),(R Z2567 u58 58),Z3703⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3946,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2899 120)⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,(R (R Z1365 u28 28) u59 59),(R (R u106 (R Z2166 u74 74) 106) u108 108),Z3193⟩,⟨⟨Z806,Z4140,Z806,Z806⟩,Z1548,Z2402,Z3509⟩,⟨Z982,Z1652,Z2639,Z3778⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3967,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1182,Z1958,(R u121 Z2931 121)⟩,⟨⟨Z645,Z4051,Z645,Z645⟩,(R u76 Z1434 76),(R Z2222 u75 75),(R (R Z3234 u59 59) u64 64)⟩,⟨Z830,Z1566,Z2428,Z3570⟩,⟨Z1022,(R (R Z1734 u36 36) u42 42),(R u100 Z2683 100),Z3825⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3987,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u120 Z1224 120),Z2009,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z695,Z4073,Z695,Z695⟩,Z1504,Z2332,(R u120 Z3305 120)⟩,⟨Z903,Z1591,Z2485,Z3620⟩,⟨(R u85 Z1060 85),(R u100 Z1799 100),Z2771,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u37 Z1874 37),(R u120 Z2841 120)⟩,⟨⟨Z404,Z4015,Z404,Z404⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,Z1536,Z2379,Z3425⟩,⟨Z946,(R (R Z1632 u28 28) u64 64),Z2589,Z3721⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R u21 Z1144 21),(R u37 Z1910 37),(R u120 Z2907 120)⟩,⟨⟨(R Z534 u12 12),Z4035,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1389,Z2170,Z3204⟩,⟨⟨(R u76 Z810 76),Z4146,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1552,Z2413,Z3519⟩,⟨Z988,Z1657,Z2644,Z3786⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3973,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1194,(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨Z654,Z4057,Z654,Z654⟩,(R u21 Z1462 21),(R u37 Z2281 37),Z3259⟩,⟨(R u21 (R u1 Z849 1) 21),Z1572,Z2435,Z3577⟩,⟨Z1032,(R u106 (R u100 Z1753 100) 106),(R u120 (R u100 Z2692 100) 120),Z3841⟩⟩,⟨⟨⟨Z288,Z3991,Z288,Z288⟩,Z1229,(R u100 Z2042 100),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z707,Z4083,Z707,Z707⟩,Z1511,(R Z2351 u42 42),Z3317⟩,⟨Z922,Z1597,(R u57 Z2490 57),Z3639⟩,⟨(R u85 Z1065 85),Z1809,(R u120 Z2791 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u101 Z1890 101),Z2858⟩,⟨⟨(R u1 Z415 1),Z4019,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1337 u74 74),(R u121 (R u106 Z2096 106) 121),Z3158⟩,⟨⟨Z786,Z4128,Z786,Z786⟩,Z1540,Z2389,Z3465⟩,⟨Z967,Z1640,Z2593,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1158 85),(R u101 Z1933 101),(R u120 Z2911 120)⟩,⟨⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u108 108),Z4041,(R (R u76 (R (R Z614 u74 74) u75 75) 76) u108 108),(R (R u76 (R (R Z614 u74 74) u75 75) 76) u108 108)⟩,(R Z1393 u75 75),Z2181,Z3208⟩,⟨⟨(R u76 Z815 76),Z4152,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1557,Z2417,Z3525⟩,⟨(R Z1011 u28 28),(R u37 (R u1 Z1672 1) 37),(R u60 Z2649 60),Z3792⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3979,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R Z1206 u56 56),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨(R Z668 u69 69),Z4063,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1481 85),(R u101 Z2307 101),Z3263⟩,⟨(R u85 (R u65 Z875 65) 85),Z1582,Z2464,Z3602⟩,⟨Z1038,Z1765,(R u37 (R u21 Z2719 21) 37),Z3860⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3999,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2046,(R u121 Z3039 121)⟩,⟨⟨(R Z720 u74 74),Z4087,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1515,(R u106 Z2361 106),Z3323⟩,⟨Z927,Z1601,Z2548,Z3649⟩,⟨(R u85 Z1073 85),(R u100 Z1845 100),(R u120 Z2795 120),Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
