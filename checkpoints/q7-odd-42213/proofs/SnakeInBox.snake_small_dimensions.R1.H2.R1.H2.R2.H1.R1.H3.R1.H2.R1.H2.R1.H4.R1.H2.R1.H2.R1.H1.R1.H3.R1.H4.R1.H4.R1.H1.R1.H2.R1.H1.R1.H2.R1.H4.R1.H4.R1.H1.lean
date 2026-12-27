import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2506578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548899) (lf 57349) (lf 57349)) (lf 12685025453) (lf 15101206673) (lf 16040927441)) (node (node (lf 110510650499205) (lf 876611) (lf 110510650499205) (lf 110510650499205)) (lf 8254873627) (lf 4501428942933745877018) (lf 2089207)) (node (lf 5838659603) (lf 47834058006599) (lf 8523604055) (lf 3260675)) (node (lf 10625756967207516209168) (lf 1679437) (lf 131407277777095) (lf 3293521))) (node (node (node (lf 1409359877) (lf 1597480) (lf 1409359877) (lf 1409359877)) (lf 3154436111) (lf 51132995510293) (lf 974899)) (node (node (lf 3154255887) (lf 117661971955796) (lf 3154255887) (lf 3154255887)) (lf 8523358271) (lf 53332555767837) (lf 17114816699)) (node (lf 3959660571) (lf 118210990497927) (lf 53332622934048) (lf 3293461)) (node (lf 29139809902597) (lf 15906611405) (lf 7047258185) (lf 3342701))) (node (node (node (lf 1105927) (lf 14362001460) (lf 1105927) (lf 1105927)) (lf 35737416605737) (lf 423386199232135190) (lf 2023603)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 581699) (lf 139103053766813) (lf 139104127525053)) (node (lf 88521223348365) (lf 468414498119122952) (lf 106993846205060452603936802) (lf 3326247)) (node (lf 15503581351) (lf 14966989007) (lf 1925347) (lf 9664200720))) (node (node (node (lf 13355901063) (lf 876608) (lf 13355901063) (lf 13355901063)) (lf 12550824083) (lf 14564384981) (lf 7852564565)) (node (node (lf 29139004465157) (lf 17046683755) (lf 29139004465157) (lf 29139004465157)) (lf 97926090784102505085681668) (lf 9298167940976408625308) (lf 140203773386943)) (node (lf 4228046863) (lf 630851) (lf 9003074085041039229124) (lf 3227973)) (node (lf 1433773) (lf 12396576851988690042896) (lf 9298226494919463764140) (lf 10469531676)))) (node (node (node (node (lf 548871) (lf 14228414548) (lf 548871) (lf 548871)) (lf 11611185293) (lf 5704933395) (lf 1153052362330144976)) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 12685107355) (lf 14967070931) (lf 2056315)) (node (lf 1237127) (lf 47833655336967) (lf 123710025162959) (lf 3178761)) (node (lf 15100813457) (lf 6241755205) (lf 9076870068535266394278) (lf 3244381))) (node (node (node (lf 4630683653) (lf 15033172008) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 522468140014665748) (lf 811091)) (node (node (lf 113261375774854) (lf 14227955796) (lf 113261375774854) (lf 113261375774854)) (lf 17114325179) (lf 68725718556749) (lf 68727732019293)) (node (lf 102814874558611) (lf 127007486173319) (lf 141302345490593) (lf 3326235)) (node (lf 55528894275589) (lf 1695823) (lf 15638257893) (lf 3309935))) (node (node (node (lf 4764852231) (lf 876596) (lf 4764852231) (lf 4764852231)) (lf 11215841098488869093392) (lf 122610110882003) (lf 1859795)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (lf 1630403) (lf 139103322218701) (lf 9445872513899808129212)) (node (lf 8117414157133615890572) (lf 128106595147973) (lf 59930162520133) (lf 3309867)) (node (lf 22542605918217) (lf 13893165199) (lf 68726792429613) (lf 116557896908816))) (node (node (node (lf 40133315338247) (lf 13422362691) (lf 40133315338247) (lf 40133315338247)) (lf 63775231590420) (lf 123709622493385) (lf 16980549845)) (node (lf 10182836931262867980292) (lf 125907840344261) (lf 6510338139) (lf 9445881521099197104318)) (node (lf 423372451980984334) (lf 876635) (lf 9003074083391570215076) (lf 3211591)) (node (lf 1433763) (lf 114912858284177) (lf 13503516619794991923246) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 14430150867) (lf 1153052362061512880)) (node (node (lf 86321394720901) (lf 117661166649416) (lf 86321394720901) (lf 86321394720901)) (lf 139100905906333) (lf 53332555817045) (lf 8523833435)) (node (lf 14429642887) (lf 56630687883271) (lf 140202699579599) (lf 3326217)) (node (lf 811043) (lf 6241755149) (lf 9076870067985174806694) (lf 3162467))) (node (node (node (lf 11074084997) (lf 1925160) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 9003002018649834406036) (lf 2023669)) (node (node (lf 44533509398541) (lf 123159664394326) (lf 44533509398541) (lf 44533509398541)) (lf 35738289045536) (lf 105180088500219139439820828) (lf 68727664967772)) (node (lf 119859250954395) (lf 8486466157489704943750) (lf 9445746397716005191888) (lf 3227941)) (node (lf 1026915284114751620) (lf 5436465167) (lf 128108541542600) (lf 3219847))) (node (node (node (lf 2582715319200744800263) (lf 548928) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 97318457409680) (lf 9076798002144061571270) (lf 2007157)) (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 46734412161093) (lf 121510330736797) (lf 69827243663423)) (node (lf 2214780943) (lf 128106595147913) (lf 57731139018789) (lf 3309873)) (node (lf 468396903785332744) (lf 1712209) (lf 16980484325) (lf 126453501706256))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 1466535) (lf 1794139) (lf 1040503)) (node (lf 14295408787) (lf 125907571875973) (lf 69825498701903) (lf 141304359002337)) (node (lf 6509830173) (lf 1794253) (lf 61029808365639) (lf 3162443)) (node (lf 1925307) (lf 123709085556937) (lf 16040911023) (lf 10469859356)))) (node (node (node (node (lf 1597575) (lf 17046986878) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 14430134419) (lf 958547)) (node (node (lf 112710479093893) (lf 13422649416) (lf 112710479093893) (lf 112710479093893)) (lf 4362592315) (lf 51133398294557) (lf 17114833147)) (node (lf 1220745) (lf 118211393167559) (lf 53332690051153) (lf 3244303)) (node (lf 1859747) (lf 15906513101) (lf 57731273498665) (lf 3178861))) (node (node (node (lf 13221601413) (lf 548916) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 1761367) (lf 2007219)) (node (node (lf 2951695242168969052172) (lf 15772336214) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35738289045536) (lf 139103322218715) (lf 141304224768189)) (node (lf 144131132739452940) (lf 40136939708425) (lf 9445746397715736690848) (lf 3162407)) (node (lf 56628003282983) (lf 7449862223) (lf 876643) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 14362001472) (lf 13355786375) (lf 13355786375)) (lf 3959840787) (lf 9076798002144061472918) (lf 958517)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 46734143692805) (lf 8265136760400524181660) (lf 572024230804963390)) (node (lf 6375858209) (lf 8560262138234951729288) (lf 4280113054993776934948) (lf 3309875)) (node (lf 483373) (lf 53331750395977) (lf 16980484269) (lf 10940022812))) (node (node (node (lf 9731907719) (lf 15301640259) (lf 9731907719) (lf 9731907719)) (lf 12819161239) (lf 6241869851) (lf 8523800663)) (node (lf 14295408773) (lf 7822338331541218279556) (lf 6376087639) (lf 3187075)) (node (lf 35736342732817) (lf 1925327) (lf 4353927054535982596134) (lf 3293515)) (node (lf 7315267629) (lf 14027432081) (lf 140203773452463) (lf 1335336))))) (node (node (node (node (node (lf 155653) (lf 1335363) (lf 155653) (lf 155653)) (lf 11879686285) (lf 1728595) (lf 17248936145)) (node (node (lf 13490004101) (lf 1925187) (lf 13490004101) (lf 13490004101)) (lf 549473243359494170) (lf 14967087323) (lf 16577781975)) (node (lf 5838659591) (lf 56630151028807) (lf 8523604047) (lf 3293443)) (node (lf 10805813393) (lf 5436448837) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 4630585349) (lf 13422362664) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 522468140014780484) (lf 1007715)) (node (node (lf 5301739535) (lf 123159530176596) (lf 5301739535) (lf 5301739535)) (lf 8523341883) (lf 68725987057741) (lf 16846119099)) (node (lf 6107144219) (lf 127007083520135) (lf 436900847076114464) (lf 3244315)) (node (lf 55528894308389) (lf 14832738445) (lf 7047258153) (lf 3211631))) (node (node (node (lf 1543577607) (lf 15033172020) (lf 1543577607) (lf 1543577607)) (lf 26941055115281) (lf 531476438915366934) (lf 2056419)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 680003) (lf 123709890928845) (lf 9445872513900345131228)) (node (lf 121506572181645) (lf 468418346611163144) (lf 15504023779) (lf 3162411)) (node (lf 15503515783) (lf 16040730831) (lf 2056427) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 1925184) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 123709622509769) (lf 7852564533)) (node (node (lf 46731190509573) (lf 17047576702) (lf 46731190509573) (lf 46731190509573)) (lf 97926681079912863791333380) (lf 1826911) (lf 9445881521099734106334)) (node (lf 6375858199) (lf 745549) (lf 9003074085041039229092) (lf 3293509)) (node (lf 1417379) (lf 12396644407632502292496) (lf 1957999) (lf 13087506460)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362632278) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 6107619411) (lf 1153052362330144944)) (node (node (lf 15944059559941) (lf 17046683715) (lf 15944059559941) (lf 15944059559941)) (lf 12819325083) (lf 14967070875) (lf 8523849851)) (node (lf 14429642887) (lf 56629748359175) (lf 140202833862871) (lf 3211529)) (node (lf 303139) (lf 7315497029) (lf 8781695141208057757862) (lf 3277149))) (node (node (node (lf 4630814725) (lf 15301640232) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 121510330785989) (lf 811059)) (node (node (lf 1187857) (lf 15772319828) (lf 1187857) (lf 1187857)) (lf 17114325167) (lf 51132995575837) (lf 68727329366109)) (node (lf 120407060603027) (lf 127008023044231) (lf 123709890961617) (lf 3244321)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 128108608659657) (lf 3342703))) (node (node (node (lf 2617434119) (lf 1925172) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 122610110881991) (lf 1859763)) (node (node (lf 1812111379) (lf 126459138850916) (lf 1812111379) (lf 1812111379)) (lf 1728707) (lf 123709890863261) (lf 9335178535360133824700)) (node (lf 2214813719) (lf 110514274869385) (lf 59930162520101) (lf 3326251)) (node (lf 26940786663433) (lf 16040845519) (lf 13429788191944845590604) (lf 117657408552976))) (node (node (node (lf 40134925950983) (lf 13423370312) (lf 40134925950983) (lf 40134925950983)) (lf 522446697188851732) (lf 15101272277) (lf 16443547861)) (node (lf 10182981046450943836164) (lf 112713432342661) (lf 53332690001999) (lf 9445881518900173848766)) (node (lf 423372451980951566) (lf 12175328519692063703106) (lf 9003074085041038983332) (lf 3227975)) (node (lf 1532079) (lf 15101206735) (lf 13503584176538449985582) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 14698586323) (lf 1153051262549885104)) (node (node (lf 112709673787525) (lf 123158724870216) (lf 112709673787525) (lf 112709673787525)) (lf 103916332482716) (lf 68725987057755) (lf 8523833403)) (node (lf 10134659209) (lf 98530627489893313900199942) (lf 1008928926708973774) (lf 3178765)) (node (lf 1351843) (lf 7315496973) (lf 1908841) (lf 3228003))) (node (node (node (lf 13221568645) (lf 16912449576) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 9002984002601856041108) (lf 2056437)) (node (node (lf 44533509398537) (lf 125358687682646) (lf 44533509398537) (lf 44533509398537)) (lf 4362584112) (lf 105181121531399715726917660) (lf 68727664902236)) (node (lf 119859250946194) (lf 1646665) (lf 8302034753247350751392) (lf 3260709)) (node (lf 125355399856260) (lf 6375989319) (lf 1925227) (lf 3277179))) (node (node (node (lf 9597689991) (lf 1597504) (lf 9597689991) (lf 9597689991)) (lf 1466419) (lf 8191327264458147414166) (lf 1024117)) (node (node (lf 3025491222364862709779) (lf 139653278580836) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 55530505183301) (lf 139103053717661) (lf 69826438225983)) (node (lf 4228128791) (lf 8560262142083443769540) (lf 59930162274341) (lf 3326257)) (node (lf 468400752277372936) (lf 53331750412361) (lf 15906676941) (lf 15771762704))) (node (node (node (lf 9740061023700435124228) (lf 14362894422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1564839) (lf 6376104027) (lf 974951)) (node (lf 117108525670547) (lf 125908377247941) (lf 6510338127) (lf 17249067233)) (node (lf 4362346513) (lf 1925325) (lf 56631493189671) (lf 3195211)) (node (lf 1053944579064430754) (lf 14027432137) (lf 17114718415) (lf 15771861020)))) (node (node (node (node (lf 1335443) (lf 426024) (lf 1335443) (lf 1335443)) (lf 3288719375) (lf 14698569875) (lf 958515)) (node (node (lf 918828891648401540) (lf 15772221512) (lf 918828891648401540) (lf 918828891648401540)) (lf 69823350956091) (lf 68725718605853) (lf 16980599003)) (node (lf 1319049) (lf 127007486189767) (lf 53332555735073) (lf 3178773)) (node (lf 1351717) (lf 14832738501) (lf 7047274569) (lf 3195245))) (node (node (node (lf 11074183301) (lf 1597492) (lf 11074183301) (lf 11074183301)) (lf 35737416622121) (lf 47834326425623) (lf 2056439)) (node (node (lf 2951695242168969052168) (lf 138552827412566) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4362469408) (lf 123709890977949) (lf 139105067180221)) (node (lf 414348759850500108) (lf 44535120453641) (lf 9445746396616225063072) (lf 3211559)) (node (lf 56627600613383) (lf 7449731087) (lf 1007723) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 15033172032) (lf 11208351879) (lf 11208351879)) (lf 11289668610479358230546) (lf 9076798001593970114710) (lf 8389566565)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 55530236715013) (lf 9298167940976811344028) (lf 572024230268092478)) (node (lf 1812127759) (lf 8560262142083443769480) (lf 4280131071041755185188) (lf 3244351)) (node (lf 483375) (lf 44535388905489) (lf 15906480301) (lf 10469310492))) (node (node (node (lf 110510650499207) (lf 15302418532) (lf 110510650499207) (lf 110510650499207)) (lf 1107989973884518550) (lf 6376087635) (lf 7986798679)) (node (lf 117108525670533) (lf 8412634141899923931268) (lf 8523604059) (lf 3195139)) (node (lf 53328528777233) (lf 1794243) (lf 4353900032388126785574) (lf 3342667)) (node (lf 7315234853) (lf 15101206729) (lf 9372022478413690945710) (lf 426019))))) (node (node (node (node (node (lf 548869) (lf 1597603) (lf 548869) (lf 548869)) (lf 15906250925) (lf 5839167571) (lf 17248919785)) (node (node (lf 13490069641) (lf 1925315) (lf 13490069641) (lf 13490069641)) (lf 12819341499) (lf 14832853203) (lf 2023655)) (node (lf 1237139) (lf 43435608825863) (lf 123710025195735) (lf 3326211)) (node (lf 15100813469) (lf 6241787981) (lf 127008828350631) (lf 3162451))) (node (node (node (lf 2483134469) (lf 14227767336) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 522468140014780436) (lf 1007699)) (node (node (lf 9961593105863934074886) (lf 125358553464916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8523341871) (lf 53332555702301) (lf 9372081034554964132026)) (node (lf 6107389979) (lf 127008023109831) (lf 53332622835744) (lf 3277083)) (node (lf 55528088969221) (lf 15906480269) (lf 57731139051561) (lf 3244399))) (node (node (node (lf 2617319431) (lf 15301640244) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 531472590289027094) (lf 2056403)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 811075) (lf 139103322218709) (lf 9445872513900345131196)) (node (lf 8117288054694580748428) (lf 468418346611146760) (lf 8634112179769926238370) (lf 3195179)) (node (lf 1035923583015338118) (lf 14966972615) (lf 1941613) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 16912449600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 29140413874196) (lf 15101272279) (lf 7852433461)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 97926681115943859833552900) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 279240770828025870) (lf 876621) (lf 8707908163813707907236) (lf 3342661)) (node (lf 1532077) (lf 123709085573321) (lf 69826438291535) (lf 109961632350236)))) (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 5839151123) (lf 1071986469257216176)) (node (node (lf 9887797121270329483268) (lf 17047249022) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16845856923) (lf 9224371956933029675162) (lf 8389615707)) (node (lf 1761431) (lf 56630687948871) (lf 140202833862863) (lf 3227913)) (node (lf 319523) (lf 5167947789) (lf 9076843046387410583718) (lf 3342685))) (node (node (node (lf 2508919334607006007301) (lf 15435874344) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12819243183) (lf 9003002018649834406084) (lf 679987)) (node (node (lf 9346855575561) (lf 138552693194836) (lf 9346855575561) (lf 9346855575561)) (lf 139650796044462) (lf 68725718556701) (lf 563017031416119388)) (node (lf 120409073885339) (lf 7896134315035445444742) (lf 141302345474257) (lf 3326241)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 15638257865) (lf 3252619))) (node (node (node (lf 4764917767) (lf 16912449588) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 122609976631495) (lf 1728691)) (node (node (lf 3422724115) (lf 15301697636) (lf 3422724115) (lf 3422724115)) (lf 1859779) (lf 139103322218653) (lf 9445872510601273245884)) (node (lf 4228128795) (lf 114912455614601) (lf 55531981545509) (lf 3178801)) (node (lf 26940786647049) (lf 14966972559) (lf 13429720636300764741676) (lf 123154966773776))) (node (node (node (lf 40133315338245) (lf 14227767363) (lf 40133315338245) (lf 40133315338245)) (lf 63775231475732) (lf 14564368585) (lf 138554908639444)) (node (lf 10182981059645553156114) (lf 125908377215173) (lf 69825498701911) (lf 9408965512754617893054)) (node (lf 1318945) (lf 1695949) (lf 1892455) (lf 3293511)) (node (lf 1925295) (lf 123709085573265) (lf 17114718439) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 14295916691) (lf 1007733)) (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 138551150198956) (lf 53332555816989) (lf 8255135803)) (node (lf 1319063) (lf 98531217785703672605851654) (lf 1144037465621479630) (lf 3244301)) (node (lf 1368227) (lf 14027432133) (lf 7047274597) (lf 3309923))) (node (node (node (lf 10000375941) (lf 17046683688) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 9003002017000365523092) (lf 2007267)) (node (node (lf 2951623176328392572936) (lf 126458199326806) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4362584096) (lf 105181121517887267174711324) (lf 563017031416119388)) (node (lf 1286173) (lf 44535120453701) (lf 9445746397716005191840) (lf 3309861)) (node (lf 1368103) (lf 7449731143) (lf 893035) (lf 3309947))) (node (node (node (lf 10134560903) (lf 13422362688) (lf 10134560903) (lf 10134560903)) (lf 3959857203) (lf 9076798002144061571222) (lf 958565)) (node (node (lf 10403111059) (lf 15435915366) (lf 10403111059) (lf 10403111059)) (lf 42336097181701) (lf 139103053652125) (lf 572024230805094494)) (node (lf 6375612439) (lf 7969930299079227113608) (lf 4280131071041755430980) (lf 3227955)) (node (lf 468400752277356552) (lf 44535523123217) (lf 15906676909) (lf 138548129792016))) (node (node (node (lf 9740205138888510980100) (lf 15033172035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1564823) (lf 6241869907) (lf 974935)) (node (lf 10537312389) (lf 125907840311429) (lf 8523620447) (lf 17249050849)) (node (lf 6509830161) (lf 1695939) (lf 61029808136231) (lf 3244363)) (node (lf 1417261) (lf 15101206733) (lf 17114718383) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 524328) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1744981) (lf 1007735)) (node (node (lf 918828892453707908) (lf 138551887888456) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362592303) (lf 53332555767885) (lf 16980598971)) (node (lf 1777801) (lf 113812943986823) (lf 53332622934096) (lf 3227925)) (node (lf 29140078370853) (lf 15906480325) (lf 7047274537) (lf 3244397))) (node (node (node (lf 13221666949) (lf 13422362676) (lf 13221666949) (lf 13221666949)) (lf 26941189333009) (lf 52232641372183) (lf 2023651)) (node (node (lf 2951695242168969035784) (lf 139652339056726) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1597507) (lf 139103053766869) (lf 141304224719037)) (node (lf 103914654638235) (lf 44535120437257) (lf 1859683) (lf 3227943)) (node (lf 10846892702916925472774) (lf 4058707078566841466894) (lf 1941739) (lf 9664004112))) (node (node (node (lf 13355835527) (lf 15301640256) (lf 13355835527) (lf 13355835527)) (lf 1532083) (lf 123709622509781) (lf 8389566549)) (node (node (lf 46731190509587) (lf 16912449643) (lf 46731190509587) (lf 46731190509587)) (lf 55531042086981) (lf 9298167940976811278492) (lf 572022031244836926)) (node (lf 4228079639) (lf 8560262142083443753096) (lf 128108474179749) (lf 3350935)) (node (lf 876603) (lf 53331750363153) (lf 139104127590605) (lf 10469408796))) (node (node (node (lf 13490004103) (lf 15435874371) (lf 13490004103) (lf 13490004103)) (lf 4228341811) (lf 8255168603) (lf 17114783975)) (node (lf 954848892909928580) (lf 8412670172895966150788) (lf 69825364418639) (lf 3227907)) (node (lf 53330676293661) (lf 1925339) (lf 4353927054535982366758) (lf 3178833)) (node (lf 486415151055273996) (lf 123709085524113) (lf 17248936173) (lf 1335348))))) (node (node (node (node (node (lf 155655) (lf 13423108168) (lf 155655) (lf 155655)) (lf 12684992677) (lf 6107603027) (lf 17248886961)) (node (node (lf 900799099506311300) (lf 16912449603) (lf 900799099506311300) (lf 900799099506311300)) (lf 12685107379) (lf 16846135515) (lf 2023639)) (node (lf 14429642899) (lf 56630687899719) (lf 140202833862875) (lf 3350935)) (node (lf 123705863938193) (lf 7315529805) (lf 9076870068535266394310) (lf 3178845))) (node (node (node (lf 2483200005) (lf 14362001448) (lf 2483200005) (lf 2483200005)) (lf 7449468943) (lf 522464291522641940) (lf 1007667)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 11732696719620923932718) (lf 68725987057693) (lf 2072701)) (node (lf 10404369013426366930962) (lf 118211393151111) (lf 53332488618016) (lf 3293467)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 7047028777) (lf 3285391))) (node (node (node (lf 4764803079) (lf 15435874356) (lf 4764803079) (lf 4764803079)) (lf 35737416572945) (lf 531476438915268630) (lf 2056371)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (lf 1614019) (lf 123709890928797) (lf 9445872513900345000124)) (node (lf 8117414157133615939732) (lf 119310502125765) (lf 1876069) (lf 3244331)) (node (lf 26940786663461) (lf 16040714439) (lf 68726792429645) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 17046683712) (lf 1122313) (lf 1122313)) (lf 63775231590436) (lf 14564384969) (lf 16980549861)) (node (lf 46732801122309) (lf 117111747322053) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 423355958903881742) (lf 745551) (lf 9003056068993060733092) (lf 3162439)) (node (lf 1925293) (lf 14027448521) (lf 69826438291503) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 102157552558725185994768402) (lf 1153052362329948336)) (node (node (lf 9887797121271134789636) (lf 116561655005256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 139100906021021) (lf 1810525) (lf 8389615675)) (node (lf 14429642899) (lf 56630151012359) (lf 140202699612375) (lf 3293449)) (node (lf 417827) (lf 7315628109) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 9463472261) (lf 876584) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 8117540287063797563540) (lf 4501537042519412064306)) (node (node (lf 18143082815497) (lf 139652204838996) (lf 18143082815497) (lf 18143082815497)) (lf 35738356162593) (lf 68725718491165) (lf 68727664967788)) (node (lf 102265051635858) (lf 8486430125394151096454) (lf 123709890896033) (lf 3178789)) (node (lf 94569074278532) (lf 7449747535) (lf 15638241481) (lf 3187075))) (node (node (node (lf 4765048839) (lf 17046683700) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 122609976533143) (lf 9224480056518695862450)) (node (node (lf 5570207763) (lf 15772450916) (lf 5570207763) (lf 5570207763)) (lf 1613893) (lf 139103053717709) (lf 2089087)) (node (lf 6375612443) (lf 128107668906183) (lf 59930430971941) (lf 3244337)) (node (lf 468400752277372964) (lf 16040714383) (lf 13429788191944845393964) (lf 125353990062096))) (node (node (node (lf 40134925950981) (lf 14228676692) (lf 40134925950981) (lf 40134925950981)) (lf 1564851) (lf 15101272265) (lf 2023543)) (node (lf 10537312403) (lf 117111478853765) (lf 6510338135) (lf 17249067261)) (node (lf 4362346525) (lf 1679555) (lf 61029942616135) (lf 3342663)) (node (lf 1532067) (lf 14027448465) (lf 16040911055) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 14698602707) (lf 958563)) (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 1564735) (lf 68725718605909) (lf 114248139091603012690067514)) (node (lf 1319061) (lf 98531217821735768159698950) (lf 1843297) (lf 3326221)) (node (lf 1466531) (lf 14832771277) (lf 57731273498697) (lf 3342691))) (node (node (node (lf 11074117765) (lf 524340) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 9003002018649834291348) (lf 2007251)) (node (node (lf 2951695233922430500872) (lf 14362173526) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35738289045536) (lf 123709890978005) (lf 68727262249052)) (node (lf 51129505521685) (lf 57729259987013) (lf 9445746397716005126304) (lf 3326245)) (node (lf 25841275035655) (lf 5302181903) (lf 909419) (lf 3342715))) (node (node (node (lf 11208302727) (lf 14227767360) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 9076770979996205891734) (lf 958549)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 55531042054213) (lf 9298167940976811344076) (lf 572024230805094462)) (node (lf 6375612431) (lf 8560226109437932765320) (lf 4280131071041755430948) (lf 3277107)) (node (lf 385069) (lf 53331750412305) (lf 16980484301) (lf 139647641436176))) (node (node (node (lf 9740205152082650513412) (lf 15033983072) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 2023575) (lf 8255152219) (lf 8523800679)) (node (lf 14295474325) (lf 125908377182341) (lf 69825364451415) (lf 3162371)) (node (lf 6510092321) (lf 1794255) (lf 4353927054535982596166) (lf 3260747)) (node (lf 3288703013) (lf 123709085556881) (lf 140203773452495) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 548904) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 51132995624981) (lf 974931)) (node (node (lf 1140973575) (lf 139651399532616) (lf 1140973575) (lf 1140973575)) (lf 69823350956079) (lf 68725987057749) (lf 17114816731)) (node (lf 972865490509791368) (lf 127008023060679) (lf 436900847076114464) (lf 3277077)) (node (lf 55528357437477) (lf 13758931085) (lf 57731273269289) (lf 3309933))) (node (node (node (lf 13221798021) (lf 14227767348) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 531476438915366982) (lf 2023635)) (node (node (lf 7674566190327676371080) (lf 125359358771296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 565315) (lf 121510733455517) (lf 141304224653501)) (node (lf 103914386186381) (lf 468418346611163204) (lf 6913040483) (lf 3309863)) (node (lf 10847144907794593103878) (lf 14027448519) (lf 1958123) (lf 9664102416))) (node (node (node (lf 11208417415) (lf 15435874368) (lf 11208417415) (lf 11208417415)) (lf 1466515) (lf 119311441764553) (lf 8389566517)) (node (node (lf 46732801122323) (lf 16913358972) (lf 46732801122323) (lf 46732801122323)) (lf 55531042021381) (lf 9298154428528259072156) (lf 141304358756543)) (node (lf 6375858203) (lf 647245) (lf 130307497435301) (lf 3178821)) (node (lf 10994736881380318609442) (lf 12396644407632502292552) (lf 139104127590573) (lf 10469507100))) (node (node (node (lf 9731907717) (lf 15436636262) (lf 9731907717) (lf 9731907717)) (lf 8254906427) (lf 8255135771) (lf 17114783959)) (node (lf 1237015) (lf 1630279) (lf 6376054863) (lf 3252619)) (node (lf 53330676293649) (lf 1053962173398220994) (lf 135805726957799) (lf 3211601)) (node (lf 11879686309) (lf 14027399313) (lf 16040960209) (lf 1335360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fa34bc5bb0d2d 0x13ac21f48e7860e 0x1a2c36c48e9861a 0x23b6202844291d7) (w 0x23be35686250845 0x23c630f86250db1 0x1106223861f0881 0x1b2204dc39f0135)) (q (w 0x1142223c6cd0c66 0x110230fc67f0a22 0x8d413d46c9860e 0xa440f982ab0dca) (w 0x15aa11ac447051e 0x16222b2c5650c6a 0x1b8a2b5c6410c96 0x191437146418d02))) (q (q (w 0xf417d46cd8c7e 0x1b0c21684310ba2 0x23ce20986690d36 0x5140a482890265) (w 0x10dc31b842e91eb 0x1b0c3228430885f 0x1a6436144378cd2 0x101421248f78cd2)) (q (w 0x23ee33f845491f3 0x116247ec68b0d61 0xc64229c4530c7e 0x174442244598a12) (w 0x174445248ff909a 0x18ec3614901915a 0x241629f85769207 0x241e41e846d107d)))) (q (q (q (w 0x2174484c5d111ed 0x242e42b886510ce 0x20d441989091055 0x1ec43b94909904a) (w 0x243e1fd8530921b 0x2446412846b1051 0x228a489c6990d8d 0x223a48ac89308da)) (q (w 0x245648a846f08d6 0x245e44984671161 0x245c232846f1121 0x24663148558922f) (w 0x215a48dc5d10ac1 0x115a48ec85508da 0x1a2c36a491f863e 0x248e31286d49243))) (q (q (w 0x195c2144925887e 0x10b2493c4a10853 0x11bc42d492985ce 0x11bc464492b90aa) (w 0x1a64362492d913e 0x24c61908452925f 0x1bc448949338a16 0x24de33886d6926b)) (q (w 0x14ea49cc2e7085d 0x11bc3f5493b87f6 0x186c132493d8fca 0x1744223426584da) (w 0x186e334883e84db 0x1de249fc6710db1 0x77c1b587490f1e 0x250e2fa81f29283))))) (q (q (q (q (w 0xeee1db83bb1249 0x1d2a492c321003d 0x115a3a5c1df0e0e 0x101421349458c6e) (w 0x25263158558928f 0x252e3ee80f7107d 0x25361ac839506b5 0x111a4a7c4e30a49)) (q (w 0x7ca4a8c4d50bae 0x253c22a49538552 0x24961648924929f 0x251a4aac18510b5) (w 0x141449849478cae 0x255e0c2811e9263 0x12324acc6910db1 0x18b4213495b8d36))) (q (q (w 0x1d263a481de92bb 0x8d44afc6390d85 0x106c095848c846b 0x424082801e92c3) (w 0x129c3584963911a 0x9924b3c65f12cb 0x121c32749698346 0x25ae2688938890f)) (q (w 0x1d0a4b6c085023d 0xbb42b3496f8f5e 0x77c4b7871292e3 0x18b4134408d811a) (w 0xdac48687a28e27 0xae24b7c5e9121b 0x25d60bb89738542 0x1bf24bbc6990dc5)))) (q (q (q (w 0x2c3a389798f5a 0x25f6247843492f7 0xdac00589790ee9 0x25fe3d6877492f3) (w 0x10fa4c0c6230aad 0x15824c1c67909da 0x17742b149858bba 0xa3c14881f2930f)) (q (w 0x262627a8524851f 0x1552382c7070e09 0x193a383c4230c52 0x105c351898b84ba) (w 0x2636040835c8d47 0x10fa4c7c1a3039d 0x1ab24c8c4050cf2 0x1a6c32749938d16))) (q (q (w 0x265e0728424932b 0x15624ccc6650942 0x21524cdc1a30b4a 0x18224cec85d05ae) (w 0x1784102c611040a 0x1a840f9499f8c12 0x268616b84228d43 0x2a4d1c3d10a4d)) (q (w 0x1ac237ec6ff0dfa 0x18b421246ff8cba 0xb5c42249a584d6 0x1d2c3d549a7907a) (w 0x26ae1c586ac9353 0x9a24bdc97b03bd 0x197437f89ad8c4e 0x1d1e3a381de8dff)))))) (q (q (q (q (q (w 0xdaa4d7c6230aa9 0x189435847758eea 0x9aa4d9c4231363 0x158a4dac66512ba) (w 0xb3c21349b78bbe 0x26ee31386d89373 0x2a4dec49d0845 0x148237bc6f90dee)) (q (w 0x13b44c846f98942 0x26fe07f84409323 0x1482350c5c30d41 0x1a6437249c189c6) (w 0x17a414d89a89387 0x26a636a86d9044a 0x1ac24e2c0950181 0x272613489c78c4e))) (q (q (w 0x20d24e5c24f0181 0x2fa4e6c82709da 0x134c21849cf80fe 0x274e0b8852093a3) (w 0x273a4eac41108a9 0xa2414a40918122 0x275e12382ba939f 0x10ba4ecc625087d)) (q (w 0xefc29949db859e 0x277e15086d893bb 0x18ac2ab49e18a02 0x182a4f2c26b13c7) (w 0x2a24f3c6110732 0x12b421242338466 0x484091894093d3 0x7840f282ac8243)))) (q (q (q (w 0x105c28284508247 0x43c20c845693d7 0xbcc21649ed8d0e 0x27c6167856893df) (w 0x26744f9c661084d 0x14fc2bc499d90ba 0x1a2c25686b093eb 0x25024fcc65d13ef)) (q (w 0x15ea4fdc5e50bce 0x150c2c449fd8c52 0x13241f8853a93ff 0x10144d384269403) (w 0xfac29c4a038666 0xfac2848538940b 0x14fc183857a940f 0x282e2f185769413))) (q (q (w 0x1b52506c65311f9 0x123c5064a0f8bc6 0x284e16783a69423 0x156250ac67111d5) (w 0x178c2c34a17859e 0xc1c4fe843e9433 0x1014329842493fb 0x167444b4a1b895a)) (q (w 0x195c4564a1d8b4e 0x17443624a1f8ca6 0x288e18384449443 0x1642476c67511d9) (w 0x1c140054a258d06 0x289e33e85888e0b 0x1632514c50b08a5 0x28ae2a185a90d06))))) (q (q (q (q (w 0x2782516c0710689 0xaac4a94a2f8cf2 0x28c628588fa92a7 0x15ea519c4010189) (w 0x1a2c4f04a358a7e 0x19ec50449e18cf2 0xfec2d6835a9413 0x28e62628430946f)) (q (w 0x27a250cc2ff1431 0x161a4f4c66501ca 0xcc2194a3b8a86 0x28fe1918a36947b) (w 0x1bac37385f50d41 0x290e14b86e69483 0xb8c1b5897f0ec1 0x2916321856892ff))) (q (q (w 0x18ec3754a478d86 0x8240d846e98dd2 0xe404d41b1806e 0x8ce02d82328137) (w 0x1a920d8c1930361 0x16fc2fd46a58b86 0xcc616483308bf7 0x1512197c2c9065d)) (q (w 0xb241964545859a 0xbf616382fc865b 0xbea17cc2c705f1 0x118c22c42fb858e) (w 0x7160ca81c488b3 0x6ba2f0c5bd0bc1 0x64c0d941af8326 0x172e2da85ca8367)))) (q (q (q (w 0x17322e7c5b50b9d 0x6340de45cd8b6a 0x6360c681be837b 0x103a0dfc18f04b5) (w 0xafc172425b8586 0xb8e15f82e285cb 0xc5a189c2c10625 0xb0418a43178582)) (q (w 0x103e2db85ea862b 0x17a2170c2bf05c1 0x16e42a045e98b6e 0x6ae0c581aa8a83) (w 0x24ca0d6c18b0359 0x20644b145eb88c6 0x24ce33389868dd7 0x26da4b1c66b12e1))) (q (q (w 0x60c04849718cce 0x261e2cb8a088123 0x23a2473c67b11cd 0x198c4cd48e98cf6) (w 0x26de3338a469337 0xeea479c37b11e5 0x129c4e943bb89fa 0x27ee2db89fa9413)) (q (w 0x288a11ac6990469 0x1c0c0054a238cf6 0x1bee37d800a8e07 0x77a005c7010015) (w 0x1d140ef47018e86 0x1d0e3aa81be83bf 0x6fa3a2c757037d 0x1dc41b541bf8eb2))))))) (q (q (q (q (q (q (w 0x1d5e3b9836a8eab 0xdaa3acc77706d5 0x1dec1b547718ef2 0x96e3c2825a86d7) (w 0x15023b9c7930a81 0x1e542a047778f2e 0x15063c885408ef3 0x1a5a3bdc7b30d2d)) (q (w 0x1ed434b47858f6e 0x1ce63d787388d2f 0x1c023b3c7af0ecd 0x1ebc3aa47018f5e) (w 0x96e3d7825a8eab 0x1e6a2a0c7af0a81 0x1ec437d47918f62 0x77e3d881de8df7))) (q (q (w 0x1c323abc7b10ead 0x1eb438e470d8f5a 0x1cc63d687308e3b 0x1d8239ec7ad0e79) (w 0x1eb43b547618f5a 0x1d0e3d687428ed7 0x1cca3b9c7ad0ee5 0x1e9c00547338f4e)) (q (w 0x1d663d387588017 0x1c82387c78f0e1d 0x1e3c39347218f1e 0x1d8e3c787628e4f) (w 0x1e023b6c78f0ed9 0x1e3c38147818f1e 0x1dc63c787708e07 0x1ca239bc75d0e6d)))) (q (q (q (w 0x1d743a047298eba 0x1c463ae87108e83 0x1cb238bc75d0e2d 0x1d743a9472d8eba) (w 0x1d76442801e8ea7 0x7a1bac375003d 0xb1c00f42cb8596 0xaf615e801e858f)) (q (w 0x7a164c2c9003d 0xdbc00f42cd859a 0xdee1bd801e86df 0x7a3c7c821003d) (w 0x21ac00f479390f6 0x1e5e437801e8f2b 0x7a3cdc853003d 0x223400f47a79112))) (q (q (w 0x1ebe439801e8f5b 0x7a3d8c87f003d 0x20ec00f47b390ee 0x1ede3e2801e8f6b) (w 0xdfa00fc7e3003d 0x20141bf401d803a 0x4e009837e8f8b 0x1f1200cc01906fd)) (q (w 0x20543ae437f902a 0x15160cc85448ebb 0xb3215ec8030579 0x6443bb42cd8332) (w 0x1de60c887788eef 0x1dca2a0c1910a81 0x1fe43c741918322 0x1e3e40787928ee7))))) (q (q (q (q (w 0x1e5a3c9c8070f29 0x1ffc3cd47959012 0x1e6e40b87a68f2f 0x1eba3d3c8190f59) (w 0x20443d847ad9016 0x1ec640687b28f5f 0x1eda3d9c7fd0f69 0x1f6400f47b58f76)) (q (w 0x1ede1b888f2803f 0x8d21ddc6790775 0x18ac13542358d02 0x1f160d189e48f77) (w 0x1f8e08481050f2d 0x192435b85c50ad1 0x19ac2178433091e 0x20864a48266900b))) (q (q (w 0x1f451f483b8346 0x169c2d1889490a7 0x95c12a897a90d7 0x99413481a110df) (w 0x16bc176835c90e7 0x20ea43dc3fb10ef 0xbc41ae483b8cc6 0xb1a43fc5af07f6)) (q (w 0x1822442c109020a 0x62444c5d307ea 0x1b1a446c5070a1a 0xa8415a48f3841e) (w 0x279607284269293 0x16d40fc838b1281 0x211a51fc5570ab2 0x1bf2523c83d060e)))) (q (q (q (w 0x110c220840d0612 0x13fc27c87709493 0x14341f585309497 0x195432c8844949b) (w 0x4240828772949f 0x42408287b294a3 0x68c331826694a7 0x295e167843494ab)) (q (w 0x25e6204840712f1 0x25ea52cc95d04d1 0x1b9a4bdc1b90376 0x6d40e74a5b8d32) (w 0x13d42904a5d8336 0x2566273895894bf 0x1482530c64508ad 0x3642134a6389d2))) (q (q (w 0x299e2488a6294cb 0x1482534c4910845 0x29ae24884e789ce 0x296a536c18d039d) (w 0x19cc2bb4a6f8cfe 0x139e24a84e694e3 0xd52539c39f0139 0x133c494431d863a)) (q (w 0x6400e87969253 0x643d34a758026 0x1b6253bc8e30026 0x1a4c27a8a798546) (w 0x25f606c897c94f7 0x16d42dd86af11b9 0x29fe279852494fb 0x2a061cf803905f5)))))) (q (q (q (q (q (w 0xae2541c5bb0d59 0x1a3c3584a85853a 0x86410e86d6950f 0xb0c15f84229513) (w 0x86410e86dc9517 0x1d5a547c24b151b 0x2a461f0877f14ce 0x2a4e3aa87990b9d)) (q (w 0x2a562da81f9070e 0x7e4549c5b51525 0x2a66014855a952f 0xf8454dc7550ef9) (w 0x1a0c18f8450953b 0x2a860fc85ce953f 0xa417087050ec9 0x117c22a4aa3857e))) (q (q (w 0x1bbc4bb4aa58822 0x2aa62dc8556954f 0x2a0a555c6ef14dd 0x14fc3174a838b6a) (w 0x171c16e8706955b 0x2ac6026857a955f 0x2ace10e821713e9 0x195455ac53f0aad)) (q (w 0x2ae61dc8576956f 0x12c5584abb8766 0xb861c182e09563 0x155255ec5ed0c21) (w 0x49c0b44abf8a7e 0x2a660d28a989583 0x156a561c3d30ee9 0x96a562c389071e)))) (q (q (q (w 0x96e20f8475019e 0x16d4550874b0f41 0x16ec2db86d488eb 0xa6c349893e958f) (w 0x219437788669593 0x2b361c785549597 0x16b4567c31f0b0d 0x104421a4ad18bda)) (q (w 0x28d63398a3495a7 0x13c429283af0da9 0x2aa62da8aa895ab 0xad256bc5c90d5d) (w 0x152c3174ad98536 0x26bc3574adb8d52 0x2b7601f82c6935f 0x2b0256fc2990569))) (q (q (w 0x86c0b24ac18436 0x260456b4ae18432 0x643c74ad78b92 0x1ada571c013003a) (w 0x17b43764ae583f2 0x104422f891e95cf 0x2bae33989f495d3 0xffc576c5ad06ad)) (q (w 0x9ec0da81d295df 0x19fc2f6858e95e3 0x2bd60e1827a95e7 0x2b7257bc2970db1) (w 0x218c53a4add8326 0xe0c1c3870694eb 0x2bee34486ec95f3 0x183a57ec7a50bd1))))) (q (q (q (q (w 0x1a4c36b4aff849e 0x2c0e29e85589603 0x24ba582c5f312ed 0x1bbc4894b078bb2) (w 0x2c260da827a9227 0x741644b0b81fe 0xe0c1c388ee961b 0x1dc43cf85cc961f)) (q (w 0x2c4e3d585e89623 0x84e04a85d90425 0x1ac258ac5c50c25 0x9043a44b178d1a) (w 0xa7c15c4b198476 0x17c40e085889637 0x4c00c87ac963b 0x17a258fc8b9003a))) (q (q (w 0x2c8636c86db0cee 0x17b422d86490b0d 0x1bb2591c5ad063e 0x161c13c8b258c86) (w 0x1a0c2f68af31646 0x44422b4279863e 0x2c82579c6870642 0x25043d1829b0d26)) (q (w 0x101c2114b218eae 0x1b7430e86da964f 0x1b7634e86ca8db7 0x279a13cc5ad04f1) (w 0x2a7a4f3c5ad0bda 0x2a254fc45f0822 0x6dc0e94b29802a 0x2cb600c8adc9657)))) (q (q (q (w 0xbea597c4a70a41 0x101c5344b318026 0x238c00e8a7694d3 0x2cce247852094ef) (w 0x238a59ac3c70dd9 0x2cde2df85c30dc6 0x2c3618c83211619 0xb240cb899506fd)) (q (w 0x2041ad4995859a 0xffc1ad408187fe 0x17042a24b3980f6 0xd6c01983528a8b) (w 0xc8408884529677 0x2cfe20c82ca967b 0x267a5a0c2fd06a9 0x25c0a44b438be6))) (q (q (w 0x175c26788f6968b 0xcfc1d98524968f 0x8fc5424b4987a6 0x2d2e55982b8950b) (w 0x155255cc3031571 0x2d3632d82d30b8e 0x29fa5a7ca8b10d9 0x2aec2924a7f87a6)) (q (w 0xc4e02783129577 0x173417187630f3d 0x171c16e88ee96a3 0xeac2bb48ef8cb6) (w 0x2aee55d8b53875e 0x2d2a5aac7a3081d 0xcfc4344b4b853a 0x11425abc2c1057e)))))))) (q (q (q (q (q (q (q (w 0x16b42c34b598a1e 0x19fc5684b5b8bda 0x1bb42f1857895a3 0x19cc35886890c46) (w 0x16041e3832e96bb 0x2d7e27785208b03 0x136e270837109b5 0x1c04270c7990b99)) (q (w 0x30c017809c96c3 0x5f437c4b638182 0x2d9e31288e696cb 0x2725b4c3e50a71) (w 0x80c01a83a30286 0x270a01ac0bf0186 0x138c49f41438d02 0x2db637a860896d7))) (q (q (w 0x10fa5b7c6f50d85 0x13142174b7189c6 0x2dd62e886c296e7 0xd024d7c65b135d) (w 0x1641974b7785ae 0x115422b850916f3 0x2df62e9861296f7 0x11525bfc6250885)) (q (w 0x3fc2214b81821a 0x2e1603e82ca9707 0x20b25c3c3c5065d 0x20d25c4c8230b36) (w 0x19d42214b8b941a 0x1bdc3af82e2971b 0x2e46277851c971f 0x1dca5c9c49f1419)))) (q (q (q (w 0x14925cac0ef01ea 0x26825cbc17709de 0x150c2b149a18cc2 0x2e6e33c88ea9733) (w 0x183a5cec41108ad 0x7ec5494b9f87a2 0xef25d1c5591743 0x104421643bb8776)) (q (w 0x2e9616b8558877b 0x2e725d3c3fb0c25 0x13942904ba98222 0x2b9415d4bab8926) (w 0x24de3458936975b 0x10925d7c3fb0a71 0x18ba23dc47308f6 0xf42184bb18d16))) (q (q (w 0x150c1974bb3885a 0x127c32e8a8a976b 0x2ee64c1888a976f 0x2eee1fd84630a61) (w 0x3ee07d82ef085d 0x2ef643c82ed10d1 0x2325dfc4010a6d 0x4ec5d682bb0162)) (q (w 0x2004253817d0a4e 0x2361b080051102 0x161a058c0850f85 0x19f42fb813b8636) (w 0x2f0e2d185589783 0x2f1633e85ed0dc5 0x2f1e16182c11305 0x138c28588eb1115))))) (q (q (q (q (w 0x277628489dc9793 0x14ca04cc09911e9 0x2b3a5e5c50907ca 0x5cc4b94bcd8d06) (w 0xb0c1608444979f 0x2f4e2d3881e97a3 0xafc16080670682 0x17cc28686e897ab)) (q (w 0x7400982bc97af 0x9a25edc3eb17b3 0x2f544344bdd81ca 0x169c1a04bdf8106) (w 0x115a5f0c2bf0582 0x68c5e14be38d06 0x2f0e32c82c5057e 0x20125f2c20b035d))) (q (q (w 0x15dc43e4be785da 0x247e341891e97d3 0x10ca5edc3f517b5 0x134c3654beb85da) (w 0x19a451c4bed8cd2 0x11541e2845697df 0x10c41cd843297e3 0x2fd60bb852097e7)) (q (w 0x2f6a5fbc2470571 0x130c2174bdb9106 0x1144030845497f3 0x2fee193845280c3) (w 0x158a5fec1770571 0xbb42b04bff8ba2 0x66c06c88049803 0x2faa402c26704d2)))) (q (q (q (w 0x19a44944beb8cd6 0x2742494c41108be 0x11844e8c66901ee 0x299408f4c038822) (w 0x299632b82bf0586 0x221a4a6c3211299 0x199c5ba4c05976e 0x18ec322806096eb)) (q (w 0x30265f0881e980f 0x302e1f882e906a9 0xfd41f5801917b5 0x1744361853b0d36) (w 0x625edc8830dea 0x14c2498c4591262 0x10542184c0d8a16 0x2f6600c8bd8981f))) (q (q (w 0x2f62608c1790575 0x8b43074bd99106 0x2fee0858bfa9827 0x20c43f4c158a12) (w 0xc84605893090ff 0x47a498c07d0216 0x10545f54c0b81b2 0x256e282895a982f)) (q (w 0xd0260cc50d17b1 0x288260dc2bf0582 0x14245ec4a218cce 0x1a7c2464c1d8a0a) (w 0xf0c3744c1f8a0e 0xb0c5d84c218782 0x20c1aa4bb1858a 0x309620b80609847)))))) (q (q (q (q (q (w 0x247a613c0f10579 0x3e46134c298832 0xfe404b80c4984f 0xbb42a185609857) (w 0x16bc1768352985b 0x1592617c31907ce 0x5f415d4c318336 0x30d60be82b49867)) (q (w 0x114c03e83c106a9 0x1f41ba4c378216 0x30ee03e811e9873 0x108a61ec32f08a1) (w 0x2edc43a4c3f893e 0x310e0bb82b49883 0xd621dec2ed0779 0x2c345ec89ed1872))) (q (q (w 0x21b261cc8831006 0x3bc07887e1124e 0x21d412f80d701b2 0x2bcc2458c1d057a) (w 0xafc61c841708aa 0x9ea493c10d0d0e 0xfcc1ae4c39852e 0x2bc2493c927188b)) (q (w 0x5fc15c8af1852e 0x2f3c4454c47848e 0x91c62388751462 0x247c43e859d10a2) (w 0x1f0c15e825f0832 0x19c042807d103e 0x249e343810d124e 0x3074623c41708a9)))) (q (q (q (w 0x312634383f117b2 0x25cc12383ff0f85 0x1154287888b02ee 0x2f62625c687082e) (w 0x214440f8c4b07e6 0xd641df8c4910ea 0x249c086808306ba 0x21440bb8524924f)) (q (w 0x11542718c1d10ea 0xf440868687082e 0xefc1e084529893 0x31260868c4917b2) (w 0x27943e180910fc1 0x207c41c8be100e2 0xf2443682bd0cae 0x114c2088419064e))) (q (q (w 0x43415f82c308aa 0xc9e49388690d0e 0x301643685d11809 0x18dc32484110ac2) (w 0x30741e2887508ae 0xc9e343810d064e 0xf743f081830f85 0xafc160833f0df2)) (q (w 0x10b2625ca6502da 0x21d4625886d0cd6 0x11542718c1d0906 0x31241938bd9082e) (w 0x434493886917a6 0x282444343278d0e 0x138c26184cf10ea 0x3dc22a842d0fc2))))) (q (q (q (q (w 0x1a1c208866b0866 0x19242b04c1d821a 0x11542e986371893 0x30744368c4b09c6) (w 0x1a1c0868bd3064e 0x206a626c92710d2 0x1f0c3f0807113ca 0x306c5328189030a)) (q (w 0xafc1618c4d10ea 0xc9c60e886d0cae 0x249c434810d17a6 0xc9e493886917aa) (w 0x249e2b38be50ac1 0x14ca5e9c6370c92 0x13bc43a8bd587f6 0x108c21f848f09c6))) (q (q (w 0x21b415f82c30582 0x20c03e82bd182e 0x46408d8be110d2 0x20e432c881f00ce) (w 0x2f9619388710cea 0x21d2626c3fb06b9 0x31460c28c4f89de 0x39407f811f0fc2)) (q (w 0x109c222843f01b2 0x196415f82c30582 0x30cc43a4c538cea 0x16742bd84c5038e) (w 0x150c35a887d110e 0x66c2b285670b8a 0xb0413482650c4e 0x123c3358659058a)))) (q (q (q (w 0x3dc21680d90fc2 0x21b433586750866 0x20e440f8be518a6 0x3156193887110a2) (w 0x196426286b7110d 0x10bc21f8c4f091e 0x2f4c2b080f90b8a 0x21b43358c550c92)) (q (w 0x20e433a8be518a6 0xc9c43882c30582 0x2f96277843e864f 0x19d4629c2c30582) (w 0x3c460b4c5590e2 0x120c1e28bd8982f 0x3074216845708aa 0x307608686870822))) (q (q (w 0x111262bc5af064d 0x3fc08688710cea 0x21d262cc2c30582 0x21f25e4cbb71792) (w 0x222a62dc6730b52 0x2f2443a8a310542 0x221c4368c5b176e 0x18dc333866b08aa)) (q (w 0x27b415e4bc98d0e 0x302443483511262 0x614532806717be 0xb0c44189e50fc2) (w 0x2f7e41c8659057e 0x2f8428c80671895 0x10745a7886916ae 0x2f7c43a85af1897))))))) (q (q (q (q (q (q (w 0x20e432c881f0b26 0x2f7c60e886c97bf 0x2f2642883271792 0xaca5efc189189d) (w 0x1a140e1827b052e 0x7240e6857b10fa 0xaf4134826504a6 0x47c06c80f101f2)) (q (w 0x1c43e1843f17be 0x315c4348be100ce 0x164c16282c30582 0x196440f8851064e) (w 0x2f2443886751072 0x30760bf82ba97bf 0x19c5f085af10d1 0x10fc06c8c51023e))) (q (q (w 0x21b44f287e1084e 0x2f24438867517be 0xc9c15f82c30582 0xc9e41c8659103e) (w 0xc9a5e4c67517a1 0x2aac443432798b2 0x161c5db82730896 0x222c33785ed0b12)) (q (w 0x19cc43e85430ce2 0x119443a846110da 0x16a4193867510e2 0x1582337c67310fa) (w 0x1ba431989530baa 0x200c37985ed0dc6 0x138c2a186851106 0x16a416182c1087e)))) (q (q (q (w 0x21d423288710cde 0x2f7e2778bd1864e 0x2edc44386671235 0x2f86193846110da) (w 0x2f844388bdf087d 0x16a42a182c30582 0x30125e8cbd10cde 0xc9c5e3887108c2)) (q (w 0x10fa5efcbd11116 0x30164388be18a02 0xb045ef887508ca 0x222c33783270586) (w 0x2f7e2a1856117a2 0x21b419384651881 0x2f7c33388870cd6 0x19bc16182c1180a))) (q (q (w 0x2f462d48bd11116 0x9ea5efc6f504d9 0x21c41298c418d0e 0x1b4c368843f0c5e) (w 0xb1416182c1052e 0x1cc387873e8da3 0x140e580b3037a 0xacc42840058012)) (q (w 0x6d411186d1000a 0x306c2bd857716ae 0x166c19982c50582 0x55415c40098cae) (w 0x21c4222843f02c6 0x1b4616182c108ca 0x1a642e886ef0d85 0x2edc443870f8cce))))) (q (q (q (q (w 0x21d43688850989f 0x123c1118005189e 0x2d3c2bd857716ae 0x195c004888b1836) (w 0xccc16282c1083a 0x314c43840058b36 0x11ac230800990ea 0x22002c00510da)) (q (w 0x14434846f08ce 0x21f43378c59064e 0x2f0c40f400997a2 0x2443c83279072) (w 0x1314334842c8013 0x131437888f68cdf 0x2d3e1b885148da3 0x21d24eac68713a9))) (q (q (w 0x2f46235846118aa 0x1a1c44589e110e1 0xa5c57a4c1b8d02 0x18842bd82b310fa) (w 0x9a40e481cd04a6 0xb0406c8c2704ca 0x302441c865f058a 0xbb4434881f0b4e)) (q (w 0x2144004832710f2 0x2cbc0af808c95eb 0x21d43f082190532 0x6240c182b50576) (w 0x47a046c65f02da 0x2340338c1b15ea 0x207c60480710f86 0xc9c43c82ed10d2)))) (q (q (q (w 0x2f4442888390012 0xe742838c18811b 0x1a6437888f70dce 0x5bc4a4415f898a) (w 0x1f846018c0495eb 0x19c416182c115ea 0x30260468887180b 0x83c4a9868102bd)) (q (w 0x222c378893511ee 0x220c40184c51812 0x23444386690012 0x302633a843e82bf) (w 0xe745ec850f10e2 0x1b9436184e30796 0x2416182c114b6 0x19a437786990d02))) (q (q (w 0x310a60cc08d110e 0x21d460c8c1b852e 0x19d45f44c1982be 0x1bb443885e30bee) (w 0xad4271829711f6 0x2f643f0817d0a42 0x133c25e842b09a6 0x1a0434c8c19091e)) (q (w 0x21d400482c50582 0x2344438bd102be 0x57c602888a82bf 0x236428808d110e) (w 0x207c2d185a71779 0x23662c8009011a 0x1b8a0afc3950c19 0x1434582442b8a16)))))) (q (q (q (q (q (w 0x222c33a8be0960b 0x2dbc232869910e2 0x123c16085d117b6 0x3943f081850846) (w 0xb0c33282bf084e 0x199c046886d1072 0xaca5dec32710f2 0x2ef44434bd184fe)) (q (w 0xe545ec4bbd90ea 0x28c44ee8533082e 0x242328a290a16 0x21c40a98bc897b7) (w 0x108c247888b17b6 0x109c07287e1030a 0x199462c82c3057e 0xacc15d808d10da))) (q (q (w 0x2f26428883910ea 0x2d825f0c2a110a1 0x2f84159823b0482 0x2ec434582550d5e) (w 0xd8444088010ce2 0x2344368665103e 0x214441c8bbd064e 0x1004271853686c3)) (q (w 0x21c43e18675087e 0x2f243798bdb048e 0x61462c83611116 0x108c072848f0fc2) (w 0xb0c1608875084e 0x199440f8851057e 0xd86046886d1072 0x313a400c1770575)))) (q (q (q (w 0xafc3328423091e 0x21b41b082c31072 0x22061938879011a 0x5b40bf80b1023d) (w 0xafc21380d910a2 0x20e4332881f1896 0x222c4c18871021a 0xd8416182c11102)) (q (w 0x21444b9808d10da 0x6ba058c8811116 0x146c15d4b618412 0x2144058846716ae) (w 0x20e415f86650846 0x260c438808d10da 0xb0c16088811116 0x6bc2b140b186c2))) (q (q (w 0x150c2d480950072 0x141e8887d018a 0x474233886916ae 0x43433886670012) (w 0x2204445898310e2 0x221c2e882390582 0x91c3e18183176e 0x1f8440f88510162)) (q (w 0xd8419388791332 0xb0c41c808d10da 0x144b68c4a800b 0x2c412387c30306) (w 0x222c4c18871021a 0x266406c87e11102 0xb0c1608361084e 0x199440f8851057e))))) (q (q (q (q (w 0x16046886d1072 0x28ac4f681c30579 0xbc42ce887d063e 0x168c43c85a710d2) (w 0x2c6004881f000a 0x4ae20d812b01ad 0xd2c2c385ef17b2 0x70c15e80ef023e)) (q (w 0x1a14174859304e2 0x22142ce887d0a86 0x21e42d3886905e2 0x200c40f80050b46) (w 0xd2c53242718012 0x164c046886d0b1a 0x167443e85430d0a 0x169c43482f1110a))) (q (q (w 0x207c00285a310f2 0x314413880091006 0x251c07287e1087e 0xb0405888710cea) (w 0x23443682bf0586 0x17b45dc408d9072 0xd1c43a88710b0e 0x150c046846f08ce)) (q (w 0x21a443c887d0d0a 0x164c2d385a30b3a 0xb04004881f000a 0x1e0439f40058586) (w 0xe7417e400987c6 0x2d0a046c3531676 0x2c6379836d07d6 0x64009801d0f29)))) (q (q (q (w 0xcac59f42719156 0xaf6341845308aa 0xcc2193c4050889 0xd4c1ae83c700b2) (w 0x146e33e858686c3 0x1f0e1c7847306d5 0x262a3f0c68315d1 0x19f42c748698d0a)) (q (w 0xfc0d7487d8bda 0x15ec11181bc9103 0xa3c36e48878aee 0x39c38246dd83e6) (w 0x127c4d9498b81be 0x12e420b895a94cb 0xf941f8801892b7 0x50e4a9814295d3))) (q (q (w 0x1b0c107828503e5 0x21bc1344b3f8d8e 0xef633583bc90df 0x2d0e33f841716b1) (w 0x14924b2c68b12c9 0x114a5abc3dd02ea 0x1ada5acc10d08ca 0xa525d8c26703f6)) (q (w 0xc525dcc1e103d6 0x63c1334bbd8756 0x43422b418b8316 0x2f260b782b4831f) (w 0x2d625ecc17d165d 0xfec3064bdb8a16 0x27fe0e089fe97c3 0x274a47cc65711f1))))))))) (q (q (q (q (q (q (q (q (w 0x13d44e94be98942 0x248e4918442980b 0x2faa60cc54315a1 0x270a613c41108be) (w 0x2b3a625c5ed0cfa 0xe2c19f4acf8a86 0x1a2c27686d4989f 0x314e2e686ae98a3)) (q (w 0x103a62ac3350a39 0xf1c1964c57921a 0x123c5af4c598b12 0x24ee237893a96bf) (w 0x62a4edc0d913b5 0x14ea0c5c7fb0cb2 0x1a4431747fb8782 0x31761c284b498b7))) (q (q (w 0x317e1fd84690a75 0x2b541d586251305 0x27fe34289fe95ab 0x30a251ac5951469) (w 0xfc17c4c29820e 0x17642f6814298c3 0x31962ec844698c7 0x14e248fc467123d)) (q (w 0x28e2633c1890802 0x28e6208866908ba 0x10bc540c66b1501 0x10c2634c4310292) (w 0x2fc2635c4c70cd6 0xb143bc4c6d821a 0x64616281908ef3 0x15023bbc2c50eed)))) (q (q (q (w 0x1bbc62542c5858a 0xef622f83bc8a83 0x30a260bc46d182d 0x11a443d4c2988ce) (w 0x214e237885290f7 0x2baa526c6f31499 0x118c5e54aeb8b2a 0x2ea63438ba89797)) (q (w 0x30ba43fc46f10fd 0x16d43e14c2f88be 0x1ede25e87b68f87 0x2ada591c67f1645) (w 0x12a44774ab78b2a 0x2a160b98a8491df 0x2c2498c4671261 0x197c4b240b186f2))) (q (q (w 0x242e565890a92cb 0x26ca52cc66514b1 0x198438349b38cba 0x2abe32e8aae8e0f) (w 0x26c257cc66115f1 0x19d419349b18c32 0x1f1633187c4864f 0x2b5a587c65d161d)) (q (w 0x1aac56d4ad783ee 0x248e33c89228d57 0x279256dc67d15cd 0x194c5ae49e58cae) (w 0x162c31e858e95cf 0x163e33c8c508b17 0x2be2557c4a9155d 0x12a45874af9870a))))) (q (q (q (q (w 0x2b5e32d8ad6961f 0x2d762ce85a31195 0x312e248849d06d5 0x14fc0d186630ab1) (w 0x2cb600e8b2c98a3 0x31425c4ca1d1711 0x168441d4c6f8b2a 0x31ce32c826898e3)) (q (w 0x103a63acab3039d 0x6a41354c778f4a 0x2e3e0c58b8e98f3 0x2efa63dc6f112ed) (w 0x93c3094bbf8de6 0x13343ef4c7d8bb2 0x32061ce844698ff 0x3182641c3d10685))) (q (q (w 0x262c6254c858736 0x62c33289a1084e 0xfc2ae82fa990f 0xc1c2bb455d97e6) (w 0x295a645c53f1913 0x323621f833f0806 0x193a571c8cf15c5 0x14c2647c6990d02)) (q (w 0x319a648c3fb08d2 0x1eea649c50b08ca 0x58414146178c2e 0x1e9a092c695024a) (w 0x20d23ddc10b020e 0x3407e4c958b46 0x105c22d40fd802a 0x125c2114c978cfe)))) (q (q (q (w 0x26ac2114c9986d6 0x1c6c07449ab8952 0x6b264dc18b0dee 0x5ec2934c9d83ee) (w 0x13d427788bc82f7 0x2302650c521193f 0x5d43dc4ca38a7e 0x1fec29a4ca582e2)) (q (w 0x19fc285845a8ff7 0xfd42658536994f 0x32ae22e866e9953 0x32b602a805908a5) (w 0x32be341831f13d5 0x2d06006807b1681 0x32c634884f70da9 0x2502659c76f0629))) (q (q (w 0x32d60c584f709fa 0x148265bc5a1067d 0x26a265cc525070a 0x62c09049a98316) (w 0x27ee0c589fa8243 0x25ea439c18b10e5 0x62c51f497b8316 0x1bde0c586f6947f)) (q (w 0x1bea005c18b0015 0x62c4bc46fb8316 0x1c160c5870492f3 0x1c0a37ec18b0df9) (w 0x62c3a447038316 0x1d2e0c5874a8e93 0x1c023a3c18b0e8d 0x62c0ef47018316)))))) (q (q (q (q (q (w 0x29260c58a4883bf 0x2502590c18b1641 0x62c58c49418316 0x2a8e0c58aa29633) (w 0x21ba23ac18b08e9 0x62c4c5486f8316 0x262e1e989408317 0x1e2a310c6211375)) (q (w 0x317662e89bb8eb2 0x145265dc2a11885 0x32fe1e28cbd8906 0x1d22567c5ab159d) (w 0xc2c2bd4cc18e06 0x2a7412289409987 0x331e0528168998b 0x332645981a3104d))) (q (q (w 0x31442ab838b0b9d 0x332e0d186630a7e 0x82e10581ff0c19 0x2b02384c6f70e11) (w 0x1c0c37e87490e46 0x333627e86da9583 0x18bc3bd84ed0db5 0x4c00c87b08ef7)) (q (w 0x1822667c8c5003a 0xdaa668c5d707e6 0x33561d58cd38e0a 0x335e1e98301067d) (w 0x1064343810f08a9 0x336e2e8861299b3 0x257a640c39b1901 0x83c0a4495f8c8e)))) (q (q (q (w 0x32b408f4cdd8422 0x4344ea4cdf8216 0x1d543c384b093ab 0x13f4180843e8963) (w 0x62c3bb4ce18ce2 0xa4a671c3070612 0x99a0f5c1e103d6 0x25b2672c659034e)) (q (w 0x32464d4ce788ce 0x13ac272877499d3 0x33b633c895899d7 0x2722677c21d0bd1) (w 0x1bb24e4c4ad01ca 0x19945ee4cf192a6 0x33ce1688cd297bb 0x10ba67ac49f17e9))) (q (q (w 0xbbc07c8cf788da 0x1584630856299f3 0x33ee2e085bd06e6 0x16f433585ab1801) (w 0x15944674c018b82 0x73c0cd81a319fb 0x16242c381b5068e 0xd1e2e085bd0b7e)) (q (w 0x75267fc5a90b11 0x18c2c34d018346 0x17042df8d038b12 0x1dd43b583149a0b) (w 0x34260ba85269a0f 0x1b5c47584fb13f5 0xd140cd89f09a17 0x27c62e085bd03aa))))) (q (q (q (q (w 0x1472686c8fd11c5 0x19fc2894d0f89ea 0x1b92688c6e50dd2 0x16fc2e18d138d02) (w 0x345e28986ec9a2b 0x32ca68cc67d0dc9 0xbfc4df4cb38e0a 0x1a142c889bf84f6)) (q (w 0x34760d1884a9a37 0x226c57180711a01 0xdcc2c985ad0b52 0x158268fc37d06f2) (w 0x79c690c5631102 0x1622691c5c10b7a 0x11b44554d258d0a 0x34a637688e29a4f))) (q (q (w 0xaca695c16f12e5 0x218c11c8d2d8542 0x18243798d2f91c6 0x79c12885bd0802) (w 0x161a698c5bf03da 0x34ce2df85c10d0a 0x33f269ac4651171 0x33f62de82cf05ae)) (q (w 0x1c1421380df1095 0x29a41e9836b12f2 0x195c67e833f07b2 0x1bc0cd84611156) (w 0x169c0e981cf00d6 0x220c2d9831f1136 0x26446934d3785fe 0xbfc1bc88b9065a)))) (q (q (q (w 0x20c411c88e31a6e 0x34140da8d31118a 0x26462df85c10b12 0x1bb4693c29717f9) (w 0x16fc2e1832d0896 0x34de431823906f2 0x233c2d183471095 0x10fc20288ab1802)) (q (w 0x17045e688b90cea 0x2f3445c84ef0b7e 0x16fc68289911a6e 0x231441882390b82) (w 0xd1e34282ff1a62 0x23144c8c23912e9 0x2f3647188631a62 0x168c69bcd1d039d))) (q (q (w 0x10144558c01119e 0x19d4277832d087e 0x341417f83790872 0x170433e8589036a) (w 0x3bc1644c018b7e 0x34e60c1811f01ea 0x43469c8c330fe5 0x226c2d381d300ce)) (q (w 0x6d460088b9063e 0x2f3433e85891a0a 0x34c44628d33068e 0x8e42e088150b7e) (w 0x79c128883110c6 0x8e415d434783da 0x218c5e6c16f10c6 0x19c680884a9803))))))) (q (q (q (q (q (q (w 0x43460087f31a72 0x9444188239102a 0x79c2d488cf0b26 0x3006195834703da) (w 0xf4c4bc8c871095 0xcfc035806f07b2 0x118445582d70682 0xbfc6008465118a)) (q (w 0x164c41888830b66 0x16a446785ad1136 0x8e469b4979868e 0x25e42c881b5119e) (w 0x16a434285c10b7e 0x25e641883470b26 0x10fc2718501166d 0x347442582670c5a))) (q (q (w 0x22e4467883105fe 0x16440da8d36966f 0x25e445c8675166e 0x8e42e085bf0d0a) (w 0x195430385931062 0xd1e1a385a9119e 0x32aa4bcc9751189 0x285c21a4b378822)) (q (w 0x30062478422942f 0x321e1b581010e09 0x23d2655c9e110c5 0x10aa682c039007a) (w 0x10ae2df85c30cfe 0x25ea698c08506b5 0x212a699c25504ae 0x66c06480d104d6)))) (q (q (q (w 0x1ac0378cfd0dfa 0x1dfc1f18343067e 0x26ac27b87750eae 0x10141938ce1087e) (w 0x16cc183846b1156 0x194c34588c51106 0xd1c46b86770b3a 0x30f269ac8c51a6a)) (q (w 0x34744674c3d80c2 0xd040cd82cf0aca 0x233a68ec5bd03aa 0x66c0e48565146a) (w 0x9944254d378b7a 0x34f633585629a77 0x28d401e88cf05f2 0x34ec0cd81c91a6e))) (q (q (w 0x3474033811f01b2 0x8e42e085bd06e6 0x226c1a388d70b3a 0x34761508a14807b) (w 0xbfc2298d3789c6 0x218c0868189007a 0x34ee51788b8807b 0x226c69a868b007a)) (q (w 0x100430486f511be 0x218c46285bf0b7a 0x7b40f382510156 0xa8449f4d359062) (w 0x1dba69fc9d509c6 0x2ce41634d418e0a 0x2061a9808113da 0x97c6a1c2ad04f5))))) (q (q (q (q (w 0x1a1c0f881ed021e 0x25cc0b680be9a8b 0x8e41bc81ed0152 0x10041a5803910c6) (w 0x1d740f681e704a2 0x35143ae898d0642 0x205423180810642 0x9442008d350d9e)) (q (w 0x34ec46281ed03ce 0x182437a88df0d16 0x16f42df88c50802 0x218c0f681e704a2) (w 0x2044c888628103 0x1d762338d308103 0x233a40ac2d718a1 0x6840ea498d8346))) (q (q (w 0x212c691898c98a3 0x2636418827b0c72 0x349e43182391a4d 0xdf41bc810d0a25) (w 0x94c133884a9a63 0x34c4329898d04f6 0x1bb437286ef11be 0x16fc2e185171a4e)) (q (w 0x263604088e30d02 0x1004698c6f30c11 0x231269ac5bd0b7e 0x2044718d35131a) (w 0x2060f681e704a2 0x3442384c70900e9 0xde42df85c31a4e 0x204303851706fa)))) (q (q (q (w 0x1a3424b86ac931b 0x34ee30380809a23 0x351643182390565 0x16fc2e182971a25) (w 0x19ac137864e9a27 0x10fc20184051156 0x1b8c27185c10b86 0x19ec2df85c30d02)) (q (w 0x10ac45c8d15060e 0x16bc44d834711ae 0x26344628d3b0102 0x109407f8c0a84df) (w 0x1fca605c40511da 0x302c45584c7179a 0x24ec633848f09c6 0x218c0c4846f010a))) (q (q (w 0x16c432a842b1172 0xd1c0f681e704a2 0x34ec040842b919e 0x206137898d118a) (w 0x9be22b8b79023d 0xaea040c0811a5d 0x15c0e2498d82e6 0x7140318ba896f3)) (q (w 0xd1c04081ed179b 0x13bc4fe4d2f88c2 0x166c3398081036a 0x190269dc34711ae) (w 0x18a421f84e30de6 0x6d42df85c30af6 0xc1c2cd86730102 0x34ec462834711ae)))))) (q (q (q (q (q (w 0x34be44d8d2f1172 0xc1c2bd8623145d 0x238c3398081036a 0x226c2cd88631a5e) (w 0x2f32697c34711ae 0x7b469788b908c2 0x212a5e6c081068e 0xb3c17688cf18de)) (q (w 0x9441ff8b7906aa 0x2f340e2806303ce 0x235c418808103da 0x11a44bc4d2f868e) (w 0x2f3443182391a5e 0x34d4379842a92f3 0xd1c0408b7910f6 0x7b40f38251179a))) (q (q (w 0x181c2368b388857 0x10ac4628d270dca 0x170c4bc88e30d02 0x18c0f382510b7e) (w 0xd1c0408bcd038a 0x2d040e2442b83da 0x151c51a82ff04a2 0x6d446b837303ce)) (q (w 0x10ac0f683470102 0x18c0e2497987f6 0x233c2d7835b1673 0x2045bc83fb12f2) (w 0x14ea4bcc34703da 0x47c01a85650c0e 0x73c200819b0312 0x16c17c883104a2)))) (q (q (q (w 0xdcc0f3800d00be 0x2de40da82390b7a 0x10ac0f683470102 0x2040f688cf038a) (w 0x237a01ac979068e 0x16c401e840116da 0x261c45c883104a2 0x25e444d80350a8e)) (q (w 0x16f40f685bf03ce 0x2040da834711ae 0xf62ce8830806b 0xd61a388d7006a) (w 0x235c2cd846f1135 0x226a02dc035068e 0x119423788b9060e 0x10fc3698d4480bf))) (q (q (w 0x17c45c857d080a 0x6d401a805b08ca 0xd1c46b86730102 0x351201ac42b1156) (w 0xd447186f31a26 0x127c6864035918a 0x199c14b88df1a2a 0x66c17c85691a8a)) (q (w 0x7140e78607001a 0x16f41b981ed1062 0x2040da82390b82 0x226c2cd80350cae) (w 0x10ac455834711ae 0x33f40cd826680b7 0x127c3588a650c4e 0x33ec333884b11be))))) (q (q (q (q (w 0x22ac32b889b00b6 0x25fa02dc0350856 0x1a345c7857b061e 0xa406f838b0c46) (w 0x1bfc53286b10d6e 0x2040da88830b66 0x195c1a388d70ce6 0x127c02d83330a8e)) (q (w 0xd601a842b1156 0xd446f86671a45 0xf402d85af1096 0x20c201ac34711ae) (w 0x2040da8239131e 0x235c01a88cf0b2a 0x1aba01ac84b068e 0x66c132403d8d16))) (q (q (w 0x17e0cd856880b7 0x1b52040c25504cd 0x2c9a0e2c4f10bca 0x1e620f6c2d7092e) (w 0x15d40e8430f8e02 0xdce3818b18868f 0x10ae0cf824103a9 0x15622d9ca9b07c5)) (q (w 0x28d22e0c1a505be 0x2c02303c1bb0622 0x53424048838536 0x233e1fe8532829b) (w 0x235e34684730d59 0x251a4bcc68f0d5d 0x9541414a9b859e 0x2c9e24e85269603)))) (q (q (q (w 0x1d225a0c2970569 0x26aa5b6c29f0536 0x27c25bcc653080a 0x347c03885b10cce) (w 0x1f4c44d8831048e 0x183c1e883fb0802 0x16f42df86f50c16 0x237c4258863006a)) (q (w 0xcc21749f1918a 0x32ae65589f0979b 0x20c467dc2470565 0x14cc20082a10fa6) (w 0x27243f981851a6e 0x22e42328d3f1156 0x23f4247868b1956 0x218c462884b0cb2))) (q (q (w 0x55415a484b93e2 0x183a655c16313e3 0x91c3e986f30802 0x33f601a85bd0b7e) (w 0x33f415986f31a25 0x238c46288631062 0x2f8444d484b9096 0xd42de85bf0b4e)) (q (w 0x20c44258593118a 0x8ec65c898a806b 0xf445cb45bd8482 0x226e16b883a9097) (w 0x238a462c6230af1 0xd0a471c0351976 0x238c4314be180e2 0x170c14b8d1691c7)))))))) (q (q (q (q (q (q (q (w 0x1a041be83790b7e 0xd428b88e30872 0xde601a88631886 0xdf610f82250af1) (w 0x2c2267ecc430069 0x343613381cf04a6 0x31a2661c1bb1985 0x11843e9818319ce)) (q (w 0x22ac12380f70822 0x127c15d848f0fe6 0xa540bb8bf517b2 0x238c37286ef11be) (w 0x16fc2e181e71062 0x22e4343810d03e2 0x218c01a829706f2 0x79c67e886283cf))) (q (q (w 0xb5c30b899a83cf 0x1e742e741f18346 0x1f4e16c84288c2f 0x24623f9c5af12c5) (w 0x13d4694483185ae 0x138c2df85c3052e 0x22e4343803503ce 0x5fc5fb403586f2)) (q (w 0x218c01a8cfc83cf 0x2f743168998806b 0x16fe07386fc86f3 0xc54023804f03a5) (w 0x10fc0268ce88b87 0x14202867511da 0x840d281d490c7 0x22ae01581d4834b)))) (q (q (q (w 0x296a45ccd411779 0x9f415948df8de2 0x2b34211427d837e 0x1d1431748e385ba) (w 0x103a0eec5bb03ba 0x71c4fa8a35076a 0x1e843d58aa1156e 0xb8c64c47459566)) (q (w 0xed449049198eca 0x12ca4cdc4fd087e 0x12ca566c7590f16 0x2ef421f4c6986ce) (w 0x33f62dc81dc9933 0x2c5e32b8497162d 0x14841d584910ee9 0x19d4292843f1972))) (q (q (w 0x85c0c64d13880a 0x29d268ac1d103aa 0x74268bc4bb0996 0x13bc4144d1f809e) (w 0x349e33a8cb09a47 0x1b523c3c7870965 0x314a694c6cb0d12 0x25043cc8d2f8d1e)) (q (w 0x63269ac4970eaa 0x32740d681d303ae 0x1d0468a41ad9a2a 0x34d43c34d3b86d6) (w 0x2b7c58c4d3f8eaa 0x1cec39a81ac9a83 0x74a6a2c6fb0e06 0x2e3a64ec1d1193a))))) (q (q (q (q (w 0xaea6a3c0230672 0x352e5648d499632 0x1eca6a6c5750db5 0xda42594d4f803a) (w 0x3546186894086d3 0x353a0dfc703037d 0x9926a9c0130032 0x28bc41b4d55834e)) (q (w 0x10ac5b64d5788ee 0x352c0bc80750566 0xdac3b887111632 0x1d543c38ac9000a) (w 0x1bd449d4787800a 0xed41508ccc9ab3 0x2ab418a47878f0e 0x1dd4382876b01a2))) (q (q (w 0x248434583b506d6 0x1e1c41b4aad809a 0xe240028d57155a 0x19d421f804d084a) (w 0x109c16b82df11da 0x9f23c3c657080a 0x34438187050e8a 0xaca13ec53f0c5e)) (q (w 0x2ab60e7818d043e 0x153468a8075048e 0x1dbc31787410e22 0x9f4659831501a2) (w 0x353a13ec04d000a 0x14ec5008ae90026 0x11bc37881850ff6 0x269c426884f0fba)))) (q (q (q (w 0x11c424c84971086 0x153601a8547091e 0x103c55b81c713e9 0xfec1a94a97952e) (w 0xc344238ae98b5a 0x269c2378c8705fe 0xe2416780051086 0x23b433a843f009a)) (q (w 0x1e1c2a682df0a8e 0x101432b8425084e 0x34400581dc8a9b 0x15342dd85b90c5e) (w 0x195c213800505be 0x101433a843f009a 0x15c431741dd91da 0xd9c23b8cb1062a))) (q (q (w 0x6b40bc8074862b 0x25fc259830d1a96 0x1cdc3888789062a 0x1d8c3b087390ece) (w 0xb8c068875f0eca 0x1341c48005171e 0x6b21b3c675087e 0x1d543ba872f0e7a)) (q (w 0x17442d786128a9b 0x73c2ba818c8ebf 0x140808b8e8aeb 0x1e1e3a081ac8ecf) (w 0xc0419c83070a99 0xce418381ac8f13 0xdac3a0873712fe 0xac1a38d06990f)))))) (q (q (q (q (q (w 0xed464382d90046 0x1e1a1a3c4971242 0xb1616287770e5e 0x28bc23b878906cd) (w 0x10fc0268389000a 0x23b432b88370cea 0xc546a84367880a 0x1cec3a38743031a)) (q (w 0x90458c876d03be 0x74410b88371592 0xb64011802b03aa 0x1432b83670006) (w 0x19d421f804d0712 0x141a388ed080a 0x19d421f804d0712 0x1d9a001c8ed080a))) (q (q (w 0x153218ac04d0712 0x344162862f08ee 0xce418382c59a8a 0x2dd218ac3150602) (w 0x211437883478d32 0xd9e421884d109e 0x232446085ab10f9 0xd9a2a6c8bf1126)) (q (w 0x34fa001c003091e 0x34bc0ef472f892e 0xc3468a873b0f22 0x74410b82410e5e) (w 0xe24011802b03aa 0x19d432b8837062a 0xc560268389080a 0x1d0e16c830119a5)))) (q (q (q (w 0x140018a1b0629 0x10fc32b8425084e 0x77447684050cea 0xabc66640039092) (w 0x25041d583b50a4a 0x25020eecac90476 0x77218ac30d0372 0x307403a41dd8482)) (q (w 0x141868c4b0e22 0xa5c325827a8e23 0x1a142d68ccd0b1a 0xc546838847076a) (w 0x3fc21581d3036a 0x10fc02682ff0712 0x1efa215cac90cea 0xeac292817f15de))) (q (q (w 0x19c3888d07108e 0x20dc4d381dd0856 0xbfc1c482cf000a 0x101433a843f009a) (w 0xb7c2a3849111da 0x1ea454b41dd85ae 0x10ae11d87711a0e 0x1a5a388c3ab172d)) (q (w 0x143b8827d17a2 0x2bb4423427d8e22 0x1efc474808507fe 0xbfc33a82470856) (w 0x10ac33a827c8857 0xb5c0ee8837134e 0x1432b854705be 0x10fc0268389059e))))) (q (q (q (q (w 0x124447684050cea 0xce416241dd893e 0x101447382d90602 0x22aa13ec04d0712) (w 0x91c1f042c58046 0x8c0158b9703aa 0x143aa897f0efa 0x10ae38884910712)) (q (w 0x2141ff85ab06ad 0x234c44f87d711b6 0x9f4215883686af 0x10fc002865703ba) (w 0x77647684050cea 0x77213ec3b51a0d 0x109421380031092 0x1632001c4050cae))) (q (q (w 0x12ac66941dd8386 0x752215c0e30932 0x353234bc021004e 0x1d1c39e8d150542) (w 0x1a5c0e8823b0482 0x1d9e0268021004e 0x1db62dd85b90c5d 0x302a3bbc16f1a95)) (q (w 0x108c03383391256 0x101433a843f0cae 0x1e2611e87468f0f 0x34b23c8c19d04c9) (w 0x39c06f87031632 0x1c0c3bb487d800a 0x134002876719d2 0x212441b8ac90192)))) (q (q (q (w 0x101433a843f0006 0x1a4c53c476791da 0xed4348836a8eef 0x1d1a455c6db0db2) (w 0x1ddc45582a50f22 0x2a5e0fc81d494f3 0x1094213838914f1 0x13438286fd0cae)) (q (w 0x23b42028675087e 0x29e633a8ac7000a 0x1b6c34883b51599 0x40453c4aed927e) (w 0x6841324a7991da 0x2f7a53cca7915df 0x21743a38215051e 0x13343ff81a3033a))) (q (q (w 0xa943104bd1806a 0x183a605c74704ce 0x1f0420086f50ba2 0x178c2ba82390486) (w 0x189c133457583ae 0x302c2ba86d5183b 0x1ddc5e8883b10ba 0x10fc02686570842)) (q (w 0x19d456388ed080a 0x21522bac0e50fbe 0x2f4468a83071ab2 0x13342ba87870eee) (w 0x10fc02687df12aa 0x19d456388ed080a 0x2b2443e457581ca 0x1bf4563857517a3))))))) (q (q (q (q (q (q (w 0x13406f86fb0e76 0x23b42028675087e 0x15d60028a7901ce 0xb443a18ce318b5) (w 0x302e06f840505ae 0x29e42ba8bd110b5 0x10fc0268767158e 0x15d647684050cea)) (q (w 0x2f4601482d71a89 0x11bc1fd85af06a5 0xce41838d1498b7 0x32c605c8708990f) (w 0x9a2638c2d718e1 0x248446e4ccd84ae 0x125c2404d2d8b6e 0x26ac0ae83b50eea))) (q (q (w 0x21943458a151242 0x34b432b877710fa 0x13407380df0dfa 0x101421f8a79000a) (w 0x15d43b3867511da 0xc5439e8d148aeb 0x149243ec1d10e8e 0x312c45583ab02a6)) (q (w 0x22aa696cac7093a 0x1474697c1530706 0x62c69684230a42 0x134563800514f2) (w 0x101433a8657087e 0x15d62ba876711da 0x1fb44658c630469 0x1d9e01a88d3101e)))) (q (q (q (w 0xb3c3b385d1136d 0x17b42a1851a8ecf 0xa741594a798b52 0x9543a38b1918c7) (w 0x1d0c3bc84770c5e 0x1bf43818b8f060e 0x1420281a10346 0x1e44132804d0712)) (q (w 0x2b2c3b388649a7f 0xc1c3a18499092e 0x66c0d081a3171e 0x9941c4848f000a) (w 0x109421380ff1a7e 0x19d421f804d0cae 0x1de23b3c8ed080a 0xf7c05c4d458ee2))) (q (q (w 0x1d9a6a5c1d300ea 0x29f23b3c8ed0202 0x1f1446686f3068e 0x1d9c2da88c311c2) (w 0x195c0018425091e 0xac23b3c575080a 0x74c14e870902e6 0x1c0c37e8b190e8e)) (q (w 0xa641414d4d800a 0x338c3bc85731a9a 0x101423b84790c5e 0x39c00280df0e06) (w 0x353e131819d0346 0x3536002897b1a99 0x61445f8d591129 0x1fea6a8c8bf0fda))))) (q (q (q (q (w 0x1fdc53b892d030a 0x2dd41a3869b1192 0x61449d492d9aa2 0xda61b283689aaf) (w 0x356e01a87ff0285 0x357601a87ff12a5 0x357e25484970ee9 0x1fb23c4c2430f11)) (q (w 0x1f926b0c8bf099a 0x15926b1c893099a 0x35326b2c5d10b5e 0x1c0c12a8b1903fa) (w 0x31fc42d4d67800a 0x35a60c08cc698ff 0x7543c389550fbd 0x85c38481d08f0f))) (q (q (w 0x1437e87470f12 0x35b63848d149ad7 0x35be14c829d0e8d 0x2f46183833917a1) (w 0x215442f892b15d1 0xd126b8c2cf10b6 0x12cc1598385039a 0x3940ce8d4f1ade)) (q (w 0x1084002818b0f1a 0x95458c8aac9ae7 0xc1c6b98aad84ce 0x140c5878d06d2) (w 0x23141414d7381ca 0x52c6598d75881e 0xd7c0e3823b1632 0x35bc25982b3056a)))) (q (q (q (w 0x1bf40ce82631a9e 0x1eac06480e70e06 0x140c5878d06d2 0x31a26a7c0e5009a) (w 0x26343844c6986be 0x2c026bbc00503aa 0x35dc1208b191ade 0x1c0c37e847708f2)) (q (w 0x359c1334b01800a 0x12cc1c8838f1acf 0x31a465983691602 0x195c6b98d4f000a) (w 0x1c0c37e80e50cea 0x1bec39d818b0f1a 0x14064804d01ce 0x2c064bc8b1886d3))) (q (q (w 0x29f46b785cd0566 0x6745564d4f8d4e 0x29f41b5830d1a9e 0xda43538b170952) (w 0x1e8438186fd0cae 0x39c37d873b0316 0x20ec00280c9009a 0x2c6415943698842)) (q (w 0x18bc3a18d6f0d2a 0x321c0ce82630eda 0x1bf42028ce305a2 0x39c37d873b0e06) (w 0x71c0a58d74955b 0x353415982b503b6 0x1bf40ce82631ade 0x32cc6b380050192)))))) (q (q (q (q (q (w 0xd7c1b2838b071a 0x3240738aad171e 0x134002818b0f56 0x95458c8d7686cb) (w 0x68c4d08aa904ce 0x10141b4842306ca 0x39c38186750cae 0xd9600280c9009a)) (q (w 0xe141a280711ad1 0xa0425981db04fe 0xda63c684770f0a 0x2ab610f822102d1) (w 0x73c10d821902d1 0xa9c6634d4d955a 0x11e40934cc79a9a 0x34540388181198e))) (q (q (w 0xda4317825504c6 0xc041838ce31abe 0x1d6c0c58405087e 0x1bf439587230e32) (w 0x1407386fb0e76 0xda621080e510c2 0x2846a581530451 0x1bec38581d30e12)) (q (w 0x6040b44d4f800a 0x86e3c4821b0432 0x23c39587471a9e 0x353e00286fd0e2a) (w 0x7341ef80b50495 0x49414181531a96 0x15cc2b88d4f03b6 0x23c23b84790c5e)))) (q (q (q (w 0x1bf43a787150966 0x31a465986fb0e16 0x2e2092c005009a 0x1c24050822902a6) (w 0x86c050c00503a6 0x1d1c093862f0ae2 0x1cac391878512f6 0x8a6002804d0dfa)) (q (w 0x56c0a58cb103a5 0x1431782830ae6 0x54405b4571809a 0x2f405240b78302) (w 0x15e40e480b702d2 0x1c642b886230502 0x13465986fd0e56 0x74a052c1db000a))) (q (q (w 0x2e431787090ae6 0x2940a9816104fe 0x140268cb3081e 0x103c2bc40a583b6) (w 0x52c14140bd83b6 0x56c141414b82a6 0x92c0a580b502c2 0x71c0e680bd0c46)) (q (w 0x29611481db014a 0x4941b18391070a 0x1eac3c1819d04c6 0x31a465986fd0e9e) (w 0x324002804d0f1a 0x25ec6b581ce817b 0x172c0fe4125800a 0x52a057c0af0297))))) (q (q (q (q (w 0x1c240578169015a 0x331a056c00503aa 0x2b4057c7890302 0x95409281d7054e) (w 0x1bf439587190eb6 0x99c0028cb310c2 0x2b663484b308f2 0x49c09280af03f9)) (q (w 0x1c8c38c875b04aa 0x218400286fd0e56 0xe441c780af84ce 0x32cc05e80ad06c6) (w 0x3243d0878d18d2 0x2b64308005009a 0x72405bc0b71559 0x1437e872b0142))) (q (q (w 0x8640c08ac08143 0x49c3a380a10f12 0x98c047862f0d1e 0x1cac3918715033a) (w 0x28600280c90dfa 0x5b4379893b10a9 0x6d40c68aad0a9a 0xbfc0938789039e)) (q (w 0x219c43086fd0e46 0x1bec39d8d150e12 0x101433a843f009a 0x284040800511da) (w 0xeac1da830d0ef2 0x2b425484971abe 0x1bf40c5848f06d2 0x1406480e70e06)))) (q (q (w 0x10fc1b28861009a 0x23b420286750cae 0x2dc0e940a181ca 0x11fc34a87470436) (w 0x674131808f0c5e 0x338c1688c870e86 0x3942028339066a 0x1cec37e872b0e2a)) (w 0x32402680e70df6 0xad800a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,31435539689726116253474836),(2,67),(4,10884011393588319059984),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(26,235),(30,69827377922156),(45,11073396756),(47,9003074083391570214949),(48,9076798002144061571207),(64,63775634268196),(70,586853704731496090487578239174),(72,936835043887792261),(76,544759511306622050728527675525),(77,108313439240333),(80,171519594920576862757786634246296548220949),(82,1871699828071740940428454789957441454317498087677127242855892449821633173499231549396189405064841304989597700),(86,48548210241241957585097699408853975529552579922045042829331456021),(87,3478871122442964060920551635436119135454573764716135236385860040339275780),(88,9408974512256620175567),(125,8117540287063193264261),(126,116558702747783),(144,262466865186185465618499870747),(145,17047216301),(146,144297005627689582487645614026992335765508),(149,8080475631340185878675),(157,74357719601440902302261449),(161,77380661434355422365843618),(166,36875705900513246224834593),(175,8781713156154913759408),(189,436899746758762513),(197,15089819494550180372486),(198,1324114368627269638),(199,1108004270019068102),(200,218259904036963),(210,3837377657284981858309),(213,10773348923201055662084),(214,48855051566222284086320996748709904388),(215,11544076420),(216,15302172813),(217,15302172804),(222,1324083581899038726),(223,19949416080169151068422148),(226,4686022498754864357455),(238,9076843046387410583687),(239,1769972931565568044),(243,436884902143926289),(245,12685009052),(246,4612208491515607687241),(248,3726625148993387438100),(258,1153052362061512877),(261,1071984268623061157),(265,76471494859125663271723153),(281,13825794191),(282,5192928284428129180262051047776406),(301,1751951388109856789),(306,3557064724),(310,1153060608197492924),(311,40878426359450087458638502489129926804),(312,981901280825409620),(316,1148544913472413897),(318,2251609940124593074095894045409286),(327,9335106447525364908189),(350,69823657410009289765077124),(354,468412297619251205),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(368,11953868506667541897220),(369,11953940561512800755716),(370,11953940565911115702276),(380,954875284611965060),(381,1026932878649892996),(382,1026937276964839556),(391,1643872141999194156),(393,12027664488512367419431),(394,144296839210555928168030771995941166981159),(395,12027736550504854511622),(398,65289669037080275546341511),(403,47834460635158),(406,963883583378350214),(407,1035941177416278150),(408,1035945575865442438),(419,1153061709319807196),(427,628933389016735290321900470288),(432,591805464962424588981524570308),(434,171519594839424938701577965736615701831701),(435,8117134914161683988532),(437,15053020595190753755202),(439,923326993851793540),(441,2150098845719447346883892655210500),(442,932334193106534532),(444,53332018634781),(445,986377388634980484),(446,4353900032388126728239),(447,119860593524899),(477,38387453479846891496267846),(478,1031445275377049801),(519,1648386740299874350),(532,50583239688212),(533,2150165700526935801809428260470790),(535,990910679573102740),(539,77380587570808037050065044),(544,51682885550102),(547,1153060608667254972),(553,999917878962077846),(556,1013428127551529110),(570,37480722140567033904218156),(573,522469789684899860),(579,74357940935342691024781490),(600,2150173130585465956269840052797468),(621,1135030266232471708),(624,1747456585514975276),(627,572010485097168925),(653,9408911461862038323398),(672,140204712976574),(674,15436906723),(686,4949484888639168088682494141178004),(690,1062977070777794724),(693,1071984270166614182),(698,4685941420766358315049),(704,1076488417469587590),(709,1071984270166769830),(711,572025879535558743),(729,262472305868950137102397882384),(734,1182071540700742918530658710458490007455080480),(735,119989023840511190087385094),(736,35062686146509021791985669),(737,807168341448865030987638505513),(742,1639370194458083372),(743,1639378441399271468),(752,1135037413527748780),(756,1648378493358686254),(757,9408852905719019782279),(765,1144045712428351662),(771,463926292795170823),(779,1783493629475127340),(781,139104663273524),(783,9408812373322977894598),(784,69825297104947),(800,1153061709118554334),(823,9335065929974743187652),(843,468400752277233669),(848,1148555905367113890),(849,9076897086833690337467),(850,1144052860663316666),(853,309520677154868823049275588645),(868,463922444504735766),(870,1153061708313116883),(872,1148557009039925461),(877,69826371108926),(878,5132053815798301307210009802981533),(884,1153061708313116862),(885,139648111247486),(891,1751936540138848260),(892,436900846605959197),(893,1769950938648330244),(894,1787965337157812228),(895,563000536660877332),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,3984965149814021595204),(900,21763099804354644795244548),(902,3252489),(903,140204712960220),(904,436896997912928321),(905,63777244880916),(907,3350797),(910,3252501),(912,3318037),(915,3318043),(916,3350811),(918,3350817),(919,11419275129165534696375321274557048461647210184732),(920,3252517),(921,3285285),(923,3350821),(924,3186983),(926,3252519),(928,3350823),(929,144294679154210597108698960016868626284550),(930,67793183675685566520407210787240026153),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(937,3350833),(938,14352044320389790793794),(939,14499618272979467206722),(940,14794766178158820032578),(942,8560257638483816398993),(943,9445872502353056833712),(944,3252549),(945,3318085),(947,31435613508228710209495060),(949,3252551),(950,531488534885449778),(952,14942340130748496445506),(953,80273342496808),(954,14610298737421724516418),(955,69826907979835),(956,222108194734179),(957,36538923740107435077656454036465512214335140085810),(960,3318097),(962,15053110685878018850874),(963,141573417281834129798997023565444356014108),(964,14610298719827592028177),(967,1026900988382969956),(968,29140078370836),(969,900800198816596040),(970,954843394345042004),(971,80273342496832),(973,1134987379439861884),(979,1143994578694602878),(982,963850593599782998),(983,1035908187637710950),(984,1008886589873487968),(985,80273342496820),(986,657604719426961424),(987,9445872496856035664072),(989,1144032512986611838),(993,15053034108739421585474),(994,3984965149811403989012),(1001,414377899861377029),(1008,1040449725718405270),(1009,10134519872),(1017,1031448573777617060),(1021,9445746396616225054880),(1024,6510092336),(1026,567041827846159105533728432178),(1034,31435871794169839217975337),(1040,4280113054991763546148),(1048,35062686146501874832449572),(1053,468429891147571241),(1061,114905475375169),(1065,127008694149255),(1073,28412966877247168575610884),(1076,9224471042172615540923),(1077,125357748199465),(1079,2353021977261153855499127815716868),(1081,2353021977261153855499129225117702),(1083,8449581680390435315848),(1085,1031448024021803144),(1086,79328117625517378872391409611159713054468502150250502),(1087,125909182521477),(1088,13221855397),(1089,572022031244599355),(1090,108312768209028),(1091,727944410248868925175312482310),(1092,9445804950009323200717),(1094,9408893443614701092999),(1101,3837377677628094717993),(1109,8275537590727082831315641160974398),(1116,252564251418715710793019604996),(1122,4538430527368699109414),(1127,68010268698602296885641361),(1131,563013732344258651),(1135,9408979023552627589310),(1137,35062686146509021792321613),(1139,463922444504809545),(1140,463924093772251215),(1141,572025880072405054),(1142,51682885672982),(1143,68726255427661),(1144,69825297276990),(1145,77380587633871627382128813),(1146,66498963579883003948712076),(1147,9445881522748330311893),(1148,50583374045204),(1149,9408839395470833500310),(1150,69827377922140),(1151,130300450209844),(1152,1067469668241670228),(1153,9445872512251077689564),(1154,4353927054535982620742),(1155,119302649348148),(1156,77379369590250428865085480),(1157,8117134914161683890240),(1158,13540387581146570522690),(1159,9445746397716005191881),(1160,119303454752808),(1161,1148557009576755388),(1162,119303454752840),(1163,119303454769224),(1164,4549522180959663712017986005454338909389996036),(1165,9335151507164830122180),(1166,119302649348160),(1167,1040449725517078678),(1168,572025880072536158),(1169,572017632124526614),(1170,7933005284632488460420),(1171,9003056068993060733060),(1172,1139528917520589001),(1173,119303454654528),(1174,5192923322693152948844808465088540),(1175,9445881522748867313852),(1176,8634107674520226177159),(1177,9335097462319832735908),(1178,9408979022453115945148),(1179,69827377872958),(1180,8117540287063462060180),(1181,1153045214430568608),(1182,977366887489404956),(1183,69827176415294),(1184,262470492037476332793191841836),(1185,9408915966558156980386),(1186,9076901584935490994326),(1187,47834460618772),(1188,8523358240),(1189,81919253839900),(1190,70125667499474967975755911),(1191,609131789255712075312540549152),(1192,1153060606586618013),(1193,1148546560659128482),(1194,88521222914112),(1195,8302007697010540576904),(1196,572022030372397118),(1197,1139534415481462938),(1198,522464290582978580),(1199,1153060608667254963),(1200,9224371956933029240979),(1201,8560320698775009566884),(1202,572025878662783005),(1203,563017030140600349),(1204,55528894308372),(1205,7969952819276588228756),(1206,7969898751338625532049),(1207,274854729019115366590001463342),(1208,9335097462319832473764),(1209,69823350833184),(1210,69825498456112),(1211,9445881522749001547998),(1212,68727262249019),(1213,2150190453584585897409895756611588),(1214,9002970490152766119957),(1215,2150183033198643116711202311913476),(1216,4538421519069932724260),(1217,572010484829143110),(1218,76473561146694288360972484),(1219,463926292795432998),(1220,69825498578976),(1221,17614238560735380151456110419145769004),(1222,4362469393),(1223,3837377660034230853670),(1224,97315302678593),(1225,572025879938302044),(1226,42041825443638678169279933591151755396),(1227,4280059003001081602077),(1228,436895898602479645),(1229,4686036009552672604239),(1230,8412616064271777267732),(1231,633901471222454571343560704204),(1232,454914145604223049),(1233,114905475416096),(1234,4280059002999135305748),(1235,1026930671908069428),(1236,2576168112700570624422407651729452),(1237,4612235521359306440781),(1238,67627750170644),(1239,563009334029361220),(1240,8389361747),(1241,68725651447876),(1242,382843355278901268),(1243,77380587570812985120686244),(1244,887272903971323924),(1245,12876304794493026664514),(1246,4280081520999218651204),(1247,74356280566222827522080855),(1248,122602056810528),(1249,9445881522749001547966),(1250,62870636653085369849487502),(1251,68727262117939),(1252,563013730800410653),(1253,7674624745369370738828),(1254,1144031959606616104),(1255,138551150084251),(1256,1139529467276443805),(1257,53332622934045),(1258,122060287959253),(1259,35736879628305),(1260,554007631661555782),(1261,990910679572062229),(1262,68010194893611054185111712),(1263,572024230804963393),(1264,69827377684545),(1265,4280131071041755045924),(1266,382851052867067933),(1267,9445881510651621875888),(1268,562996688168853533),(1269,9076811514592278274246),(1270,118761685827731),(1271,73752924596188818204934349),(1272,52231164903447),(1273,454910297112084500),(1274,4353927054535982620710),(1275,572025879938113565),(1276,69827377668125),(1277,314470321470415540720478142508),(1278,35667149065321336745304102),(1279,1071984270167023791),(1280,77380587521266241387438240),(1281,68913051754518865299013652),(1282,9445746397715736682656),(1283,9445746394417134690464),(1284,68725987065885),(1285,8818075149170713051206),(1286,8523849820),(1287,1076430138118160478),(1288,14832099453),(1289,8707854109071897624645),(1290,69827377741886),(1291,40545916528978668292919869428718125092),(1292,9076843046387409870919),(1293,562997787881611284),(1294,126457259827241),(1295,16913170549),(1296,1153060609606852796),(1297,463918595878494230),(1298,8781690634858913120422),(1299,9408911461862038323366),(1300,9408852906269715513494),(1301,1040457422433992870),(1302,3837283095438514528273),(1303,69827176357953),(1304,9408852906269715611798),(1305,8301827554674377588872),(1306,56631627399206),(1307,8523409190730717511816),(1308,1139534415213011092),(1309,9076870068535266418886),(1310,73752444949314401467441285),(1311,157908300264026684373581145366796356141092),(1312,77380661402821425928437922),(1313,9445881521099733975103),(1314,9261364533069014925476),(1315,1035937871297044532),(1316,982960057972650308992139182084),(1317,14942340133497879494722),(1318,1148541614803321039),(1319,1867893),(1320,10134519848),(1321,10134519860),(1322,55528894382121),(1323,9003002017000365129797),(1324,46733808017428),(1325,9445881522749001416894),(1326,752191854459879465),(1327,69825498677280),(1328,9261373529272213880982),(1329,53332488708128),(1330,563013731605979204),(1331,53332421550112),(1332,522470889196527684),(1333,572010485097603104),(1334,727940178934465571109608914950),(1335,9445881522747390746814),(1336,495453140528414790),(1337,887303695062114436),(1338,119860593524800),(1339,1144034165945630846),(1340,140203236565190),(1341,69826908004411),(1342,16912384107),(1343,53331616145440),(1344,1103499020117516429),(1345,68727262240860),(1346,4362461201),(1347,68727262117947),(1348,572024230804594735),(1349,63777849122883),(1350,572022030170726447),(1351,752705931634138946563052240912),(1352,17614238548355979832402798062946484240),(1353,37480722203628425615786028),(1354,37480722203630075017445425),(1355,4021858607171692167176),(1356,35062833733974056664997893),(1357,108307734503444),(1358,262470492148165809933201719312),(1359,1040453574143418569),(1360,1639378441399271473),(1361,25390246441303524251942918),(1362,9076798001594171465878),(1363,1148557009711120606),(1364,522476387627212836),(1365,1148557008100319422),(1367,563007134804648013),(1368,4353900032388126400519),(1369,4353900032388327940143),(1370,4280131071041889673252),(1371,59380540940324),(1372,35667149065323536305479753),(1373,35667149065323536439697440),(1374,9445881511203122577584),(1375,4280131071041889673284),(1377,980480551227314684194674253890),(1378,4280113054993441464356),(1379,69826908086366),(1380,69825297129531),(1381,141295700901952),(1382,2515281263158786803703400460992540),(1383,9076870067985376272585),(1384,1148544913740849353),(1385,9003002018100078477460),(1386,38387748641262869798314016),(1387,563007134804353069),(1388,69823350923296),(1389,1148555359436914878),(1390,108312969494662),(1391,4362559520),(1392,220702222412103702),(1393,1026940575633997924),(1394,563013731270139949),(1395,5172623582532897679568863211782182),(1396,8523409190730717511876),(1397,60480052568102),(1398,172884047579944536523232365190066219761692),(1399,29139809763333),(1400,609120302061871577360593395720),(1401,972895731106521223),(1402,8523358237),(1403,860257356004376670),(1404,468429892288651341),(1405,9408947493956987895931),(1406,1783486482179801134),(1407,9445804952206936744081),(1408,1000293334954581291419052679209),(1409,8375344284202294607908),(1410,9445881522749001441487),(1411,9445881522748866920621),(1412,1107989973884387367),(1413,1107989973883478039),(1414,579421832775745762476176982148),(1415,68725181653069),(1416,269902968788186869195566759980),(1417,1837529677708247086),(1418,1153049061915754605),(1419,8389353557),(1420,14905446628855839596585),(1421,571992890025566240),(1422,1108013067185963183),(1423,981902380337037398),(1424,21103644601263457654040081686669410348),(1425,9408879931166014644374),(1426,9408947493957323702462),(1427,436895898468458528),(1428,113261375807631),(1429,3837138965954975301639),(1430,8634058124478226407589),(1431,563003286043754525),(1432,70730573144651400432124101),(1433,121502545199136),(1434,77078245480477032680317118),(1435,1139534415213011140),(1436,126457193283751),(1437,8560262142083443769477),(1438,999917878962102407),(1439,5192923331761572821935160869372066),(1440,12818325536),(1441,1148538315999994054),(1442,66498484090639526938181777),(1443,1153061709319676109),(1444,3837359659931050475552),(1445,35667149065325183559393312),(1446,4612154448320548937801),(1447,1144037465621381325),(1448,32946918275626545650696196),(1449,4353900032388126875727),(1450,1765480330611507246),(1451,53332622778385),(1452,123709958054086),(1453,9408947490108965724358),(1454,126459138875433),(1455,121502545141792),(1456,11074117764),(1457,515044718053547161499015979150),(1458,436900846606229533),(1459,553999385324347465),(1460,77379554490087314904653984),(1461,122604070322238),(1462,14905541226988472623148),(1463,9335178535360133865692),(1464,1004367593928802374),(1465,9335065929974743072916),(1466,1153060609606852828),(1467,3837377677628094857224),(1468,563017029469773901),(1469,4990042282926429514369593045598345),(1470,9445777926760882086064),(1471,554007631661555734),(1472,1108007568621101266),(1473,680108421227929682),(1474,7785431311700773118084),(1475,1035950523265114246),(1476,15436677225),(1477,139646366089256),(1478,51682885648406),(1479,247610980104290664207699984388),(1480,53332488675408),(1481,69827377766485),(1482,86321663098920),(1483,53332153073729),(1484,9003074085041173471396),(1485,572025878461734974),(1486,9076770979996407218326),(1487,1153052362329686097),(1488,37480722203628425615786021),(1489,168799330009764528013187258270646756999234),(1490,35062686146509021792247844),(1491,9445795942809799827632),(1492,972895731307823239),(1493,563003285842878496),(1494,4612208486566060204064),(1495,9445746397715736633504),(1496,4612208486565254938669),(1497,9003002018649834406021),(1498,8449631216137508806790),(1499,68725986992195),(1500,16912982191),(1501,9445746397716005183689),(1502,12027736547755672788998),(1503,9408852909568585629841),(1504,9408884439714182586569),(1505,55529833930793),(1506,1153061709118496990),(1507,69825498636355),(1508,4362584093),(1509,8302025743298712903840),(1510,8117540287059636330629),(1511,69823350833169),(1512,1159757182711809136869282310201778059092312070),(1513,1044961021792911492),(1514,8302034753247350694048),(1515,1153061707440578750),(1516,563003286044024861),(1517,140202833797318),(1518,46732801359901),(1519,1139536614907412668),(1520,3837283095438648746001),(1521,8523368657784919343254),(1522,531478088182808646),(1523,567041827846181644974490099828),(1524,53332622876701),(1525,8449581680390569533588),(1526,9335178530960543547549),(1527,9335065929974743187604),(1528,9076770979996205965462),(1529,9002984002601856114836),(1530,53332622934081),(1531,292768063391268881),(1532,8302007727800557535380),(1533,999917878962151559),(1534,53330676531248),(1535,9335151507164830122148),(1536,995359295028215876),(1537,139102651064477),(1538,69825498677277),(1539,1130525566757953671),(1540,51682885648454),(1541,95043462333967462457727414593742225031099345015054342),(1542,77380661308244735987212496),(1543,9003002018649833898131),(1544,35737349365777),(1545,9445804952206936891567),(1546,1013428677844263047),(1547,125908377215123),(1548,1148544913942175945),(1549,12818587713),(1550,67627750170660),(1551,9408852908469007302810),(1552,1153061706366836926),(1553,7969930299079227113605),(1554,9076798003793396162695),(1555,1031442526463664276),(1556,127008023060627),(1557,7563957791726800871560),(1558,73753182904657293078077641),(1559,1031442526463713481),(1560,1062977070777794597),(1561,53330676416541),(1562,53330676531229),(1563,65289927291497307614773383),(1564,1107983376009314367),(1565,7969898751338625532039),(1566,609136020754362200886062203080),(1567,4612208489316181753924),(1568,968378385436033174),(1569,6510092350),(1570,8560262140434176311432),(1571,9076798003793396162710),(1572,9003074085041039106244),(1573,123314344747336099095494722),(1574,8560302678878136598664),(1575,4021858626415561875526),(1576,3837161484502867968005),(1577,110016861820452615211286572),(1578,3579091739247060246597),(1579,311994441502525245713119985710),(1580,4990047236500344315685013342699654),(1581,1031448023216472260),(1582,20605184100368234344513846969725632540),(1583,9445746396616023679136),(1584,954875284611965093),(1585,4362469423),(1586,1153060607593250989),(1587,1153045214564909201),(1589,69219305180665321144688788),(1590,1108004270019068111),(1591,463926291520200745),(1592,454910296507981865),(1593,3557179412),(1594,292185285143143893822542757924),(1595,1783494729120989230),(1596,4280099517803394138117),(1597,9408979023553500029150),(1598,9445872504002324045969),(1599,1139532208202579996),(1600,1153060606586691772),(1601,941309501624598536),(1602,995412079304810661),(1604,35667370430758769427931209),(1605,35667370430758769629257801),(1606,332152148205239737023341769194789487059014),(1607,9408979022453182972082),(1608,9445746397716005167305),(1609,1153061707440644241),(1610,139646433304677),(1611,9408839397120100843670),(1612,6612357715470792687868834457649158),(1613,19949194611137382822494212),(1614,722988418703555085364703068164),(1615,139652338819167),(1616,1144031959606591520),(1617,1035951066376331360),(1618,85771571437601),(1619,9408852905719624155286),(1620,9445746397714998100125),(1621,6375874583),(1622,999917878961578119),(1623,8523409192380991725769),(1625,252563344724350999821138575364),(1626,2576128491667288936085707345477676),(1627,454907547729051716),(1628,53332622811168),(1629,8523620417),(1630,1144037465621504206),(1631,1144037465621504199),(1632,262463237744553761983627837444),(1633,35667149065323534828773383),(1634,144294679032498808326202026140991415001134),(1636,1026938368556441637),(1637,901257829137551587253078556713),(1638,63775231344659),(1639,1008926177124515936),(1640,9445872507302469804233),(1641,262470492037476332790507159556),(1642,2150158271677700505475193753354244),(1643,3837359664329499680836),(1644,122060287959187),(1645,9445872504003733618864),(1646,8744747577974843482260),(1647,8191327264454791561351),(1648,572004986935435337),(1650,55528894382125),(1651,7933005263191206428817),(1652,19949194611138482535448580),(1653,119687567288493311217205314),(1654,572010485097619518),(1655,1648378493358686257),(1656,631424986976139924156146090146),(1657,17614096571487847391846150224063021060),(1658,563003286044188737),(1659,990909029500354708),(1660,120960574890117),(1661,35738288988177),(1662,120896935915540699075215378),(1663,9076870067985376362662),(1664,3837377660034230853640),(1665,9076870068535266394247),(1666,66498963746517840032841861),(1667,2150187984958800258232302042628102),(1668,53332488618001),(1669,21104030036379032638833938168294096940),(1670,4989943225052237717372681677250596),(1671,69825498677328),(1672,563013732344225877),(1673,980480551227332701892322541600),(1674,88859885123832280323784710),(1675,1013431426018943040),(1676,9445881521099197178046),(1677,589329282504707858800415850583),(1678,69827377741889),(1679,3837242545447534395399),(1680,9003074085041039229100),(1681,123151678365736),(1682,1071984270166999206),(1683,69826371084375),(1684,5132053815797784654234915712122974),(1685,69823350833181),(1686,67793203943233542471120168365641449495),(1687,555361926702991462843680771187019614527511),(1688,9408911464061128679632),(1689,2150190453584401461496005454520324),(1690,170160459416591147117440153766862373896236),(1691,122604070346817),(1692,534850247008262334054359171206),(1693,144297005607451744771218019579545409093638),(1694,8707908163813708046500),(1695,88308679989920574772047049963838048814484693490761746),(1696,14905446628855235551264),(1697,76775866181380616597323926),(1698,262474119626695511910847709250),(1699,247610980067397176060280905734),(1700,14905446628855839531040),(1702,31435539509557940829028378),(1704,76472970796769806901641244),(1705,1053962173398220852),(1706,55528894341140),(1707,1153045214430568605),(1708,1139534415548457120),(1709,9445881522748464136256),(1710,140200551743552),(1711,119688268305299409180672066),(1712,9335079443514820132892),(1713,9335047906772287815708),(1714,1139536613296603300),(1717,144297004998900219733260746104014727331844),(1718,400189345531952899826192584628656995876868),(1719,1783483730917580844),(1720,7305370073132364767296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506578,get4 s2506578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67413186b70149 0x32cc37e874f0f56 0x2bc0648005009a 0xe0c1c5838d1966) (w 0x2b45c7835f06c6 0x39c0c580a10846 0x218400280c9009a 0x19d432b843f06ca)) (q (w 0x28607288ed080a 0x1e1a052c4211075 0x68c68a87090f12 0xd94430889b014a) (w 0x39c37e86fb0e76 0x1342ba80a101ca 0x1d9c47680c9087e 0x2b62028675000a))) (q (q (w 0x2adc09281f90f0d 0x218444d80a50346 0x28407280e706ca 0x32421f804d0aea) (w 0x101433a876711da 0x2840d18081015a 0x28632b87670aea 0x345412383850011)) (q (w 0x840138697068a 0x108c424842b10c6 0x195c180830717a2 0xad2004c005080a) (w 0x5bc00286fd1ade 0x2be12082ba815b 0x2c0b78cfd015a 0x134064800510c6)))) (q (q (q (w 0x101433a8657087e 0x6244b640ad91da 0x210c41e87bf08de 0x240568697048e) (w 0x1d9c06480ff01b2 0x101433a843f009a 0x632004c0a111da 0xc04183836b0e82)) (q (w 0x240508836815b 0x109c1c48b8e8013 0xe2c35b40a1884a 0x2f619a8b96816f) (w 0x2384466870f11b9 0x52e0c58c4b024b 0x546432834710b9 0x123c05e814b084d))) (q (q (w 0x13400284050cae 0x315421140bd8602 0x101432b80bd0297 0x56e6668742817b) (w 0x1274625818b084e 0x52c18084050922 0x1432b80bd10c2 0x23b433a843f009a)) (q (w 0x127c0a540bd880a 0x19d421f8657017a 0x333469f40bd880a 0x101433a843f0cae) (w 0x123c092842111da 0x2e3c6a38c508297 0x85c430887c82c3 0x1e4413581d104aa))))) (q (q (q (q (w 0x2e3c6a381610342 0x195c210814b199a 0x19d421f804d000a 0x124405e88ed080a) (w 0x5dc689414b893a 0x32407381618dfa 0x19d421f804d000a 0x123c4768125080a)) (q (w 0x195c202814b084e 0x73c6a6818c824b 0x75e12a8263024e 0x1e14140827f02d1) (w 0x1dea0ebc1d70c5e 0x7540c6826303b6 0x54c0ba870903a6 0x1bf4391800b03ae))) (q (q (w 0x1406486fb0e76 0x23a41da83b70ef2 0x10fc02680c90e06 0x35b2005c0050cea) (w 0x1bf412a82630f12 0x75e00286fb0e76 0x76c0b481750495 0x1e14140827f03b2)) (q (w 0x1bf43a781d70c5e 0x1406487030ef2 0x312c47483b70016 0x39c0c5812510c2) (w 0x195c248814b084e 0x10fc0268999000a 0x2f447684050cea 0x2e3c1c1851c8017)))) (q (q (q (w 0x109421180c901ce 0x13400286570016 0x23b42028675087e 0x2e2ba8009017a) (w 0x62c1d583831231 0x108c541851d01ce 0x2f4005849f084a 0x195c476843f009a)) (q (w 0x15d400284050cea 0x1c3c426400b8012 0x15d405ec84f108a 0x2c004849f091e) (w 0x5c41c1851e824b 0x3240028bd1171e 0xa4431804d0052 0x195c4768423087e))) (q (q (w 0xc00484050cea 0x582005c1250016 0x101433a843f009a 0x25a2092c00511da) (w 0x1d1468a40a5814a 0x3574686414b83aa 0x332c0fa88670d02 0x5d428f8bbd0166)) (q (w 0x68c07f814b0e12 0x1bec39d87a10ede 0x62c2ba8005009a 0x39c06f8125000a) (w 0x10fc476804d12d2 0x26840d18aa90cea 0x24052842305ba 0x2960058657080a)))))) (q (q (q (q (q (w 0x14741d58b1706d5 0x62c052849f11de 0x2aa421f804d12d2 0x19d432b81a311da) (w 0x2c0048005080a 0x1e6439c818c814b 0x14fc10b804d1542 0x6942e08a9903a2)) (q (w 0x12844318021004e 0x2c0048657093a 0x10fc47680a50006 0x218a059c4050cea) (w 0x2cc21182df17d2 0xc00580090cae 0x3352059c405014a 0x108c28e82df162e))) (q (q (w 0x2cc24f88ef1506 0x23b4064843f009a 0x1420286750cae 0x294001800b0012) (w 0xdac57787048007 0x233427f81010206 0x2f82004c48f0e1e 0x14dc3ea889d07a2)) (q (w 0x2e3798bbf1276 0x6243ea816317ed 0x24463800b02da 0x123c2718005087a) (w 0xac412a8b188013 0x12cc14b8bdd02de 0x1d64340878b14b6 0x22fc46686f10ee2)))) (q (q (q (w 0x56a005c48f0e1e 0x234462d889d0612 0xecc00588dd118e 0x19d4004844505fe) (w 0xe2423d84e3000a 0x101421382cf084a 0x26da004c4ef0cae 0x174437a80a580b6)) (q (w 0x2962e880a48167 0x234c05984ef1191 0x123c167800911ca 0x101432b8425084e) (w 0x1c45df87ce8013 0x35443f68345030a 0xe143778347117e 0x11cc27784ff0016))) (q (q (w 0x138c002848f0842 0xa3c223400b81ca 0x31ec29b85f50bfe 0x1fb46b08681030a) (w 0xd437788bf101e 0x230c26687f0824b 0x358c0cd8d648297 0xdac12a82d104ce)) (q (w 0xac438287031632 0x39c0aa81630206 0x3940a582cf01be 0x1d0a0adc4f909fe) (w 0x250a0b0c2d10612 0x18f45208977050a 0x35942b08193040e 0x28842e886670b5e))))) (q (q (q (q (w 0x11120b1c0350d32 0x101427c815b02c2 0x358c072814b01be 0xb3c271800502c6) (w 0x1bbc092834701ca 0x108c27780e509c6 0x62a005c4050016 0x5841b584450206)) (q (w 0x52e06f840505a2 0x52a0adc46f175d 0x28b20a5c4ff09f2 0x2efc29b87d507a2) (w 0x22740a58423091e 0x1014379818502b6 0x3943fa88dd09c6 0x58c27788c682c7))) (q (q (w 0x1433a86570016 0x29da005c0030012 0x14dc5b783eb0d36 0x133437a81851952) (w 0x69464f88c8834b 0x234c3fb86670ba2 0x24072800b11ca 0x2600184e30872)) (q (w 0x347a005c4cd1aad 0x6960818445008e 0x13fc27c836b0316 0x20ec16e81d7880a) (w 0x195c0d18aa9000a 0xc0edc9690cea 0x140400140098012 0x29442e40098012)))) (q (q (q (w 0x123c1678acb10ca 0x7f62028425084e 0x25fc1c08c7f1259 0x1427f84f90296) (w 0x86e072886101ce 0x23940b1c163118d 0x86e56580050436 0x58c092c3470249)) (q (w 0x101410d8423091e 0x39443384e3000a 0x58e0fe84ef1596 0x58a0fec6f510b5) (w 0xc00481db0a02 0x2d82004c6570cea 0x40c2224163806e 0x86e4bd857883b7))) (q (q (w 0x1f0c114c2570e09 0x109c3e2826b05be 0x101427f81a3084a 0x17b468c427f800a) (w 0x1e4437b84e08503 0x9a412b82650342 0x1ac58c8b2a854f 0xac64bf87711282)) (q (w 0x74c3cc823b0e01 0x1114021804b0b9a 0x1abc15382b10766 0x29f40d0862704aa) (w 0x19d43c8826504d2 0x13fc1b542a78d4e 0x95c38288610563 0x12a41538269000a))))))) (q (q (q (q (q (q (w 0x14213847b084a 0xf8a153c657080a 0x6dc1a181d3047a 0x2504184806b0efe) (w 0x29f20dbc97f0eae 0x1e7c62943658d4e 0x10c1a182e30ec6 0x6dc1d983ad088a)) (q (w 0x14313825506ca 0x9a433a81a5033a 0x1094254849f054e 0x195c202842708f6) (w 0xe2c0eb41b795de 0x189c21086b50b6a 0x75a153c00504c6 0x29f41b2c4a9000a))) (q (q (w 0x195c13182a70846 0x6dc20286a70cea 0x1db4002814a854f 0x17b467f4369880a) (w 0xb8a1c6c67d0a86 0x62c3b28369016e 0x19d415380e7000a 0xda60db84210cae)) (q (w 0xe46073814b12fd 0x1d8c3cf85cd0d6d 0x1114021834305c6 0x141c883b3075a) (w 0x674210876d01ce 0x2c5c05b8405034a 0x19d4153842106d2 0xc00481b70cae)))) (q (q (q (w 0x140c582b0816f 0xc2403583408563 0x12a411d8d3486d3 0xacc0ac82ba887b) (w 0x10f632b843d08f3 0x18bc2e681910f39 0x1427f843c88f7 0x195c33a84050eda)) (q (w 0x8640c0816488ff 0x1a3c4a08127047a 0x1240e981910c5e 0x1114023804f0622) (w 0xdac39687290206 0x146af876d000a 0x195c33a84050eda 0x13fc2548473093e))) (q (q (w 0xd940ce82b108fe 0x2dc21184730952 0x6dc06f82a70eda 0x27a400186750cae) (w 0x9fa024c4050012 0x2abc55481a503ae 0x19d432b80490346 0x240018005080a)) (q (w 0x12627f8d5e8013 0x111451183390359 0x6460048848816f 0x76a0d6c6f51085) (w 0x1d8c39a41b78612 0x12c1a18c9d05c6 0xecc1d684450086 0x12c22241d78002))))) (q (q (q (q (w 0x1cd4184806b193a 0x40eb877112fe 0x496377812483af 0x354a0edc1090f35) (w 0xd9c25c84c9160a 0xd4421884f0de2 0x334a11ec84f0d02 0x9fe27c84ff03ae)) (q (w 0x32439a873f016d 0x9fc52581d712fe 0x2de27c84ff0052 0x10aa0ebc23d1099) (w 0x14040eb423d81ba 0xc27780090006 0x9fe2d4856083af 0x9fa153c5df035d))) (q (q (w 0x23fc333827f8a86 0x7ca171c845108e 0xd411a41f3806a 0xa3e01a828e846b) (w 0x254a19cc035133d 0xd40094365806a 0x6601a80188027 0x223200ec0350039)) (q (w 0xd45984367806a 0x11fe01a8b0c8857 0x2cfa259c0351261 0xd40a144e1806a) (w 0x147e01a86dc8287 0x33c22a6c0351659 0x13bc0014035806a 0x12c0218c9c8ae3)))) (q (q (q (w 0xe344084573888a 0x15d60ca880f1032 0x1d5439983b30ae5 0x3a4424871b0e3e) (w 0x15ce00280070002 0x23e22e5c009106d 0x4c3d94695893e 0x1adc1c580b68d6b)) (q (w 0x12b44248423016f 0xc33a8657080a 0x33a236ec0050012 0x2da384c0050206) (w 0x1400480030cea 0x2de32b84050846 0x10f621e824108f1 0x101467484450766))) (q (q (w 0x172c00280090cea 0x13fc39744798006 0x11e434b823b0482 0x2dc23984a90ae6) (w 0xc33a8657080a 0x15c42e580050012 0x2de00488490dba 0xc00284ff0879)) (q (w 0x101432b80b7084a 0x75c00488490b96 0x6940df862e816f 0x11f446b85530a92) (w 0x6942a986b6837f 0x13fc33a87750dfa 0xc0028009037e 0x2dc55780e301ba)))))) (q (q (q (q (q (w 0x19d454384050846 0x31d44a041bf8cae 0xc5463a41d7862a 0xecc0eb8d06887b) (w 0x17240d28ce9088a 0x1ac435b868f0aa6 0x140048003162e 0x108c16f89a1155e)) (q (w 0x2dc32b84050cea 0x6fe47c81bf03af 0x73c110821f02c9 0x92c536416595c2) (w 0x341c038818102ca 0x18bc355853f1a2a 0x3a400380cd0196 0x1cf43968753088a))) (q (q (w 0x1dd41b587090e3a 0x17243548473000a 0x292c39f416589fe 0x9c2e0853f1a2a) (w 0x26bc0b280010042 0x1433a8657080a 0x127c25684a90006 0x6fc2108009016e)) (q (w 0x88c10f893682cb 0x170429f8d148303 0x3a40008021004e 0x96421e87488443) (w 0x155c35485c90c5e 0x53c05c424b8a7e 0x89c31383df01a6 0x74c4fa86af00ea)))) (q (q (q (w 0x2e60038ab30372 0x23c05c89791281 0x341c125819f0aa6 0x1c3438b877d088a) (w 0xdac3b887550202 0x1c23980050eea 0x12a4001867509fe 0x59421382d705be)) (q (w 0x6fc24f84ad080a 0x35c2047c0b70cae 0x40c22282ff05ae 0x10143ba86fd0c0e) (w 0x2dc16f80050cea 0xc239808f09fe 0x10140b284270952 0x212432b81bf093e))) (q (q (w 0x1d40e9408f8012 0x25043868b19150a 0x341c18a87750ee2 0x2e60eb88f880eb) (w 0x154c4bc800500e9 0x1114683824b033e 0x11cc00287710202 0x195c20284ff000e)) (q (w 0x2e455780030cea 0x2dc16b82df011e 0x154c58085c280eb 0x40c30381a5088a) (w 0x1dd43b8876b0dfa 0xb5c03a84ff0cea 0x1432b840505be 0x2e423980b7155e))))) (q (q (q (q (w 0x155203ac003011e 0x34e29f824b0d56 0x73c159821f0159 0x2c640ac828282cb) (w 0x156c35481651a82 0x11cc1d98d070ee2 0x59435589ae82cb 0x11141d9877101a6)) (q (w 0x1c06480cd0196 0x882065c4730cea 0x32c024871d0e7a 0x195c2028075084e) (w 0x2dc55780050012 0x126001808f0172 0xacc0e7821f0e8d 0x17240d28d6b0dfa))) (q (q (w 0x1adc06e80e30aa6 0x2a1c50d89a10846 0x195c2028049095a 0x23c05b80050cea) (w 0x1ada024c0091092 0x109a03ac657095a 0x24426408f847a 0x2fdc3df40b98092)) (q (w 0xfec29c816d0312 0x1bc42378a5b052e 0x210c427883d0d02 0xc27180090172) (w 0x10142e589a10ae2 0x2e60018501016e 0x238c29f85ed108d 0x11bc48740cb8cae)))) (q (q (q (w 0xda411e8a0281a7 0x2b34069883d134e 0x1a0427f8c7b0196 0x210c426884f0de2) (w 0x140048657080a 0x12405b854709c6 0x2e4239848f0ae2 0xe00185010006)) (q (w 0x1eba004c01d0f35 0x126009801d0032 0x1842001c1910005 0x6435a40b78bc6) (w 0x743b940b9803a 0x17fc63d40cb8026 0x1a6436384470c62 0xc40e40d38a6e))) (q (q (w 0x646558888682cb 0x220dfc5ed0671 0x1ac2004c0130032 0x1adc2a981d7983a) (w 0x208a110c6571036 0x10c41685ab0686 0x66c22285770aca 0x99c1d983ad0772)) (q (w 0xac431386230722 0x17141c586b1162e 0x2a2c40d882b0d6e 0x10142118221059e) (w 0xc47c86750cae 0x111a021c0031066 0xc40d4221851e 0x8f60c287da844f)))))))) (q (q (q (q (q (q (q (w 0x333a125c0e51052 0x17644a884470982 0x1fac1b285f3051e 0x96615586ef101a) (w 0xb7448283110561 0x56c44b8d63024a 0x96427c814b0bda 0x109421180e50496)) (q (w 0x25dc52d85e3044e 0x19d432b84050dde 0x13bc00286810006 0xc41a84e30086) (w 0x52e37985348087 0x34a125c4ef1085 0xaac069c6f1051e 0xc4637886990dce))) (q (q (w 0x91418ac2991281 0xe4615d82b5047e 0xf7e07780f50f61 0x10c001849f1051) (w 0x238c5e28ca2887b 0x101434c81250dde 0x13fc566848f0cae 0x10c002847309c6)) (q (w 0x496277843d118e 0x9540fb829d1281 0x2f7413282bb056a 0x216c21ec16f01ca) (w 0x11cc27f81250956 0x13bc00282270086 0x11e60c287de824b 0x8f21c8c4a90721)))) (q (q (q (w 0x5cc1c8423d8006 0x11f623788ce8723 0x109c13482d90451 0x195c20281b70562) (w 0x1427f836b0cea 0x1ef423e88228563 0x13fc1c884a90562 0x138c2478473000a)) (q (w 0x594158c23d0006 0xe460218227024a 0x1a043fc83111065 0x123c27180030722) (w 0xc460218125047a 0x1fb46458bc50fdd 0xaac49e84e10cce 0x31ec52d85350bc6))) (q (q (w 0xac43fa86990de2 0x8f418887d90d02 0x123c271867502ca 0x49428b82270086) (w 0x24ac4878854847b 0xccc4ce42b18a2e 0xaac27086670562 0x1a6437886810dce)) (q (w 0x138c20288650ffe 0x12b411380e5091e 0x4960928043047a 0x11cc09284ff0879) (w 0x8f42558227000a 0xc41a40438086 0xf2c28940438086 0x29d2092ca5b1386))))) (q (q (q (q (w 0x176411a423d8982 0xc41942b18dde 0x10c0b28bf5093e 0x27d412e8b088623) (w 0x178c2fa882d03e6 0x20ac1b281430a82 0x1fe437783470562 0x19d407f82b18d02)) (q (w 0x12843ed848f11da 0x10c0b2800317ea 0x81c22343118622 0xe461028d5c868f) (w 0x23a21ec6f31789 0x195c202830102c2 0xc414408f8932 0x1abc2a980a088fb))) (q (q (w 0x189c12b802b02c2 0x10141348265084e 0x11f2255cb170cae 0x357c21143118622) (w 0x195c202830102c2 0xad41228d6e8603 0x25b223ec1730576 0x208c3de818508de)) (q (w 0x6243dc44f98fb6 0x11f427c44ff830a 0x1bf418080d901fe 0x2c5c25580df01ce) (w 0x14001840513d2 0x13341584301809a 0xc33a88330fb6 0x10fc072830101fe)))) (q (q (q (w 0x10c47684050cea 0x12ae113831102ca 0xedc3a4823f0175 0x1dd46aa80770756) (w 0x1c0c37e80a10e16 0x954132802b0df6 0x4045ee8499011e 0x13400287db0f7a)) (q (w 0x101421384250712 0x6406540778cae 0x3fc15887da8143 0x195c2558425091e) (w 0x10fc18080031066 0x10c47684050cea 0x2ee188822702ca 0x2141fe846f06a9))) (q (q (w 0x5bc04780771046 0xc08080bb026a 0x109402682ff000a 0x12ac32b8427059e) (w 0x23b42028675087e 0x89c18881650086 0x1de25087f68087 0x10e00180431069)) (q (w 0x17142ab408f8a02 0x32e2378c3a8177 0x25220b2c2d919e5 0x7dc15d423f82da) (w 0xb661c283448563 0x99a188c53f11c5 0xfac29b43b783f6 0x1bd443243fd8dea)))))) (q (q (q (q (q (w 0x152654482b28957 0x1ce455807305b1 0x39c02687051a59 0x23b4213843f01be) (w 0x19d432b8405000a 0xb6604782270086 0x156e57a82a115d9 0x10fc0218389057e)) (q (w 0x2e5c04784050cea 0x101433a843f066a 0x32ec5664571811e 0x28ba2b9c389057e) (w 0xc342b945c18d22 0x15cc3888d068ae7 0x12842488389057e 0x5742404573809a))) (q (q (w 0x302c0b288ab0c4e 0x37c21182d119c2 0x19d421f804d0316 0x170e2028657084a) (w 0x1ca2e5c6fd08f9 0x1bec150847d0e16 0x37c073818b0dfa 0x195c1808571084e)) (q (w 0x13440f82270086 0x23b42028675087e 0xc40e808f0006 0x39c2e584f880e7) (w 0x109c4f280d901be 0x15c607f881f0cae 0xc042b883890ab5 0x13440f82270086)))) (q (q (q (w 0x23b42028675087e 0xc0398517011e 0x2072039c003103a 0x1bf42e184f908fa) (w 0x36406f80e501ce 0x10c32b8073084a 0x13407f881f044e 0x23b42028675087e)) (q (w 0x582039c08f0006 0x10842488657199a 0x5842b9881c82c3 0x207c021849f05b2) (w 0x23c4768675087e 0x89c20280731052 0x62c69741618006 0x108c21285210a3a))) (q (q (w 0x195c039882902c2 0x13440f82270086 0x23b42028675087e 0xcfa021c08f0006) (w 0x20bc0214073870a 0x31642c640038006 0xfc417583548087 0x5861868120811f)) (q (w 0x14ea113c4ef17e9 0xc0637a82d98802 0x32d223ec6f516e9 0x132c00e44f98b92) (w 0x19f463d455b8976 0xba42b245718bee 0x132405c45738ba6 0xa7c2a445c38972))))) (q (q (q (q (w 0xae0158a588a93 0x17322e5c3c906a9 0x326428e430f861e 0x1b761fa853a8bff) (w 0x1fda37dc28f0d8d 0x135411e470981ca 0x1c2e1ee8a2c847b 0x14fc386c1a30aad)) (q (w 0x1b941e58a5a8e2b 0xafc0b247178d32 0x1c663c8887282cb 0xd9238ec67b1911) (w 0x6ba38fc5410bb2 0xa9c2b34723840e 0x1dba153c6670ac2 0x101421285ff0316))) (q (q (w 0x22fa2ffc6570cea 0x2ffa394c8290b46 0x1fe42d1880f0cce 0x1cae2c981930332) (w 0x206a396cc9511a5 0x22e2397c8450b46 0x147406480e3009a 0x1014212898311da)) (q (w 0x38e25084ed0cae 0x1e4a399c3fb0ebd 0x1cd600e80130032 0x15464a3855104c9) (w 0x29d239cc48f0149 0x2884305869b0bde 0x158410381ff1902 0x17442a185631a42)))) (q (q (q (w 0x167442e885f0cce 0x29d239dc5930b46 0x20723a0c4b90992 0x26123a1c0030e76) (w 0x168c40e474585d2 0x9f4694474f8006 0x23b4247849d009a 0xa442118a691306)) (q (w 0x1f7c2b08d21059e 0x167442f80e30a86 0x218442884050b4e 0xc2c986570cea) (w 0x1d3c42e85d10cce 0x1d0c56581fd09da 0x7ca071c81d0d4e 0x804305427d8bb2))) (q (q (w 0x190c58e47438bb2 0x1d3e34286cb0a3e 0x18dc319812d0919 0x4ee2f7813a825b) (w 0x50a246c3e70171 0x1d6e14782910bea 0x158a3afc5991569 0x1b2a3b3cd2103fe)) (q (w 0xa3a3b7c69b0982 0x16a45cc4215842a 0x1dee2fc81428ef3 0x25023bec77116d9) (w 0x123c270478384aa 0x1e1e14282928f0b 0xd1e2ef834712e1 0x99a2fcc5f913fd))))))) (q (q (q (q (q (q (w 0x1ac0e94789833a 0x1e3601c8a728f17 0x325a3e1c463195d 0x1a0c56747f18a1e) (w 0x21f623089d490c7 0x2c122b9c5af0ae5 0x1bcc64948878de2 0x22ae3388920911b)) (q (w 0x2a45cc6531325 0x1bd4399400b8dea 0x233e3428b1c8e67 0x11d209dc5ad0275) (w 0x197c358447583f2 0x23b60028c9a91c7 0x322a47cc66318f1 0x1a0401a49198cf6))) (q (q (w 0x20562d28814806b 0x712171c6a705c5 0x19840f641c58cee 0x24ae32f86ae83db) (w 0x1d6a496c65f0d6d 0x1974532475b8dde 0x24f632f8bb09263 0x26924a1c65d1355)) (q (w 0x19ec4fe49538cca 0x25c632f89c892db 0x341a4bfc2bf12fd 0x194c35849858582) (w 0x34e26680d29327 0x2b238ac5990e29 0x2b1c4d440ad8612 0x24662cb89188613)))) (q (q (q (w 0x2b238ac6630e29 0xb5c4f940ad8582 0x111c34e827c9333 0x18224cfc28f0d8e) (w 0xe6c36149a586c2 0x18ec323827a9353 0x246e2d7891a9357 0x26de1f883e50025)) (q (w 0x47a4e4ca190db5 0x8b430849d580fe 0x1c2442749e589c2 0x211c07287ee93d3) (w 0xd9c00e86b493e7 0x208a1b3c50d0a0e 0x165441646b590d6 0x23024fecb5d1056))) (q (q (w 0x20aa501c8290b3a 0x286e43586b50b42 0x28b641a859d11b5 0x1d0c2c486350d89) (w 0x17b41b282730bb2 0x1a1434c86ef0a82 0x101438889828d8b 0x127424889848e23)) (q (w 0x1014221804d0bfe 0x169c41545ff8cea 0x1c442ff4a658b42 0x17fe20284ed1306) (w 0x1ca40058af50fd9 0x15b400288cd0bfe 0x1cbc53286b513fa 0x1542388c0e30006))))) (q (q (q (q (w 0x20a400587db01ca 0x1c442d1882f0bfe 0x164c39786c50e5a 0x15b4002872b01c6) (w 0xc53286b513fa 0x1dbc4f489468aa3 0x227c09d874514ee 0x158416788350b4e)) (q (w 0xc2c98d21040e 0x199c2e887790a86 0x1c463448a2e8d6b 0x1ad4211848f0d96) (w 0x1a143628d21040e 0x1cac0718657080a 0x150c2b082cf0ef2 0x164c2a885d10cce))) (q (q (w 0x27cc21246b58006 0x1c3c2478657080a 0x206c4cb87da8d8b 0x123c3ad86c50b3a) (w 0x1a64377870f1442 0x15443958657080a 0xd82362c0030d6a 0x2c30489f31536)) (q (w 0x280c37a83fb08de 0x10e442388d50bfe 0x2e2419980050b26 0x1b6a2ffc0e30006) (w 0x260c2b7876f8542 0xc4cbc40509da 0xd840728a9a93e7 0x11bc00586090fb6)))) (q (q (q (w 0x27cc41486f507f6 0x28b42ff859d1036 0x38c2c984390d8a 0x1ad45c485510ba2) (w 0x31f43e740e38006 0x1de41038d2086c3 0x272421f45518a86 0x1b6a2ffc2a10a02)) (q (w 0x192c2f1827b052e 0xbfc07f858d0b16 0x13b434289830886 0x1b1624782268d6b) (w 0xaec11c89a30c25 0x15be2b7843e9347 0x272640785951021 0x66440c85ed144d))) (q (q (w 0xbfc5f249f3832a 0x116022818c944f 0x16a42e8855117bd 0x12f426780a0831b) (w 0x29b601d842e94cb 0x23da539c1cd04c9 0x23ce334869911e6 0x2f141b284e31666)) (q (w 0x2c6a545c6990a82 0x1bbc4644aa18476 0x3452557c6f5155b 0x13241384ab18342) (w 0x16ac4b14ab58972 0x14045bf4ac18a86 0x8b40f94acd945e 0x2b8623a8556959f)))))) (q (q (q (q (q (w 0x178c2c5856b137d 0x189447886d5052e 0x15ae34284ed0d6a 0x28ba2c5c39505f5) (w 0x95413446b58c4e 0xac61588264937f 0x1bee33484d30df5 0x346a576c2ff0681)) (q (w 0x190c3238689141e 0x1a2433c8af70cf2 0x283e12381d48c8f 0xdfc00c801d058d) (w 0x10d2577c2f705e6 0x4c215801d0596 0x20ea215c37f0032 0x7044cf4af7859e))) (q (q (w 0xb0c6044b01832a 0xed457e4b058582 0x19e422089231492 0x23cc3bd86fa9247) (w 0x25423bdc69909a6 0x133c05c4afd8eb6 0xa241494b09897a 0xe401980be961b)) (q (w 0x1c6c0754b1b85f6 0x2c7600286f701d7 0x2cae37e81031491 0x2c74596c02704cd) (w 0x14942738ac29663 0x18b41334ac39972 0x2cfe0bb8a8a9667 0xca42c883cf00c9)))) (q (q (q (w 0xca6310826880cb 0x2b8c05080d912d1 0x1fec3db83f50856 0x1314334893b0a76) (w 0x1f6a215c6f508d6 0x275c3eb4b6195ea 0x62411f883516ff 0x19a40c6842b02da)) (q (w 0x2bdc5b9442b898a 0x217439d896901b2 0x1314334818d103a 0x10ae21586f508d6) (w 0xdfc16582c70cdd 0xfd400c8013003a 0x24ec29d87fb0f6e 0x2e3e37a846b098a))) (q (q (w 0x68c5ccc9e314a9 0x2dd436188bf0b8a 0x20ec06c8a56975f 0xca252bc66912d2) (w 0x188408081031662 0xa842808af5159a 0x992194c0e30cb2 0x276e0d1883b13b6)) (q (w 0x216a566c74b1625 0x19d421588c90652 0x34ac123881a8653 0x6143ee81890f7e) (w 0x213c4218837171e 0x1ad452a43298652 0xfc39982f88857 0x1de42b087670992))))) (q (q (q (q (w 0x199c2a185a9031a 0x20942158901114a 0x22bc41f88a30d4e 0x1de20c6c0e30652) (w 0x63442b442b8cce 0x2faa0c6c0e30652 0x174417685af1892 0x95c55146b58cd2)) (q (w 0x104c2164b1384ca 0x183a598c669097a 0x25dc36082010782 0x4942f984e11aba) (w 0x1a043ff869914ea 0xb3c637881c8d83 0x1a9c25e8b311216 0x1b044974b318d9e))) (q (q (w 0x4946ae82ab0bb2 0x19a407184391662 0x1a0442f8b470a2e 0x2ec61e2832c9663) (w 0x6644f985910b5a 0x1b025dec017032a 0x16a42a846c1897a 0x18a450b45518ba2)) (q (w 0x1b040a84a178806 0x18b43ad8a5503d6 0x19a421c86a711ce 0x13bc5a387ff0a2e) (w 0x7d430b4151903a 0xb6c6ae85571656 0x20ec315825705a6 0x154442e8a550346)))) (q (q (q (w 0x24740a8885f0a82 0x214433480e30d4e 0x19d440e873b09de 0x17cc0a141518cb2) (w 0x1b1c2ec84bd14ea 0x1a643348151125e 0x323a0a8cb470ffe 0xa1c32742d384ba)) (q (w 0x1c3c47985450526 0x150409284bd0826 0x183a143c6990cd2 0xa1a30bc5d90402) (w 0x12f42fa86c70df6 0x1a6433481251386 0xa1e1e08616824b 0x2302360c69b16e9))) (q (q (w 0x210c41488bf0e2a 0x295c3228bae8df7 0x2ec5b74baf8cd2 0x295c52a86450c56) (w 0x2ee0d184c50cd2 0x2ec4074a578b46 0x3640524bd18e56 0x183a052c669086a)) (q (w 0xff61f583fd0796 0x2f8634083650249 0x10e44798be5901a 0x50c143897697ef) (w 0xa4a143c5f30d02 0x20d460f82890eb6 0x1eda5ffc413098a 0x234c2838c9108d6))))))))) (q (q (q (q (q (q (q (q (w 0x293c2628bff0176 0x302e2838bc497ff 0x1aec5ff872d13fa 0x295c0504bff8bb2) (w 0x16c44f24a5795c6 0x17cc234867d0dd2 0x19a452688870a1a 0x20d24f2c3eb098a)) (q (w 0x30ee469872d0176 0x175c5ff8a5713ca 0x30ea35dca4f0d76 0x279652784c511ee) (w 0x279435d8bd10ff1 0x198c05d46bb949e 0x27961438b068cc7 0x295e406866917ca))) (q (q (w 0x2c1e25e84cf199d 0xa4c2098289183d 0x2d1c49a88f30172 0x19a44278b8f030a) (w 0x18a438e4bd1898a 0xb2c3374be591ce 0x307c4e88b0c8cdf 0x19a426289350826)) (q (w 0x1e1c6104b0d88d6 0x11ac3fd8531030a 0xdfc16547878a1a 0xd942838a4097ff) (w 0x2dbc2eb820f04e2 0x2ad434c88090d8e 0x15c2107c681110e 0x8141b245718a1a)))) (q (q (q (w 0x88c55c8c7696df 0x1bf448c898711ce 0x18b406680291546 0x356a066ca5504ca) (w 0x17142f1892f0e86 0x15b455b89190b62 0x207442a885d0346 0x144c4f283648e87)) (q (w 0x2f142a081510f6e 0x216c3ff874310be 0x144e34c86690872 0x178c1e882050285) (w 0x20a44118919172e 0x2adc1c580cc8e87 0x68c3038c6f1786 0x14fc33a86cf01c6))) (q (q (w 0x3343fc8742819b 0xd824f2c56d1712 0x2e5c5ab836507a2 0x22fc21c812509de) (w 0x279444a8681101e 0xd86289856d0b62 0x24ba4f2ca551059 0x104c2e28049050e)) (q (w 0x94c3158c8f0aae 0x20b440889e50346 0x2d1c33485451712 0x2cfc41449e58cb2) (w 0x17b433e86cf177a 0x2ae621c8699178a 0xa458c81a50e05 0x994316825504ae))))) (q (q (q (q (w 0x68c5548a551076 0x2cfe32c86750b46 0xa5c58282b31572 0x27945e2854109c6) (w 0x279628983610d32 0x2a2c3bd817d0fd9 0x279445f880f1196 0x20dc1b0c51306c2)) (q (w 0x8e405b89f48a27 0x17143af82bb038e 0x14841e8848f11ee 0x19542778177172e) (w 0x1d0c05bc5950cea 0x1d0c05b87f88e87 0xd84421856d0b62 0x150442340b78a26))) (q (q (w 0x2dc0bb82b5052e 0x211428983611086 0x18b452a40b786c2 0x207442a836191ce) (w 0x2caa289c439193e 0x1d0e4b480db01c2 0x2c723bdc1711586 0x2e342e281011532)) (q (w 0x191c50b86c3034a 0x134c58080f712d2 0x38c42f877b0fbe 0x10e464f8b050cd2) (w 0x219c2d181a31552 0x207442a86750cb2 0x8a452a45138a26 0xb6c114c4f706d6)))) (q (q (q (w 0x31bc30383610716 0x6341d488c10df6 0x224c5d78b071192 0x21d446188290e52) (w 0x217432c80b70a26 0x171442586088a27 0x68c48c8ab70bc6 0x28ba323c835113e)) (q (w 0x1bee41188e70c4a 0x25d44ac8abb1529 0x2adc1508177172e 0x14fc2ca86fb0346) (w 0x1dee33a8bc709da 0x5f4425cb3f0575 0x16c43bd864693cb 0x1642323c6a70ada))) (q (q (w 0x2e5c17f83351606 0x17c421c8c9f087e 0x134c5808a17133e 0x279434287f701ee) (w 0x1cb446d889f0346 0x19a441a888b1032 0x17c632386750cb2 0x2e5c4ba89590b79)) (q (w 0x13b456382a102ee 0x2dc65d85f08b7b 0x2cfc15945f18a26 0x23041b089190da6) (w 0x20a444988c9031a 0x144c05b85f110ea 0x13b456485bc8be3 0x225441588d30b7b)))))) (q (q (q (q (q (w 0x144c2f888bf10f2 0x20dc289c0b70cea 0xf6425285268be3 0x191e3b88d48894b) (w 0x239c184477b89ce 0x213a4fac40b0d22 0x19d440d88390b7a 0x20f405b85130be2)) (q (w 0x1c450740b78a26 0x144c05b88428b7b 0x47c20a8b84816f 0x17145cc45138862) (w 0xe422f8c1a311ee 0x217c2d685410bda 0x17c4247851d07a2 0x33632a85a3019a))) (q (q (w 0x6940648aa31075 0x25a406c8a17171a 0x38c65c8521091e 0x19d432a85a30cd2) (w 0x33443343918346 0x2dc40e883709de 0x11b467c8512819b 0x144c67c87e28a27)) (q (w 0x5c43ef84d301ee 0xe443ff816d0cd2 0x207441b84ed0666 0x216c42e80b7019a) (w 0xaac3c28520819b 0x10e4092817709de 0x1a0434c87f90cd2 0x5dc1c845f1906a)))) (q (q (q (w 0x2dc19985f109de 0x1ff45f04391819a 0x213c362843911e6 0x2b521c8c0cd0722) (w 0x170462e45f18cea 0x33465d83908f0b 0x10e434081248723 0xe4415a8297101e)) (q (w 0x4960668177019a 0x139c15d82471539 0x149465c85f10f0a 0xccc07186a70a42) (w 0x5dc4158879119a 0xe4409288d309da 0x2c1a05bc0cd016e 0x49621c8bf714ae))) (q (q (w 0x210a1c8cbaf1085 0x22fc41488751096 0x1faa425c0b7019a 0x212c1c884d302de) (w 0x20a445f87290caa 0x274a05bc0cd016e 0x1a9c48540cd891e 0x2d7c1c8c54701c6)) (q (w 0x15440a88b308e53 0x5462e88669125e 0x134c0a881710fed 0x54641b87290722) (w 0x21544b68b0b0d91 0x2942a882ed10be 0x18ec2e8895f0cd2 0x1b6414b826d0c8a))))) (q (q (q (q (w 0x13b433a8b750d12 0x1f7a1c8c83702a2 0x1484269872982e2 0x5442768391091e) (w 0x54605b881d0e76 0xa5c07f81b51355 0x208c49f86c912da 0x10e448489cd105a)) (q (w 0x2cca1c8cb890d12 0x7264b688e70392 0x72239dc2390185 0x227c1838341193e) (w 0x32ec32c843911b6 0xb3c1768b890722 0x38c3538551014a 0x191438785470cd2))) (q (q (w 0x213a052c26d16ea 0x1c445ba41c98e1e 0x54436280a50392 0x49609280a5816e) (w 0x216a0a8c24d03e5 0x29409288c9145e 0x2de05b8b750d12 0x7263f58af510b5)) (q (w 0x49446480b709a6 0x5c43ee40a5814a 0x496236842c816f 0x9b616082c3087d) (w 0xd72160c1a11639 0x2e0a161c46d010a 0xbb409243918806 0x1dc44fa83e0824b)))) (q (q (q (w 0x32e45b685f10f02 0x90412382b50a4a 0x212e27686750576 0xaea484c46d17d5) (w 0x1bbc41a490b82de 0x33924afc517014a 0x11d45b681a713c6 0x195415d82b50432)) (q (w 0x2db41228a9c9357 0x26ac15d82b50b42 0x14942f887711036 0x13b42738ac91972) (w 0x20bc40f86a712be 0x257e40e817d1056 0x148429285f10f09 0x38c3538cb90f0b))) (q (q (w 0x273441a882f103e 0x10e428b80a50dde 0x257e4af881d02ee 0x14942f887430ee9) (w 0x19d427384ed1972 0x29240808b2a8e87 0x257c3a188369357 0x1a9c565885d10a2)) (q (w 0x1d0e28b80a510c2 0x25a441d80e105c1 0x168c0718743106e 0x17c43ba876112be) (w 0x214443084e70a4a 0x1a9c56584ed1972 0x5c428b80a510ba 0x1d0e41d883685c3))))))) (q (q (q (q (q (q (w 0x1d0a4e6c85d066a 0x273448e842f059e 0x3dc269885d01c6 0x317420589830fbe) (w 0x32e429085250be2 0x13b4430885101c6 0x257c2d186a71596 0x145c05282e110ba)) (q (w 0x12d64dd84b48e87 0x12d24ddc15319d9 0xcec69d49cd958a 0x26ec4e6851d07b2) (w 0x144c42a88e719c2 0x6944c1844301fe 0x5b441b81a3142e 0x1f7c26980f70e86))) (q (q (w 0x214433480e305c2 0x2b2c27688610ffe 0x257c2d186550d4e 0x19d428b80a510ba) (w 0x10c41c8851281ff 0x4dc13242e188da 0x2954589883a8723 0x17c429245138346)) (q (w 0x144f2884e8be3 0x2b242f8877a8e87 0x5f465c8ac70ef7 0x1bbc3a149bb8cea) (w 0x144dd8517014a 0x89a3a1c95f01fe 0x3fc07186a7096a 0x213a4ddc743000a)))) (q (q (q (w 0xcd65cb83351076 0x27360b6818316fd 0x3dc19a889f05c2 0x19a43fb881909a6) (w 0x102c21f86ef0b46 0x2944dd85c10cea 0x1d0c4af80ff0a2e 0x170656388e0866b)) (q (w 0xcd44ddc1771971 0x29437785c101fe 0xb8219ac6750a2e 0xf5c44f87d70306) (w 0x134c07b8b9707a6 0xb8633487f71032 0x1bbc17081770be1 0xcd43a18517014a))) (q (q (w 0xb8627780ff0cea 0xcd60be84ed0ef5 0x257a3a1c17d1095 0x21e446680ff066a) (w 0x145c05286ef11a6 0x1a9c3c2477b85c2 0x21e446680ff01c6 0x29437788d309da)) (q (w 0x5dc170877b0a2e 0x13b42f8477b81fe 0x13b44dd877a8f0b 0x145c05286ef11a6) (w 0x1c6207fc2e101fe 0x18b420686fd165a 0x239c36481b90096 0x1832025c65912da))))) (q (q (q (q (w 0x15443b38d290bc6 0xb862e885a90a86 0x16bc67c8bd30859 0x12c42a891d05da) (w 0x38c41b82e110be 0x214407f86750cd2 0x1a9c56584ed10c2 0x139c3ba8517014a)) (q (w 0x17c44308851103a 0x14941e88521091e 0x2943538acb09da 0x247435a477b8a2e) (w 0x93428f487990aa 0x16a43bc860d0416 0xf7447387c110be 0x102c69385e310f2))) (q (q (w 0x1dec3ef8c5d01ee 0x3fc2e8866901c6 0x17c443087ff10a2 0x14941e88521091e) (w 0x2943538acb09da 0x8942f4424d8a2e 0x1894478851f8daa 0x110c02689848be3)) (q (w 0x3dc217404d887e 0x9342778cb88887 0x2154616885e849b 0x16742d386690ba2) (w 0x207412685930ef7 0x9a441b424d81fe 0x1864316851d026e 0x17c402588368c33)))) (q (q (q (w 0xf4c3b887750f52 0x19d4205861907b2 0x12e5658861000a 0x186628e8391106d) (w 0xcec0e881b50ad5 0x16a43bc819b0c32 0x12c60488e710be 0x248a025cacb0cea)) (q (w 0x323403783070876 0x189436a8225068a 0x100c21a82cf11e2 0x17c40a986c88677) (w 0xcec1ec87710f52 0x23c421a82cf19ae 0x1433a84030816 0xb8430185868677))) (q (q (w 0x16a43538acb0d0a 0x239c17f885f0a86 0x134c07b833b1812 0x2b2c2e8804b0fbe) (w 0x29433a86690d4e 0x207412680ff0a2e 0x274a025c4ef10c2 0x3dc41b87df0722)) (q (w 0xbb46b286b50336 0x2b2c2768855123a 0x145c05280e30d4e 0x12e025824d01fe) (w 0xbb423684d30885 0x2072126c89f0fee 0x3fc02585930ef6 0x15dc0dc840e8097)))))) (q (q (q (q (q (w 0x239c183896d0c52 0x34ac67786da85c3 0xcee41a86fb0542 0x236c68a819b0ef1) (w 0xcec19a82e100de 0x1cfc3d489ab0002 0x17042e887710eea 0x123c24a83d30e1e)) (q (w 0x19d42778227172e 0x3fc33484a5000a 0x125429042e18096 0x1bbc44f433b89ca) (w 0x13bc44c8cb9066a 0x145c05282e11046 0x2f4a170c04b000a 0x123c67c81250b5e))) (q (q (w 0x21ca19ac2ed0a42 0x10d615d82b10476 0xb8421dc4ef0669 0x292170c0ff0cd2) (w 0x1d3a2b5c5170dde 0x60c2d48149012a 0x1f5c46d855101ee 0x19a451787f71032)) (q (w 0x102c23b88e70ba2 0x1a9c1ee83d318ba 0xb8400280ff01c6 0x123c33a85c11972) (w 0x11de292804b0a42 0x11dc411884b0499 0x1407f86750b82 0x13bc025856b05c2)))) (q (q (q (w 0xb8607f86690876 0xb8221dc2ed19ed 0x20d2170c04b02ee 0x145c05286ef16c2) (w 0x1d0c44f44778096 0x15ae2d380051132 0xcd607f86690669 0x12c19a856b0fc9)) (q (w 0x169c28b80a50dde 0x1f9219ac2e108ee 0xcd40be87ef185a 0x19a423b859d0b4e) (w 0x174417085930096 0x1c445f6433581fe 0x20d42e886690aa2 0x145c05286ef0096))) (q (q (w 0x134c07b843b1712 0x11de07f82e1066a 0x2fb40fa86890611 0x19a43c285511a42) (w 0x17442c9804b0cea 0x10ec5c485430ada 0x169c12684d301ee 0x29437782e108ee)) (q (w 0x3fc19a81350a2e 0x12e277804b02ee 0x235207fc2a50db5 0x2352126c8e10a82) (w 0x2d52170c5b71232 0x261c184c7570446 0x268a170c2e11232 0x174438786ef091e))))) (q (q (q (q (w 0xcfc01182e4866b 0xcd442744778686 0x11dc3b08cea8ad7 0xe641ca85608be3) (w 0x236c2cd889e872b 0x211c2cd883c8733 0x207405d885c8c33 0x8a205dca4f106e)) (q (w 0x224c1b082db09fa 0xe2c30388c310ea 0x31bc32c81a30ebe 0xd8623684428453) (w 0xe2c11483330a25 0x68c63786070ebe 0x8a632c804b01c6 0x110e517850116cd))) (q (q (w 0x2940fe8aaf1126 0x245435a46fb8096 0x35940cd826501b2 0x22fc37d833305da) (w 0x20a407188430452 0x280c02580a5155e 0x10da114c04b1182 0x2ec21bc5d1022e)) (q (w 0x1bd4262846b171e 0x244a35acb890452 0x206c5b088350d76 0x61437a84c50cd2) (w 0x1f3a388cb8f0df7 0x198e4eb87bf0cc6 0x2e3c0c4816d0e22 0x13142358b8f086e)))) (q (q (q (w 0x2e2411486b50dea 0x8a44fe80ba886f 0xbb42d789a48177 0xfec05d86b58ba2) (w 0x8a437a843708d2 0x1bec62f40bb8872 0x198a37dc4c50dea 0x317c37d816d0312)) (q (w 0x27f405d84c50dea 0x10dc23483fb0d6a 0x2ee21c82290dea 0xacc0a981590d91) (w 0x62429942298576 0x198e07c8bd2886f 0x2dca35ac05704f5 0x11ac3c38b0d15de))) (q (q (w 0x131433489350de2 0x19ba37dc6d10bbe 0x3e400c8aef06fe 0x1bec3c38b0d01e2) (w 0x19a449a86f108d6 0x1b442ef85dd098a 0x19be311871c8bbf 0x161c2c480630659)) (q (w 0x12c55680a48da3 0x294367818c814b 0x2f42052c0bb0096 0x24d437886cf0d76) (w 0x2942b884c50cd2 0x2ec02583290176 0x1aee14f82b28ae3 0xca2064c0c91639)))))))) (q (q (q (q (q (q (w 0x15c405d804b0bbe 0x1b4016404b814a 0x6a416d80e10116 0x2ee086891e814b) (w 0xca6285846308a1 0x23742b8c92b1091 0x9362dd85b5049a 0x22622efc2730719)) (q (w 0x17b4431882f0b4e 0x177c38688cc8df7 0x23542dc85b5049a 0x1964126c82f11c2) (w 0x235446686fb1092 0x9322efc8b711c2 0x20ba126c5df0caa 0x21222efc5df0b46))) (q (q (w 0x15da126c5df049a 0x167453845df8b3a 0x1c3624f89928df7 0x2aaa388c7151199) (w 0x2dd438847159836 0x138c0bb8521091e 0x237434c86ef0e2a 0xbfc5ed88c31256)) (q (w 0x21842ce86730aee 0x16ec2da882f1092 0x238412685b90b6e 0x5fc4eb424d916e) (w 0x218415086d68b73 0x1c462db85bb0ce2 0x11422f7c5ef1475 0x1c4412647158c6e)))) (q (q (q (w 0x1c463898424849b 0xdb41f985fb0415 0x1714495471383c2 0x357c24d8b1c8e87) (w 0x1bf600286fd0eea 0x198e21786630859 0x22723a7c10d04f5 0x231c45688d110f6)) (q (w 0x1e1e1c585cc8ef7 0x2d4c1d68629087d 0xa2409e812e8fdf 0xfec3db40d581aa) (w 0x1ede25c890e827b 0xcba3ffc63108a9 0x3540978453002a 0x18c461e40d58512))) (q (q (w 0x311a06ac0d50d8e 0x354341812f821a 0x14d40c2841712b6 0x1edc25c869b06ee) (w 0x212e0728a5881ab 0x1fa445982d71082 0x61423e80d51122 0x38c25c85350d36)) (q (w 0x290c45740d58f6e 0x1ede3188af51792 0x1edc1078af5115d 0x61409e87e710ae) (w 0x12e429885350d36 0x11ac42b40d581aa 0x614069413d81aa 0xaac27087b70fce))))) (q (q (q (q (w 0x11ac404868114b6 0x63422188a681a7 0x4f40698517115e 0x11ac23289151142) (w 0x35425c85170d36 0x65c0cc864e81a7 0x20fc0718840827b 0x12c0718794841f)) (q (w 0x1ede18c84508557 0x1b5a431c2d7157d 0x19c445e4879918a 0x142423187b691e3) (w 0x118c2848b688f6f 0xb1c23f8ae8921f 0x6400e80130092 0x1a1c0c7491f88c6))) (q (q (w 0x2c7c0718270831f 0x24d633f8c7a9247 0x256e1df8019065d 0x240a4afc3f50171) (w 0x141406a49038c62 0x1c563188714930b 0x20fa194c67f0651 0x29824d1c6570cb2)) (q (w 0x251436149a58c76 0x1ada4a2c9a51206 0x145230ac6b30c2a 0x122622984570912) (w 0x17de2fb83250a35 0x1bcc53c8bb10dd1 0x19fc28588de8d67 0x1efc042883c91bf)))) (q (q (q (w 0x29e4031838c9377 0x274e261842c80c7 0x19143448b6b08a9 0x43c06b49e38c76) (w 0x14ca4f2c41904be 0xacc24781cb1906 0x1b5c3d349f58d62 0x2162501c5e30bda)) (q (w 0x13dc4734a0f8006 0x1d0c2b24a178816 0x994134819b0c4e 0x290e10c89409477) (w 0x2926071804b1145 0x99252bc65304cd 0x49406c864900be 0x1abc24785c50876))) (q (q (w 0x17e176866b0d62 0xc7c0ca81990b19 0x2e22c6c80b0d06 0x83a530c5110a1e) (w 0x1e52107c8410096 0x188c2718ba510fa 0x27cc3388a030db6 0xa5c16685890bc6)) (q (w 0x65c0ca86850e9e 0x29c625d837e9407 0x28960cc81951449 0x280a215c5d10855) (w 0x4400d86590346 0x1dcc39587fd002e 0xaac3d6842b0f1e 0x5c008801b0326)))))) (q (q (q (q (w 0x1044334813c8e57 0x205c3958792827b 0x1cae00b801b0022 0x65c501c2970e9d) (w 0x2a660ca86831517 0x27ca538c4cb14e1 0x1a0c2c485e3126e 0x2a8e54c81950332)) (q (w 0x1caa554c9370ae9 0x10a395c8111546 0x1a140cc8195002e 0x27c2021c8110e56) (w 0x111434486ed052e 0x19d44d889931812 0x164417f82ab102e 0x5c00d87a70cfa))) (q (q (w 0x6540cc88110022 0x102c2398c08888b 0x1ce1c480728e57 0x200c3b88b190ff1) (w 0x2cfc3fe49f19026 0x200c15985750ee6 0x2a8e008801b002e 0xaec0ac81530881)) (q (w 0x1cc551829913e2 0xbfc1e284450e56 0x6543d3867d0b22 0x6c00b88110332) (w 0x27841d485930022 0xaac40b80430f26 0x5c008801b0f2e 0xcb4342859082b3)))) (q (q (w 0x6640ca880b02b2 0x21f20acc0171022 0x1e5450a844589c6 0x2a8e00b801b0022) (w 0x205c09e810d13c5 0x443ca84611546 0x21f2551c0170036 0x310c4068aad8a16)) (q (w 0x1e543cb8aa30f4e 0x280c00b801b0022 0x2a2a501c195032e 0x2a644084a8b832a) (w 0xab43a74a9982b2 0x7a40ca81970d9e 0x564408868303de 0x1547)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,67),(4,1135026966690889852),(5,139103322054813),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(21,382835107867820037),(26,9408965508355497230498),(30,69827377922156),(33,127556771930214),(34,1324114368627269641),(36,1035947774888738918),(37,16980287575),(38,19608263125813677294180403933310713928),(45,11073396756),(47,69218862391205173287354421),(48,9076798002144061571207),(49,140203236565127),(50,609136323133350497794323972231),(57,468425493705203782),(58,68726725189661),(59,9371648620262064889941),(64,63775634268196),(70,586853704731496090487578239174),(71,68010047270111171421732997),(72,936835043887792261),(76,544759511306622050728527675525),(77,108313439240333),(80,119860593524776),(82,3726571094801131905029),(86,262470492369517729969126883367),(87,35737148137504),(88,9408974512256620175567),(89,76473007712841929865994260),(91,85768416952353),(92,119860593524788),(93,127008023134409),(94,990861195576377396),(100,3099179117818564100100),(101,8301940144665397461127),(102,121502545199133),(105,9445872500154973249620),(106,9445872500154973249752),(113,16979255381),(117,14315051718961883398148),(125,8117540287063193264261),(126,116558702747783),(127,69826371108911),(144,262466865186185465618499870747),(145,17047216301),(146,9003042553245503996105),(149,8080475631340185878675),(150,9039904516195933970589),(151,1108007568822436055),(157,1108012517094449353),(158,9335178536458236108963),(161,9445881522748464136354),(165,9408852909568586088608),(166,36875705900513246224834593),(168,837766849014022289),(172,1071974372481458278),(173,1153045214564786336),(175,8781713156154913759408),(176,17614360247763850483992877236247306267),(177,1351821),(178,262470492295739760873408970758),(189,436899746758762513),(192,69827377356839),(197,15089819494550180372486),(198,1144053409075953751),(199,118761685926086),(200,727944410248868925175312482327),(210,35667148993257142550298631),(213,10773348923201055662084),(214,141304223498292),(215,11544076420),(216,15302172813),(217,15302172804),(219,531472590289051655),(222,1324083581899038726),(223,633902378433319108630298624204),(226,572024229798355023),(228,123155772334176),(235,563013731270172708),(237,1134990129024237692),(238,9076843046387410583687),(239,1769972931565568044),(243,436884902143926289),(245,12685009052),(246,563005484866117705),(248,3726625148993387438100),(249,102266259734690),(254,141304223498304),(258,1153052362061512877),(261,1071984268623061157),(263,16980295732),(265,76471494859125663271723153),(266,1139514620446482479),(269,1315893708569132548068715563213403113769811972),(272,77380587570808034231074973),(275,53332488675393),(276,463918595274448944),(281,13825794191),(282,633902378470230605124483653782),(286,1139532215585316928),(287,10805567553),(293,123151678365748),(294,876630),(300,77078356129417375983075356),(301,1751951388109856789),(306,3557064724),(310,64877494984771),(311,40878426359450087458638502489129926804),(312,981901280825409620),(316,1148544913472413897),(318,1139541010336301218),(319,1099008066954502340),(320,1153061709118496958),(323,9445881522746383900834),(327,1139514621251829917),(339,9335097462319832662148),(341,1139490979067232343),(344,292763115857379348),(350,69823657410009289765077124),(352,207989946379853442644585889798),(353,8560248631284561641617),(354,468412297619251205),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(361,9408979022453182972091),(364,9445746396616224669841),(368,38217860717472568246997265673957744706),(369,1139518464710180916),(370,11953940565911115702276),(380,954875284611965060),(381,1026932878649892996),(382,1026937276964839556),(384,9335065932173967360145),(388,311994441502525245713119985703),(391,32947139744644019507281964),(392,35062686155517870314504269),(393,12027664488512367419431),(394,2150158270771006118245676999884844),(395,12027736550504854511622),(398,65289669037080275546341511),(403,47834460635158),(404,9408852905719624179910),(406,963883583378350214),(407,1035941177416278150),(408,1035945575865442438),(410,77078356097894921062064160),(412,77380550686333686760734924),(413,436899197472735261),(419,77380587552798587014054061),(427,628933389016735290321900470288),(432,990909029500354717),(434,140200551743650),(435,1148541615004549172),(436,3837314620635906121735),(437,15053020595190753755202),(439,923326993851793540),(441,2150098845719447346883892655210500),(442,932334193106534532),(444,53332018634781),(445,986377388634980484),(446,4353900032388126728239),(447,119860593524899),(454,140203236565158),(456,418863904819781661),(458,9003056068993060839629),(460,1144040762612105321),(475,522477483715870765),(477,38387453479846891496267846),(478,1031445275377049801),(495,1008892638194090080),(510,633901773380081959710890524832),(519,1648386740299874350),(532,50583239688212),(533,139103724937380),(535,990910679573102740),(538,2353021977261596608880445774528518),(539,8302034753247350751377),(541,1031445275242733716),(542,1148555359436939486),(544,51682885550102),(545,572013783363952705),(546,14430150751),(547,1153060608667254972),(553,999917878962077846),(556,1013428127551529110),(570,4575283464424686755886),(571,802216581217963559589350285382),(572,123705863176220),(573,20273120547288234065272001951097569324),(574,1139548160047980764),(575,65894390187793823386845316),(579,74357940935342691024781490),(580,628947897159993720095716720790),(582,981899631423725620),(594,436891499951816733),(597,141302344679488),(600,2150173130585465956269840052797468),(601,1031448024156020871),(602,2515281262251981731506388558430236),(621,1135030266232471708),(624,633901773896676362166604251298),(627,572010485097168925),(636,172884213794315999365151217887529065201710),(639,123705862881296),(649,257522056647699684106539704326),(653,9408911461862038323398),(655,906210496653208160525018054719),(672,140204712976574),(674,15436906723),(676,572024230804725807),(678,981897982156251301),(680,1139544861647347901),(685,1013431426018943123),(686,4949484888639168088682494141178004),(690,1062977070777794724),(693,626467786025116360233789587488),(695,35667407328750516205969490),(696,68727664902251),(697,125907840344228),(698,89618654216292),(704,1076488417469587590),(709,1026935627428962436),(710,1044962120633180246),(711,572025879535558743),(729,262472305868950137102397882384),(732,53330676359185),(734,3837251565841264443409),(735,119989023840511190087385094),(736,139645896450142),(737,1139534415615606836),(741,65289669037080275546398856),(742,1639370194458083372),(743,1639378441399271468),(751,4353927053985891008553),(752,1135037413527748780),(756,1648378493358686254),(757,9408852905719019782279),(759,9076843046387611984070),(760,1182081069604079713180101155827970467391127618),(763,9408884439714182652111),(764,1148545463832322223),(765,1144045712428351662),(767,4990047236500343923826758267846721),(771,463926292795170823),(778,8389492828),(779,9445872507300859060397),(780,126457259827252),(781,139104663273524),(783,9408812373322977894598),(784,69825297104947),(800,1153061709118554334),(803,2150158270771006118245676664299552),(817,73753035317187856333185220),(823,4538394495273078022217),(842,563003285574426644),(843,468400752277233669),(848,1148555905367113890),(849,9076897086833690337467),(850,1144052860663316666),(853,309520677154868823049275588645),(857,5172603778213791504075572200849542),(858,9076653866060902113415),(861,69823350833199),(864,1153060608197492955),(866,121502545141825),(868,463922444504735766),(870,1153061708313116883),(872,609138438975003871660595593416),(877,69826371108926),(878,9445746396616225038496),(884,1153061708313116862),(885,139648111247486),(891,1751936540138848260),(892,436900846605959197),(893,495452590436827177),(894,2535563671855190644012429787316228),(895,563000536660877332),(896,1751958533056086060),(897,1823994134176776196),(898,1842008532686258180),(899,3984965149814021595204),(900,9371648620261259255829),(901,3837359656632179826705),(902,68727664812117),(903,140204712960220),(904,522468140014542868),(905,76775349870719781553152165),(906,1103503968993730758),(907,9445881522749001294014),(908,287234128083636945251157049350),(910,4058752127208774099017),(911,1148557009107083426),(912,3318037),(913,12684927108),(915,3318043),(916,85768417050657),(917,51133398310982),(918,139653278580841),(919,15301681204),(920,3252517),(921,1139536614907257008),(922,981897982156275784),(923,3350821),(924,77380587539269637263237140),(925,7674566190327676338225),(926,3252519),(928,1139534415615606848),(929,130300517498933),(930,76473561146694288360972489),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(935,1108003718585270438),(937,3350833),(938,14352044320389790793794),(939,14499618272979467206722),(940,14794766178158820032578),(941,1148557005885292701),(942,8560257638483816398993),(943,4280131070491999150116),(944,3252549),(945,3318085),(947,9003074085041039229105),(949,3252551),(950,531488534885449778),(951,69826371108929),(952,14942340130748496445506),(953,80273342496808),(954,14610298737421724516418),(955,69826907979835),(956,1099008066954502308),(957,76167344708611022822998088),(958,2576128490155799620174094575067180),(960,3318097),(961,2150158270771006118239079124811820),(962,572010484829118496),(963,1639370194458026028),(964,522446697188925481),(965,3837251556495415623687),(966,108313439338637),(967,1026900988382969956),(968,29140078370836),(969,900800198816596040),(970,954843394345042004),(971,80273342496832),(973,1134987379439861884),(979,1143994578694602878),(982,963850593599782998),(983,1035908187637710950),(984,1008886589873487968),(985,80273342496820),(986,657604719426961424),(987,9076811512392852299977),(989,1144032512986611838),(993,1040455223679312073),(994,3984965149811403989012),(1001,414377899861377029),(1008,1040449725718405270),(1009,10134519872),(1015,35667149065317488052002886),(1016,1148538315932745878),(1017,1031448573777617060),(1021,9445746396616225054880),(1023,9039904513996642467990),(1024,6510092336),(1026,567041827846159105533728432178),(1034,3800484189480675614761),(1040,4280113054991763546148),(1048,35062686146501874832449572),(1053,468429891147571241),(1061,46733808017437),(1065,127008694149255),(1073,35062833733975160203681865),(1076,9224471042172615540923),(1077,125357748199465),(1079,2353021977261153855499127815716868),(1081,2353021977261153855499129225117702),(1083,8449581680390435315848),(1084,38387748699819012279222310),(1085,1031448024021803144),(1086,14899929301),(1087,125909182521477),(1088,13221855397),(1089,572022031244599355),(1090,108312768209028),(1091,1148557009711014095),(1092,9445804950009323200717),(1094,140202833797265),(1101,3837377677628094717993),(1109,69827377872990),(1116,69827377856604),(1122,4538430527368699109414),(1127,127558852821167),(1131,563013732344258651),(1135,1148557008301646014),(1137,68727664771125),(1139,463922444504809545),(1140,463924093772251215),(1141,572025880072405054),(1142,1918587496001439842308),(1143,68726255427661),(1144,139652338999382),(1145,9445881522747256512685),(1146,66498963579883003948712076),(1147,9445881522748330311893),(1148,454892702778163205),(1149,9408839395470833500310),(1150,69827377922140),(1151,130300450209844),(1152,1067469668241670228),(1153,1153060609405583580),(1154,4353927054535982620742),(1155,119302649348148),(1156,1031441426750709908),(1157,4362469405),(1158,13540387581146570522690),(1159,9445746393866841956512),(1160,119303454752808),(1161,1148557009576755388),(1162,119303454752840),(1163,119303454769224),(1164,495452590638293065),(1165,9335151505515361149124),(1166,119302649348160),(1167,557138912068617926376649146470),(1168,572025880072536158),(1169,9335034403677772824780),(1170,7933005284632488460420),(1171,9003056068993060733060),(1172,1139528917520589001),(1173,68727664902197),(1174,68726725247029),(1175,9445881522748867313852),(1176,68725986992196),(1177,9335097462319832735908),(1178,9408979019154581078231),(1179,69827377872958),(1180,8117540287063462060180),(1181,1153045214430568608),(1182,563000534513369133),(1183,69827176415294),(1184,262470492037476332793191841836),(1185,563017029335531597),(1186,633901773380059439514267467926),(1187,47834460618772),(1188,8523358240),(1189,81919253839900),(1190,70125667499474967975755911),(1191,609131789255712075312540549152),(1192,1153060606586618013),(1193,414377898519330836),(1194,88521222914112),(1195,8302007697010540576904),(1196,572022030372397118),(1197,8486484173537817460935),(1198,522464290582978580),(1199,1013429776953229364),(1200,9224371956933029240979),(1201,8560320698775009566884),(1202,572025878662783005),(1203,563017030140600349),(1204,55528894308372),(1205,7969952819276588228756),(1206,3837386689776091471910),(1207,274854729019115366590001463342),(1208,68725181423645),(1209,69823350833184),(1210,69825498456112),(1211,9445881522749001547998),(1212,68727262249019),(1213,2150190453584585897409895756611588),(1214,9002970490152766119957),(1215,262473514794756239832910438404),(1216,4538421519069932724260),(1217,572010484829143110),(1218,9445872500154771898583),(1219,463926292795432998),(1220,69825498578976),(1221,17614238560735380151456110419145769004),(1222,4362469393),(1223,3837377660034230853670),(1224,97315302678593),(1225,8389607516),(1226,42041825443638678169279933591151755396),(1227,38387269052944049075036225),(1228,454910297112125460),(1229,4686036009552672604239),(1230,8412616064271777267732),(1231,77380587606836831250038941),(1232,454914145604223049),(1233,1736821),(1234,1130522268155822230),(1235,1026930671908069428),(1236,77380587633871627314897093),(1237,119990241451739539671891972),(1238,67627750170644),(1239,563009334029361220),(1240,8389361747),(1241,68725651447876),(1242,382843355278901268),(1243,1013429776953188485),(1244,887272903971323924),(1245,75321378766864),(1246,4280081520999218651204),(1247,63775634268180),(1248,122602056810528),(1249,9445881522749001547966),(1250,62870636653085369849487502),(1251,68727262117939),(1252,126459139350633),(1253,7674624745369370738828),(1254,9371671155304577900585),(1255,138551150084251),(1256,1139529467276443805),(1257,73752777004220180550230212),(1258,7969714098256210960517),(1259,35736879628305),(1260,554007631661555782),(1261,66498890031568349148127273),(1262,68010194893611054185111712),(1263,572024230804963393),(1264,69827377684545),(1265,9261238420729274294334),(1266,118207835963539),(1267,9445881510651621875888),(1268,1144000075715485717),(1269,9076811514592278274246),(1270,118761685827731),(1271,73752924596188818204934349),(1272,49267047914551963327873073),(1273,127558852305022),(1274,168385269364436265382853444102923772457874019792003111),(1275,572025879938113565),(1276,69827377668125),(1277,314470321470415540720478142508),(1278,15436906601),(1279,1071984270167023791),(1280,77380587521266241387438240),(1281,135254359957588),(1282,9445746397715736682656),(1283,9445746394417134690464),(1284,68725987065885),(1285,8818075149170713051206),(1286,8523849820),(1287,117654724190272),(1288,14832099453),(1289,8707854109071897624645),(1290,69827377741886),(1291,572013783632502857),(1292,9076843046387409870919),(1293,15302459497),(1294,126457259827241),(1295,16913170549),(1296,1153060609606852796),(1297,463918595878494230),(1298,1071983719337214115),(1299,896281203543040082),(1300,9408852906269715513494),(1301,1040457422433992870),(1302,139653412798569),(1303,69827176357953),(1304,9408852906269715611798),(1305,8301827554674377588872),(1306,56631627399206),(1307,8523409190730717511816),(1308,1139534415213011092),(1309,70126147029208505334013972),(1310,73752444949314401467441285),(1311,157908300264026684373581145366796356141092),(1312,77380661402821425928437922),(1313,2150158270771006118244577152737324),(1314,9261364533069014925476),(1315,1035937871297044532),(1316,139103254085719),(1317,14942340133497879494722),(1318,1148541614803321039),(1319,1867893),(1320,10134519848),(1321,10134519860),(1322,55528894382121),(1323,68723033915428),(1324,46733808017428),(1325,9445881522749001416894),(1326,752191854459879465),(1327,69825498677280),(1328,1148540514956050484),(1329,53332488708128),(1330,1139532216055480360),(1331,53332421550112),(1332,522470889196527684),(1333,572010485097603104),(1334,8117540287062857785477),(1335,9445881522747390746814),(1336,1013431426018992285),(1337,238717721037144073),(1338,119860593524800),(1339,1144034165945630846),(1340,140203236565190),(1341,69826908004411),(1342,16912384107),(1343,53331616145440),(1344,1103499020117516429),(1345,68727262240860),(1346,4362461201),(1347,68727262117947),(1348,572024230804594735),(1349,135254359957567),(1350,572022030170726447),(1351,752705931634138946563052240912),(1352,17614238548355979832402798062946484240),(1353,37480722203628425615786028),(1354,37480722203630075017445425),(1355,4021858607171692167176),(1356,1071966673416536127),(1357,108307734503444),(1358,262470492148165809933201719312),(1359,1040453574143418569),(1360,571992889958408224),(1361,1071966673416740966),(1362,9076798001594171465878),(1363,1148557009711120606),(1364,6014201578462720589886),(1365,1148557008100319422),(1366,140202833797333),(1368,727940178934488086356751859717),(1369,4353900032388327940143),(1370,9335065932723455115348),(1371,59380540940324),(1373,35667149065323536439697440),(1374,9445881511203122577584),(1375,4280131071041889673284),(1376,1040457422299799716),(1380,69825297129531),(1381,141295700901952),(1382,33551602663459632861003820),(1383,860289795288826018),(1384,1148544913740849353),(1385,9003002018100078477460),(1387,563007134804353069),(1388,69823350923296),(1389,1148555359436914878),(1390,108312969494662),(1391,4362559520),(1392,20605386951702276787986697789051879460),(1393,1026940575633997924),(1394,563013731270139949),(1395,5172623582532897679568863211782182),(1396,8523409190730717511876),(1397,60480052568102),(1398,896273505350877192),(1399,1031444175731146949),(1400,609120302061871577360593395720),(1401,972895731106521223),(1402,8523358237),(1403,887266307975061545),(1404,468429892288651341),(1405,9408947493956987895931),(1406,9445881522746249461917),(1407,9445804952206936744081),(1412,1139532216055480372),(1415,68725181653069),(1416,269902968788186869195566759980),(1418,1153049061915754605),(1419,8389353557),(1420,14905446628855839596585),(1421,564563529583925776382690467982),(1422,3099179116718851145732),(1423,981902380337037398),(1424,21103644601263457654040081686669410348),(1425,9408879931166014644374),(1426,9408947493957323702462),(1427,436895898468458528),(1428,113261375807631),(1431,563003286043754525),(1434,77078245480477032680317118),(1435,1139534415213011140),(1436,126457193283751),(1437,8560262142083443769477),(1438,999917878962102407),(1440,12818325536),(1441,1148538315999994054),(1442,66498484090639526938181777),(1443,1153061709319676109),(1444,3837359659931050475552),(1445,35667149065325183559393312),(1446,4612154448320548937801),(1447,1144037465621381325),(1448,32946918275626545650696196),(1449,4353900032388126875727),(1451,53332622778385),(1452,123709958054086),(1453,9408947490108965724358),(1454,126459138875433),(1457,515044718053547161499015979150),(1458,436900846606229533),(1463,77380661366798127675728034),(1464,1004367593928802374),(1466,1153060609606852828),(1467,3837377677628094857224),(1468,563017029469773901),(1469,4990042282926429514369593045598345),(1470,9445777926760882086064),(1471,9371594577064388534304),(1472,1108007568621101266),(1474,7785431311700773118084),(1475,1035950523265114246),(1476,15436677225),(1477,139646366089256),(1479,139103322153120),(1480,53332488675408),(1481,69827377766485),(1482,86321663098920),(1483,53332153073729),(1485,572025878461734974),(1486,9076770979996407218326),(1487,1153052362329686097),(1488,37480722203628425615786021),(1489,168799330009764528013187258270646756999234),(1490,35062686146509021792247844),(1491,9445795942809799827632),(1492,972895731307823239),(1493,563003285842878496),(1494,4612208486566060204064),(1497,9003002018649834406021),(1498,8449631216137508806790),(1499,68725986992195),(1500,16912982191),(1501,9445746397716005183689),(1503,9408852909568585629841),(1504,9408884439714182586569),(1506,1153061709118496990),(1508,4362584093),(1509,8302025743298712903840),(1510,8117540287059636330629),(1511,69823350833169),(1513,1044961021792911492),(1514,8302034753247350694048),(1515,1153061707440578750),(1516,563003286044024861),(1517,140202833797318),(1518,46732801359901),(1519,1139536614907412668),(1521,8523368657784919343254),(1522,4058752127208505663561),(1523,567041827846181644974490099828),(1524,53332622876701),(1525,8449581680390569533588),(1527,9335065929974743187604),(1528,9076770979996205965462),(1529,9002984002601856114836),(1530,53332622934081),(1532,8302007727800557535380),(1533,999917878962151559),(1534,53330676531248),(1535,65894242622850078675615876),(1536,995359295028215876),(1537,139102651064477),(1538,69825498677277),(1539,1130525566757953671),(1540,51682885648454),(1541,9445881521098727366875),(1542,77380661308244735987212496),(1543,9003002018649833898131),(1544,35737349365777),(1545,9445804952206936891567),(1546,1013428677844263047),(1547,125908377215123),(1548,1148544913942175945),(1549,12818587713),(1550,67627750170660),(1553,7969930299079227113605),(1554,9076798003793396162695),(1555,1031442526463664276),(1556,127008023060627),(1557,7563957791726800871560),(1559,1031442526463713481),(1560,1062977070777794597),(1561,53330676416541),(1562,53330676531229),(1563,65289927291497307614773383),(1564,1107983376009314367),(1567,4612208489316181753924),(1568,968378385436033174),(1569,6510092350),(1570,8560262140434176311432),(1571,9076798003793396162710),(1573,123314344747336099095494722),(1574,8560302678878136598664),(1575,4021858626415561875526),(1579,311994441502525245713119985710),(1581,1031448023216472260),(1583,9445746396616023679136),(1584,954875284611965093),(1585,4362469423),(1586,1153060607593250989),(1587,1153045214564909201),(1589,69219305180665321144688788),(1590,1108004270019068111),(1591,463926291520200745),(1592,454910296507981865),(1593,3557179412),(1599,1139532208202579996),(1602,995412079304810661),(1606,332152148205239737023341769194789487059014),(1608,9445746397716005167305),(1615,139652338819167),(1616,1144031959606591520),(1618,85771571437601),(1619,9408852905719624155286),(1621,6375874583),(1622,999917878961578119),(1627,454907547729051716),(1628,53332622811168),(1629,8523620417),(1630,1144037465621504206),(1631,1144037465621504199),(1632,262463237744553761983627837444),(1633,35667149065323534828773383),(1634,144294679032498808326202026140991415001134),(1636,1026938368556441637),(1639,1008926177124515936),(1640,9445872507302469804233),(1644,122060287959187),(1645,9445872504003733618864),(1646,8744747577974843482260),(1647,8191327264454791561351),(1648,572004986935435337),(1651,7933005263191206428817),(1655,1648378493358686257),(1658,563003286044188737),(1660,120960574890117),(1661,35738288988177),(1664,3837377660034230853640),(1665,9076870068535266394247),(1666,66498963746517840032841861),(1668,53332488618001),(1669,21104030036379032638833938168294096940),(1671,69825498677328),(1672,563013732344225877),(1675,1013431426018943040),(1678,69827377741889),(1681,123151678365736),(1682,1071984270166999206),(1685,69823350833181),(1688,9408911464061128679632),(1689,2150190453584401461496005454520324),(1691,122604070346817),(1692,534850247008262334054359171206),(1694,8707908163813708046500),(1697,76775866181380616597323926),(1698,262474119626695511910847709250),(1700,14905446628855839531040),(1708,1139534415548457120),(1719,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203249ac50b1269 0x2ae649a8aaf9886 0x11940c28a710295 0x205c67a880d0a16) (w 0x2ae651283251572 0x6c55c8bc9003d 0x2a9a55cc0170022 0x2c3c4f84ac38d06)) (q (w 0x13cc54382b90a4e 0x27c624f817709d2 0x14cc1fb812f06fd 0x5cc3ec87b514e2) (w 0x119415a816d02de 0x2b0c40b89f1101a 0x2a8c3d38ab909c6 0xc9450186571532))) (q (q (w 0x1e5c0ac8683144a 0x6c00b80111022 0x2d64271876e825f 0x203427a86da82b3) (w 0x10c2c0881902b2 0x6c3cb812f0bc6 0x15fc54580170022 0x17b409780431022)) (q (w 0x2062021c811025e 0xaac40b85ed13c2 0x1e5c09780431016 0x204400b80110036) (w 0x1abc1c784f88087 0x23f4455829b053e 0x1e3c4f989370d16 0x163400187951582)))) (q (q (q (w 0x5c008801b0b5a 0x194c40988030326 0x5662d187f8825f 0xa6e408812f1552) (w 0x56414d82a10ae9 0x4400d8797025e 0x4be0218811002e 0xaac0acc5ad0b19)) (q (w 0x6c2f1812f102e 0x10c40880170022 0x13e618f8a24825f 0x1abc67785c71219) (w 0x13dc560878f0566 0xc50a879509fa 0x194c40988030326 0x1a2c40882a10536))) (q (q (w 0x6c00b82ab102e 0x65469285930022 0x204427c880b0332 0x19f42d685888537) (w 0x10c097829b0f4e 0x1e5c0cc81951022 0x10e00b80110036 0x1e3c097c1a30ff1)) (q (w 0x9a4132862700be 0x4400d80d90f66 0x68c3fe405f802e 0xb3c29f85590ee6) (w 0x123c21d842f0f1e 0x5c008801b0d62 0x1fe214dc46d0b26 0x1ecc5f3878f14aa))))) (q (q (q (q (w 0x11b402f829b0c4e 0x64c2c980030f2a 0xaac40b86530086 0x17e00b80110036) (w 0x1ac43138a550f65 0x11b4217848f0ee6 0x6640c989630f1e 0x5c15588170ca6)) (q (w 0x1ff214dc0110036 0xa6c1678559025e 0x258c3c789c90a7e 0x10c2b681990326) (w 0x6c15588170ca6 0xa6e02f80170022 0x10ee001859d0ff1 0xa6e021829b1012))) (q (q (w 0x1e3c097c12f04c9 0x10ec3ca89630f66 0x64c02f829b01b2 0x4400d80430332) (w 0x64c69e405f802e 0x27d4124429b8332 0xacc0b6846b02f2 0xad43a8880d0962)) (q (w 0x1dc427184ed0da6 0x17242f385e51642 0xa6c3c78919130e 0x1abc395838f0b8a) (w 0x204c401868b141a 0x194c0018795060e 0x5c15588170b36 0x1fe221dc0110036)))) (q (q (q (w 0x18341e883430396 0xc1c2e282290472 0x166c48c89870bc6 0x1cfc0cf81908963) (w 0x30241dc87711282 0x155c312868d1446 0x88c25886af12f2 0x14fc48c8987169a)) (q (w 0x194c18388131006 0xaac40b86730b36 0x12c6008801b002e 0x2d4c38e83090af5) (w 0xcfc311868d00e6 0x171416786af0c2a 0x203c335829b0ace 0x6640c9843b0962))) (q (q (w 0x1e5418388131006 0x19cc2cd86530006 0x6c00b82ab102e 0xee462b429b8022) (w 0x1c742bd8c090446 0x1894345868d00e6 0x200c35786150c46 0x166c32983071026)) (q (w 0x5c15588170ce6 0x8a2184c0110036 0xb3c1a087730396 0x64c18485c50ad2) (w 0x1e54407866b0332 0x10c2cd83070006 0x4402f87930f2e 0x16ca0e5c01b002e)))))) (q (q (q (q (q (w 0x3024038872b0a32 0x188c31487731326 0xe1c3f781cb0af6 0x15a4167833f0682) (w 0x203c33583090b8a 0x204c40181990326 0x166c0018795060e 0x1e4c15588170ce6)) (q (w 0x4400d804300be 0x151c2d841cb802e 0x17c3c9829b0396 0x5c008801b0f2e) (w 0x115a02fc0430ada 0x4340e5c87d170e 0x8a623084110d0e 0xa6e5a98303067d))) (q (q (w 0x1eb43ca83330451 0x5c2b6801b0022 0xa469943098086 0x295456b8a350877) (w 0x1dcc15982ff18de 0x1d3c086829708ae 0x200c0ca81970d0e 0x1e5423084111026)) (q (w 0x6c00887ad0b2a 0x2652258c12f002e 0x5c008801b0632 0x2a2c2848aae89ef) (w 0x1a6c27b845106fe 0x24a43348687027a 0xc2440384b1102e 0x118420887970086)))) (q (q (q (w 0x6c00887ad0f2a 0x8a43ca413d802e 0x1fcc00b801b0022 0x6640c9813d101e) (w 0x1eb43ca80430ada 0x1ff400b80110036 0x15ec17f875c827b 0x18ac40781c70b5e)) (q (w 0x364134812f04ca 0x91c3da8ce707fe 0x19cc15a82b302da 0x1a1c3a78297021a) (w 0x1dcc2ce8197032a 0x195c00d80170022 0x1eb40218797027a 0x4be00b801b0022))) (q (q (w 0xc26287851106fd 0xf1c32086050ad1 0xcbc322863717a6 0x5c008845311f6) (w 0x2882258c1990326 0x2aba27bc6990dde 0xab418484b108ca 0x1e5c2b681ef03d2)) (q (w 0x5c0088043052e 0x17442b443098036 0x12c60cc81930cce 0x43420e82f90611) (w 0x65c0ca86870e9e 0x4bc3c98815101e 0x1eb43b9813d0086 0xc2600d80170022))))) (q (q (q (q (w 0x25c1fc80a90181 0x5b411c82470f6a 0x25c415a82b30fb2 0x4400d879703d2) (w 0x13e61b68297002e 0x12c41cd870f0559 0x203c18484f9102e 0x1dcc0978793102a)) (q (w 0x6540cb86870e9e 0x1eb402181ef03d2 0x4f400b80110036 0x5e1d989408023) (w 0x1ff2021c0df0b7d 0x1092008c05f0022 0x64c3f9405f8812 0x26c4212412f8332))) (q (q (w 0x64e279851c827b 0x15da0cac6870e9d 0x10ba0cbc5790626 0x195c09e4199898e) (w 0x130c25b837e827b 0x7be24789c683d3 0xab663986271325 0xc2620588d7087d)) (q (w 0x1820ccc46b0331 0x1bc406a40618a0a 0xc4e07c843281ab 0x12c608281090f59) (w 0x13e65ee80e512b9 0x26322bbc9c714a9 0xfdc53b4579848e 0x166455d457f87da)))) (q (q (q (w 0x20c421145818a7e 0x128c293458d8cc2 0xc942f7459987b2 0x15762ae84328b7f) (w 0x29da302c03f14d9 0x14242828aef13a6 0x1e9a320c66b0822 0x117c2088c1715e6)) (q (w 0x1b4e4578c270076 0x66c06c8265109d 0x1184320887c8e7f 0x11142904641915e) (w 0x10c4247811f02da 0x1184219803f0f76 0x22bc39f866b0822 0x1532222c6411192))) (q (q (w 0x183422983cb0906 0xd0411c83d105fe 0x66c41a81d5068a 0xb3c2ae8bf30862) (w 0x10cc01f87bb0abe 0x227c335841108c2 0x19c45786d30e7e 0xf145774445888a)) (q (w 0x1a0c15e84570906 0xfc3dd84450732 0x206423084330862 0x1b4c457866b0822) (w 0xf2c22943998e7e 0x12fc00943c7878e 0x75c47243cb89a2 0x123c219884f0cd2))))))) (q (q (q (q (q (q (w 0x1eec302803f0076 0x1954208819b08c2 0x12dc009444591a6 0x6ca2a6c6050986) (w 0x32fc22a455d8732 0x1814219863108ae 0xec01f841108c2 0xe6422285170aba)) (q (w 0x14243ff455d915e 0x104401d854d0866 0x6ca01dc1b308ba 0x1574464803b007e) (w 0xee1cc88af088a 0xaea01fc4c30db9 0x3284464439983f2 0x14841d683e0888b))) (q (q (w 0x1f43d343e18a4e 0x305c43f887b0a9b 0x62404280c48abb 0xaec11c82470fae) (w 0x20d41fd855d0362 0x13ac1c38a9c8363 0x1a3435b8bd90a4e 0x129c15d8993048e)) (q (w 0x238419981b11192 0x239432988351116 0xeb44a041b18096 0x129419d8bd9150e) (w 0x157632984a70a4e 0x194c0cd81d7109d 0x826104878c8abf 0x19c0e880ad0681)))) (q (q (q (w 0x10bc1678209018a 0x157c24784af0936 0x232423581890802 0x9043eb873f0aba) (w 0xaec11c82470476 0x20d40d8889f0b4e 0x66c44588e1026a 0xec45e804b11ca)) (q (w 0x19ac0d941b1915e 0x131c22241b38862 0x4740d94209891e 0x1e9c20a80f70412) (w 0x1532104c03100f2 0x169c396889f182e 0x19c41a824703aa 0xc410487d7088b))) (q (q (w 0x1bac08f42098336 0xa522a6c0f708d6 0x5140a48289040e 0x1b1407b81630513) (w 0x157645e854d1192 0x12c113848f0511 0x131c3024037806e 0x157401b88c908d6)) (q (w 0x3dc1048835139a 0x22f402581b10fee 0x232201bc8af0076 0x82623581b182ee) (w 0x131c0d842898c0a 0x15340d842898512 0xb20d8c28902da 0x1c0c076838b0726))))) (q (q (q (q (w 0x6941d487210ee2 0x26c453b8b190d1a 0x2a1c0eb86151326 0x238424784d1097e) (w 0x194c0ea81351116 0x22f4025867511ca 0xb60cd88af0076 0x105401682090365)) (q (w 0x227c3d385a7018e 0x11143eb808500f2 0x3dc14481b100ce 0x20d401b88af0336) (w 0xb40b787f6805b 0x273c0a4402d806e 0xb44334037828a 0x10941678738805b))) (q (q (w 0x311a01dc665084e 0xc7c57440c78a0a 0x516177831281db 0x6620d8c4bf0861) (w 0x7dc132419981ee 0x8263798abc8367 0xa2624f8b0f0a4d 0x58c1d384c30495)) (q (w 0x30242b485610c02 0x18a429e85d30cd6 0x178c48c871d108a 0x20f452385b115de) (w 0x17b4423837106da 0x92e2c98003107e 0x2bc09c8b4b02c1 0x50429f87dd0bbe)))) (q (q (q (w 0x5b4422808901b2 0x317c2d783a7085e 0x20dc261846905ce 0xc41f881b0496) (w 0xe0442488390cf6 0x211c30985930bc6 0x2261fa860f0bda 0x4a0a0c10708ad)) (q (w 0x2e20b0c47f0632 0x92e24183c1072e 0x123c253894b0861 0xbcc5fc4313883a) (w 0x4541df84528727 0x45628487fb0a62 0x2661b884cb0131 0xb621b8c0f5023d))) (q (q (w 0x41c3d942d98312 0x172c04844278216 0x10b2048c08307d2 0x1b7405c4445899e) (w 0x11fe4c28a070b86 0xd022a6c3eb12bd 0x55450a455d8616 0x172e1958ba88abf)) (q (w 0x19d44558a19087d 0xfcc5be46018a02 0x190660887dc8c0b 0x206a130c26101ad) (w 0x16fa362c83d0b4e 0x174c13f45bf8d06 0xc7c12583528da7 0x167440d4703953e)))))) (q (q (q (q (q (w 0x1c0c39cc8470e43 0x164c36282ed077a 0x1cfe67c84268e07 0x1c0e23087030e5d) (w 0x1ecc195842708ad 0x298447d474f8d06 0x1e364a488368ea3 0x1074218894b02e2)) (q (w 0x2d0c612832e8f6b 0x2104001883e8f77 0x1fce232846b0fb3 0x11fa3fdc66b05f5) (w 0x83c296852b0a5e 0x20dc0bb85268a5b 0x210c297c48f07a2 0x1a1c5c0452d8a5a))) (q (q (w 0xffc0bd87be8fff 0x200e23387fe82f7 0x210c2478227106d 0x92c36288031082) (w 0x14b41cb84d7090a 0x29e4031832c89af 0x1b141fd84d68a5b 0x201e25b854c89af)) (q (w 0xf440bd480989ae 0x1b144048843091e 0x123426b84bf0fba 0x210a0bdc3970d8a) (w 0x178c2ef448d9722 0x1efc6848842897f 0x135e1e883ff07f6 0x14ac2a684850ffd)))) (q (q (q (w 0x92e29788430496 0x1232242c6cd0c3d 0x20fc24783d1100e 0x5ec12588410006) (w 0xf0c1df848482f7 0xf0e2ea827e8497 0x1f72246c76108ed 0x1fec218436186c2)) (q (w 0x2f6c420452b885e 0x2ec423452f8006 0x2e8c2aa461f8ce6 0xebc247842d059e) (w 0x5c429285211972 0x300c20887030fba 0x211441c84610cd2 0x201e426820f149e))) (q (q (w 0x147441f8b371085 0x83c1c4838305ba 0x34aa1c1c2cf109a 0x133430787dd0472) (w 0x1a242f1847d02f6 0x20dc150893f0db6 0x213a1c4c84d0ba2 0x2f12404c6ef1312)) (q (w 0x17f4363480f94c2 0x1b0405c45fd8d96 0x1814309817b07ce 0x1b0639785d10b26) (w 0xffc3df817f1011 0x1ccc421883707a2 0x1dba0bfc6c10e5e 0x1ccc42186c789ea))))) (q (q (q (q (w 0x1b04377884f106e 0x17440bf860d0bc6 0x211a0bfc5930e5e 0x206c3b3859d0a86) (w 0x25cc2b546c18b26 0x1744360817e8ad7 0x170a0bfc72f0cce 0x1b06107847d08b2)) (q (w 0x26ec0be8d390fb9 0xa5c0f382b90f7e 0x210c2bd81b51882 0x115c36082ff0642) (w 0x119c0bf83330ffa 0x15aa30fc20f0c3e 0x109c43f884302ee 0x83c40d85af0c3e))) (q (q (w 0xef46178b088c3f 0x187c42343bd841e 0x192c324853d0a86 0x199c3b3863d0c86) (w 0x20dc11c85af0ba2 0x187e52e85628a7b 0x1ccc42185af0ad5 0x5dc421456b8a7a)) (q (w 0x1b1a325c53d0e66 0x14945468cc5075e 0x212441c8ac91972 0x19c4535856b0666) (w 0x192c2d78335109e 0x20fc29e87331086 0xa44bf43bd877a 0x1b062f181968ad7)))) (q (q (q (w 0xcd442784f50779 0x14f439988430c96 0x109219ac8370b5e 0x27021dec4230ad6) (w 0x119c229453d891e 0x24a43a8464b863e 0x1b1e107841108be 0x11341aa839d1351)) (q (w 0x20c5c2439d8c6e 0x135405b85208e67 0x1d9e1b68b4e816f 0x14c23b7c67f154d) (w 0x6b41fd84630b86 0x20fa404c20f1086 0x1a9c3ee86f9100e 0x11c442288470a7e))) (q (q (w 0x27c0938166900f 0x15ec0de8191000e 0x90c15d8836813f 0x1cf44038135013e) (w 0x27ec3ac87750e4a 0x2aec3bb8cb90bce 0x5d428a8471120a 0x5fc42488390a2e)) (q (w 0x14fc339831905fe 0xcd4422831f108e 0x1b3c10784e30f7e 0x59e0b6878c813f) (w 0x6b41fd85c30a76 0x112c18c809f1086 0x2bf43ee409f841e 0x210c41f81750df2)))))))) (q (q (q (q (q (q (q (w 0x1bbc2858a610d8e 0x138c227809f109e 0x27e3df820f0ffa 0x14944ac8cc5056d) (w 0x13d415087771972 0x178c111876f109e 0x20e44828abb0af6 0xbfc0bf83331092)) (q (w 0xc7c423853f0ce6 0x20240ba8335108a 0x1efc1078319013e 0x71c4ba409f906e) (w 0x14fc2bd85c50aae 0x24142f1876f109e 0x211418c8809149e 0x5fc33982ff066a))) (q (q (w 0x206c107831f108e 0x105c4014191906e 0x29ac54e41bd841e 0x314247816d0a4e) (w 0x24a4049883f074e 0x1ecc0de81610702 0xd3c1a8834919b2 0x20e44c881910c1a)) (q (w 0xc8419987fd1092 0x179404f83ff0156 0x24142f1876f109e 0xcd442283191012) (w 0x211c0bf867305fe 0x24e41b820f063e 0x264442786ef0285 0x93c41b85df0bc6)))) (q (q (q (w 0x14fc33982ff0ffa 0x2114107831f108e 0x2ae40d809f066a 0x25d465c8cc51311) (w 0x20e40b0847102ee 0x2b2419987fd1092 0x17942f3809309c6 0xbfc40d88370bbe)) (q (w 0x19cc19a88450a7e 0x213c107831f108e 0x24c37787670dde 0x1ddc4fd41918a2e) (w 0x5841c1819f08e2 0x17142eb8abf0aae 0x20e448285e30c1e 0xbfc527817f0ffa))) (q (q (w 0xc7c423853f0ce6 0xcd442286a7041e 0x24c271809f07fe 0x67e0c880ab1036) (w 0x29842eb84bf0c1d 0x2ac0c8819f109e 0x211c29f867305fe 0xffc19a8845063e)) (q (w 0x206c1078093013e 0x5b43c6884e8157 0x6b42e1853b1462 0x113c22580ab1086) (w 0x27c1ff8093089a 0x11fa049c20f0632 0x118c0d6809f82ce 0x2022055c20f1086))))) (q (q (q (q (w 0x213c33f88870a16 0x2ae10788430156 0x10641cd873306a9 0x1ff45a184510172) (w 0x5ec107867f0126 0x1c520b3c20f08ce 0x1ff40b384e108ce 0x1dbc55582370126)) (q (w 0x213c3778699041e 0x111c096827c82cf 0x254405c84c1133e 0x1f72096c7fd051e) (w 0x148437c848f0442 0x1ff43098cd10462 0x20fc2eb83f30dde 0x646055820f1252))) (q (q (w 0x299c29285b91539 0x206c42386730b02 0x20dc0bb81910b5a 0x29841c08929107e) (w 0x20e4427816709c6 0x2114199820f1092 0x343a0b3c0ab066a 0x67e24e819195f2)) (q (w 0x83c343810d0911 0x2ac36785170126 0x59e107846702ce 0x83c343846718d9) (w 0x2e8c55f41bd82ce 0x17cc288876e8443 0xb3c53482208463 0xc44233873306aa)))) (q (q (q (w 0x4ec41f88470a7e 0x100c32484190822 0xea41f381bd0c7e 0x293c04980ab02ce) (w 0x20e40bf8335108a 0x24e353820f0ffa 0x16fa055c2d11379 0xa7c3a541678b52)) (q (w 0x1b6c36a8693106e 0xf4c3d0833f076a 0x20e454985cf09e2 0x24c41e86711092) (w 0x15540fd819f0d4e 0x20f42d08a69174a 0x147c36c417f8126 0xc5c19f8519033f))) (q (q (w 0x1dac3d180e9000e 0x1d543ba87570e36 0x1b541da833e81d3 0xd020dec4f107a6) (w 0x1dac0008021062e 0x12840de877501d2 0x14fc05589a11332 0x29a40bf86230c52)) (q (w 0x10e44248839134e 0x21142d08671041e 0x3a6049883d149e 0x7ec549817109cd) (w 0x14fc55f829b0ab2 0xbec3a78381108e 0x2ecc078894b059e 0x11845848431085a)))))) (q (q (q (q (q (w 0x3a441f861b0822 0x24c41e85a11072 0x19c4527820f108a 0x1fcc04f417f8d4e) (w 0x16840bf8843035a 0x83c4228093107a 0x3542a68530813f 0x83c3f985c30a16)) (q (w 0x1be43ee40d58dde 0x5dc3fe810d046a 0x20dc3ff84e3041e 0x2d1c361883f0c6e) (w 0x1bbc34c820f0bae 0x27c42780d51086 0x2114049883d0b42 0x203c53087ba82ff))) (q (q (w 0x19fc049817f0172 0x213c3778699041e 0x29a454a417f813e 0x149c1e98707056e) (w 0x1f74250883702fa 0x2aac2fa8297025a 0x83c2d088390ede 0x1a9c049883d0dde)) (q (w 0x20dc2718b648443 0x9f43ad87dc84fb 0x88453085d7088e 0x5fc230883f134e) (w 0x1bbc1078a4f0ffa 0x27c42780d51086 0x2114049883d0b42 0x138c05b8a6082ff)))) (q (q (q (w 0x2de247884f041e 0x1c1c2c68a691741 0x148429383ad07b2 0x4b43ee883702fa) (w 0x269c05b876f0bea 0x5fc2478b09107e 0x213c37780d51086 0x20f42d08839013e)) (q (w 0x293c10788450126 0x11c18b409f8d4e 0x147205bc33f068a 0x14d206ac4f107a6) (w 0x2f8a096c53902f6 0x13941de417b8656 0x122c0b0417f880a 0x1cfc0a08aa501ae))) (q (q (w 0x18c421782e70ffa 0x104422f84310c72 0x117c2088af28283 0x3e451e427d907a) (w 0x109c0898bcc8537 0x3e45e6411388c2 0x213468e8836853f 0xa7c3d980f117de)) (q (w 0x142428280b90986 0x1184208887d09c6 0xadc02c8ba8856f 0x43451842b788c2) (w 0x118420882b7109e 0x20f41ee8d08856f 0x1fc041848f0f7e 0x1902089c4270226))))) (q (q (q (q (w 0x5842688837048e 0x50443e89ed0906 0x20c3d9881b01e2 0x1ff441e827d1376) (w 0x2fd441b414188c2 0x9f6247887d09c6 0x18c41678aed08ad 0x3c413e8431085e)) (q (w 0x19c23084110f66 0x2d5a13ec1410e06 0x1e465687bf09c6 0x253a17dc14108c2) (w 0x1efc31883dd02ea 0xbec13e807f0536 0x50623084110282 0x50413ec2b71085))) (q (q (w 0x504089827c8283 0x50627489408227 0x1d5c34684930d61 0x212441c840f0f46) (w 0xe0408f816d1576 0x28244a5427d8ce6 0x88c04f884d04fa 0x19cc29f8905146a)) (q (w 0x1b3c3a887030226 0x28c44218bf1083a 0x115c17f88fb09c6 0x104408684610cfe) (w 0x27c426427d8a8e 0x1f740b88521094e 0x20f45ab87bf1a72 0x9f4423831f0656)))) (q (q (q (w 0x115c08987fd0a8e 0x28c4421867f17e2 0x104423088fb09c6 0x3344a54113821a) (w 0x19ac5778433085a 0x2fc420e8113108a 0x138c51888430cfe 0x104423088fb0a1e)) (q (w 0x2bbc22240cd821a 0x19443298a4f109a 0x1d445f8850f019a 0x1184208867f11f6) (w 0x27bc04f40cd821a 0x27a089c669099e 0x210c0d684c516ea 0xa6e07b895684fb))) (q (q (w 0x2e434d87b504f9 0x10443348b090226 0x34dc427411388c2 0x2fc4089884d106e) (w 0x118408684110d0e 0x336066884f10fa 0x250201ec6530079 0x19cc55f8b4b0732)) (q (w 0x9f63778b468227 0x1b9c270823712ed 0x61c29942378d32 0x19a43778236856f) (w 0x3c07a8098846f 0xe7c17c42fb830a 0xeac3f740398072 0x424082879485f3))))))) (q (q (q (q (q (q (w 0xa141008ace8623 0xcd633a88f0862f 0x1f9a170c56d05c1 0x2cd21a4c8a30016) (w 0x1c02196c32d078a 0x7721a7c29d0532 0x121a1a8c6850646 0xcac0ee43558836)) (q (w 0x38c41341dd8d0a 0x1b8413d4383904a 0x5cc3e6439f8b22 0x58e0b183a6877b) (w 0x25ba1eec2d70e0d 0x1b5c10e83b908e6 0x29f433882b3127e 0x1a2c495838f0d4e))) (q (q (w 0xdd220dc65311fa 0x282213c0f101f2 0xf0a219c4b70986 0xd621e1c66b05da) (w 0x111616482c70b5a 0x1adc10c83871281 0x2eb454382bb056a 0x9fc642842a8897)) (q (w 0x16b44f9444d8ba2 0x2f1411686a0889f 0x124c4c5422d8412 0x11fe65c85210a4a) (w 0x83c42689e11081 0xacc0fc86ae890f 0x22e41c38c4e897f 0x89449044e180e6)))) (q (q (q (w 0x131455a44e59736 0x12c608684b089cf 0x49228fc6670e89 0x197c4bc41258cd6) (w 0x16fe2d485ee8b23 0x1812030c41700c1 0x118c07645df8b5e 0x92e288824a81db)) (q (w 0x344214dc46b0535 0x199c2a845ef8cba 0xa1e37782868aa3 0x218a302c5a116ed) (w 0x197c3c446138cc2 0x26600780988c37 0x121208ac4650229 0x16dc56644858a22))) (q (q (w 0xff637a83fc8ca3 0xbe21bfc37f123d 0x197c0eb42f98cf6 0x163616b858c83af) (w 0x198a136c26d1355 0x18c35946638cd6 0x15de32d85768d67 0xe72137cbf104dd)) (q (w 0x19e42ff439d8c8a 0x112e541844a8bff 0x31405f822f0151 0x1ade1fd8208845f) (w 0xc2c98a9b1475 0x171461846c38cae 0xb3c210892d03ae 0x26e04d80368d8f))))) (q (q (q (q (w 0x58e2e981630ae5 0x164c20285ff10c9 0x38c2a186850006 0x1094541856a8db3) (w 0x16d42b8456b8846 0x1a1430086d88ae3 0x150c0018593080a 0x14042e0804c8c03)) (q (w 0x4c1648a788b83 0x1b6653b801d0032 0x34c236dc9e90849 0x123c26586db0bda) (w 0x1b6417485d302c6 0x101432b86850276 0x150c1fd80030b26 0x302a0b1c601089e))) (q (q (w 0x4aa227c6f30d3e 0x1bac3d3812b84be 0x239436180d910fe 0xc2c9835101c6) (w 0x58c227884f0a86 0x25c43fb46c38c02 0x113c472884f0d86 0x58e071860102c6)) (q (w 0x18065bc899b0ad5 0x11bc63385790fa1 0x300429b46c38b3a 0x207236dc2b902da) (w 0x1b6c375c85f0b3a 0x8e40ff8565059e 0xa5c1b285d5174e 0x1a7c28386e70022)))) (q (q (q (w 0xfec2c986f30d02 0x23642ce883283ff 0x28b44f086ea8acb 0x159432b840503fe) (w 0x7fe00180e302c6 0x1a2c5bc899b0b81 0x15be2b789208b83 0x159236dc3651481)) (q (w 0x1596071800302c6 0xd9236dc6810db5 0x123c52647038022 0xb3c17484230142) (w 0x15bc17f8c5b145a 0x7fc0b18405087e 0xc2ce846f0aca 0x1fda2b7c6750cae))) (q (q (w 0x14cc37981850a02 0xfec24784ad0a62 0x1c56271846f0aca 0xea42b5838b0c29) (w 0x316c626807d0662 0x15bc38a8423059e 0x101432b8439162e 0x58c2a383330b26)) (q (w 0xcc6001846f0aca 0x1bcc516868b0c01 0xc27187150d86 0x58c198882d080a) (w 0x15941998547162e 0x1322b5c6750cae 0x108c02484a90752 0xbfc62d82cf05d2)))))) (q (q (q (q (q (w 0x19d458b856b087e 0x7fc19984050cae 0x58c19888d50aca 0x1260b1833110be) (w 0x58e02489fd0005 0x10140ffcb170b81 0x19d40b1856d0666 0x168c41943318d9e)) (q (w 0x2dc4298456591a2 0x182404683a105fe 0x1cb42f686f30672 0x19d423785650662) (w 0x164c20280e3083a 0x58c02483fb0006 0x1a8411585888093 0x2b8a046c67d0c86))) (q (q (w 0xfd439a86d90b42 0x17b4227820507d6 0x78c37986cf0b26 0x1acc50d41639712) (w 0x10e43818b890bda 0x58e001804902c6 0x78e3b68d450c5d 0x8ae44e85a71065)) (q (w 0x39c06f86fd11c5 0x3440b243318d16 0xcdc24b832703c6 0x195c33a8947084a) (w 0xc2d08b79080a 0x19d420281b681a3 0x78e0ff889e836f 0x58c2028675036e)))) (q (q (q (w 0x3420dbc56d0092 0x266c3458947057e 0x20d2068c675080a 0x7fe00185a702c6) (w 0x20bc06883310d89 0x266c00185a70ada 0x19d43458b79080a 0x78c02481b703fe)) (q (w 0x1240b184050cea 0x12411540d18ada 0x34607180d10006 0x34400180491711) (w 0x1f0c174837e8093 0x3462b680ed02ce 0x3b616482cb031d 0x58e45f8c6f1181))) (q (q (w 0x63e34684730d61 0x22cc0dbc0e31149 0x7fe1ec8b2683c7 0x8ae42b804910b1) (w 0x9fa079c0f3181d 0x12c45342bf85ea 0x1424299432781c6 0xc9c45a433187da)) (q (w 0x11441f8832e864f 0x18ec1b68531180e 0xed445543378c8a 0xeb445543398766) (w 0x444620437f875e 0x20cc0258824875f 0x87c112857c8767 0x92e1258538876b))))) (q (q (q (q (w 0x34021d1c3a30189 0xfd4004446f8b4a 0xdc6041837088e7 0x1a142b285430bfd) (w 0x23940018593080a 0x1244cb88c6892f 0x239424b88d90006 0x289c53c449790ca)) (q (w 0x15942ce88d90ad7 0x19d400184971066 0x125e02488c7080a 0x159603f80790f35) (w 0x5922b7c4e30ffd 0x10a421284070812 0x16962d488d08b13 0x119408384191461))) (q (q (w 0x91c5788cfa8b83 0x18c431c8a53106e 0x206c4dd80670862 0x10540788c170e5e) (w 0x20f4041807d0f66 0x210a2ffc83f120e 0x91c32084c7044e 0x26ec0668841106e)) (q (w 0x17fc247883f1036 0x8441d285e08bff 0x17862e4803c8423 0x252a300c4ed09c9) (w 0x182628e8c8d094e 0x1ea42078443106d 0x182417c83d90ee2 0x18a4205871d0446)))) (q (q (q (w 0x20e442488e712da 0x182633d8307107e 0x1bcc01f83670259 0x5b44eb881a86cf) (w 0x210c0c487bf106e 0x1534102822c8c63 0x1ff42f6844f0dd2 0x164c39c822d8de6)) (q (w 0x19145a086e68c73 0x4b40b6867f1006 0x18ee37987f30a16 0x1bdc0fa87990f0d) (w 0xa436d80410c2a 0xcbc4d089b301ba 0x2134297813d1362 0x20e43fe836d0992))) (q (q (w 0x123c41e87dd0de6 0x1845fd80b881bb 0x2e419789ea80c3 0x221c26f8a4c827b) (w 0x19fc030813d06ee 0x1bcc0968185019a 0x4f63798c9080c3 0x33d2297c1850a65)) (q (w 0x93c0a8464189c6 0x19ee279894082a3 0x34e2359c17714bd 0x114c361c321010a) (w 0x1bde1e985248db3 0x1e841b585cd0bdd 0x1c5633587788dfb 0x250238dc0951395))))))))) (q (q (q (q (q (q (q (q (w 0x14245ac471d9106 0x15445ef4725864a 0x1c942e1809f0aa3 0x18dc15f472d841e) (w 0x174c08687ff057a 0xafc69b8836857f 0x1c9405c884f0ffa 0x1a140868465018e)) (q (w 0xafe421872d109a 0x1cb442689e1109d 0x210c15f8841106e 0x1cd64f08836857f) (w 0x21340668841109e 0x16ca39cc8430e5a 0x32dc0f6807106fe 0xe0441e89a70c0a))) (q (q (w 0x114c05c82ff063e 0x1c9441b8d37018e 0x1ce441f87d9021a 0xafc422872f0fe6) (w 0x2124421872d109a 0x7b642786851072 0x213c41f849f0d65 0x25bc38e42bf83da)) (q (w 0xb3c4408b4903ea 0x7fc53582e30856 0x15b441c88491542 0x24c41e883f0ce2) (w 0x3a436281770a8e 0x7b4427883f0126 0x3a415f884c81d3 0x1cd442640e9906e)))) (q (q (q (w 0x3a40668841041e 0x135a074c81b109e 0x18d432488430626 0x213428d8a3706b6) (w 0x11b42d685ed041e 0xc19985ff0fb2 0x2e5c42141ed9082 0x1bb215fc3d107f6)) (q (w 0x3c434f80d70916 0x1ecc05c825f082a 0xd7417782e714a6 0x7b418d8323057e) (w 0xccc2d6846d0bfe 0x17b400187d90d0a 0x210440d85a301d2 0x100c5b886ec83db))) (q (q (w 0x18c41b342bf8c8a 0xb9e42187f305c7 0x32e424983d30c8d 0x5dc1138b9715be) (w 0x7b441e831389de 0x213442088391092 0x168c3ec82e7041e 0x7b641b80e91036)) (q (w 0x113c37988890171 0x1a8443442e78bda 0x150c33583c303e6 0x2de2191c5ab0bf2) (w 0x13ac376817f0d12 0x101424f843f09c6 0x210c15f8323107e 0x17b453c82e705fe))))) (q (q (q (q (w 0x1ff419985ab1782 0x19d407486851092 0x83c42686531082 0x5fe0f688450a86) (w 0x1a842ea820b0ac5 0x14b40e0832d077e 0xe3403185a914f2 0x3a43fe85430d0a)) (q (w 0x5fc36287d90cd6 0x3a42f681ed108a 0x2b4432480ba80c7 0x127c4d186b082ff) (w 0x20fc37486f31086 0x1bb43448063019a 0x150442686850bda 0x33d441b41ed81d2))) (q (q (w 0x7b4271850b1086 0x33441f8541109a 0x319a031c06301d2 0x164c67d87bf0fe6) (w 0x1efa0f6c6f3045a 0x176c044824f19f6 0x1bcc0f6850d0172 0x49a044c841089e)) (q (w 0xec40b581690202 0x11fc2498727153a 0x2e5c5ec8cb90e92 0x91c11d8adf0a42) (w 0x210c0bb84ef0572 0x2104107884d0112 0x20e4424883f019a 0x33d2044c81b03ea)))) (q (q (q (w 0x299c56f82890cf6 0x310c41b40b982ee 0x2102080c063052e 0x20dc0448049111a) (w 0x3a403182970e06 0x33ec3df81011086 0x18c14b88371036 0x18406e853080c7)) (q (w 0x4b431d854d030a 0x4342328639018e 0x18634380630de6 0x11543268b390329) (w 0x48c086846516b2 0x184343806303c2 0x2a1c4a189fa8113 0x1efc0c48533091e))) (q (q (w 0x285427d84bf19f6 0x195c41c881b126e 0x211c34584650542 0x1534030884f00c6) (w 0x119422a8403018e 0x942030c687021a 0x23fc510860f03d6 0xf1c21189a1134e)) (q (w 0x14c40c2848f0b86 0x6b441e812d18ce 0x100c030884d0126 0x31c22a854d0c8a) (w 0x1a1c32b810d08ca 0x27a030c0890a2e 0x34dc42681ad0712 0x213c28484e30a2e)))))) (q (q (q (q (q (w 0x2132030c0610a16 0x184421809319ea 0x2bc54280b88113 0x149c40d8381153a) (w 0x13a42298c4702c2 0x119c04484e309e6 0x20e442487fd021a 0x127c19981770d0e)) (q (w 0x1844218093109a 0x8c4387809e8113 0x33d44268cbb109e 0x210c0bb8521091e) (w 0xb5c110409380c2 0x127c42680bd0462 0x27e4278657091e 0x85c10e88c50d59))) (q (q (w 0xa745a582b90b9a 0x19cc56f8bad1282 0x2aaa05cc7710f3e 0x27c05c884d1682) (w 0x24c27184f5109e 0x186453381ff14fe 0x210c0bb8089107a 0x211c41c884900c2)) (q (w 0x89a030c65700c6 0x12424b8843093e 0x1860308841041e 0x2752044c4670db1) (w 0x334243409381ea 0x211204fc061107e 0x146417086090cd6 0x123c420883907a6)))) (q (q (q (w 0x83c42684930946 0x89c5cb883f019a 0x20fc06688410b36 0xb3c56f8112817b) (w 0x252c092842f108a 0x32e4247849305f2 0x21241138b9717b2 0x83c42686531072)) (q (w 0x20fc066884109de 0x20f4483872102ee 0x1840318847017a 0xbe41b540bd813e) (w 0x3762258526819b 0x194c05c40e9894e 0x2f605e88428173 0xae410b821d0af9))) (q (q (w 0xb8a080c673076a 0x27c427846b0a2e 0x18441f80bd013f 0x18404f883e817b) (w 0x211c27788e6813f 0x1044420840300c6 0x210c030883f017a 0x123c1b04123813e)) (q (w 0x20fc277822717b2 0xbb40898844824f 0x49c65c8493059e 0x5dc2778adf044e) (w 0x20f440d859d11d2 0x194c04f88430246 0x1044420820f109a 0x18441f80bd0806))))) (q (q (q (q (w 0x18c42388391092 0x14741c386ac80c3 0x18441b40638946 0x27e2518b9080c3) (w 0x3a205ec5d30c19 0x131c15b411382fa 0x49e2868a048247 0xfac37483170c1d)) (q (w 0x132458f850d0be6 0x11f42e88a210972 0x22d2096c6991016 0x132458f41698a82) (w 0x141c069416b8972 0x141c2868b1e81a7 0x6de02581b6835b 0x1320bdc10b02f5))) (q (q (w 0x22b2026c4ed1336 0x15da0f6c8bb092e 0xe2c5a8420f891e 0x19fc2878c468443) (w 0xa262618938845b 0x22d215bc50b0db5 0x22ba15cc6750ce6 0x1f9a15fc8bd0092)) (q (w 0x2e9a170c7e90092 0x12413842e38b5e 0x31c0b04271963e 0x1a1c231810f13da) (w 0xa262348288821f 0xb9e45a8049114d 0x992191c66b15a5 0x129c3f3436183f6)))) (q (q (q (w 0x29244584367893e 0x6de0db88b2870f 0x24aa17ac2f50025 0xfdc29d43898c4e) (w 0xed61c482688763 0xefe3f380e30fd1 0x125a107c20f13b5 0x3a21e1c0e30d2a)) (q (w 0x1e416540e9831e 0x14d21e3c11f0126 0x108e3ef84791a2e 0x6c222ac9650fbd) (w 0x260449541b18826 0xb5c41244698cb6 0x26dc59d44879046 0x146e0098bfe89af))) (q (q (w 0x30c05f82030139 0x80e0c383b0813b 0xec642b80e310b1 0x1aba28dc0190a35) (w 0x137a1dbc65f076e 0xdb42988539030a 0x131c07944df86ee 0x15362028c3e81e7)) (q (w 0x282101c4cb0405 0x14ec29a83f10a0a 0x2821f8c90f08c6 0x2bbc21645c38a1e) (w 0x130411880a08bff 0x3dc4b544d589aa 0x14ec28684328c13 0x141c29a45398a72))))))) (q (q (q (q (q (q (w 0x14e41f584330142 0x1244124619807e 0xc6618c8c368c63 0x67a26bc7c309ad) (w 0xf4c28c87570f46 0x112e0c7844a8c73 0x8c411b827d0b85 0xeca11bc67f0ff2)) (q (w 0xbb433145c38006 0x16b435b463b88da 0x198e02488268cb7 0x281c05084c90db9) (w 0x17d460986e48cf7 0x1a5627586f68beb 0x1ace1bb850f0f75 0x864158878304d1))) (q (q (w 0x1482158c2b50576 0x18b41db46b78926 0x1b163198a44876f 0xa2441180a504d9) (w 0x29633a8061022e 0x1abc06c89ad1035 0x29441585cd0726 0x9146b7834f0f32)) (q (w 0x142c41382b50576 0xb6429887bd09c6 0xe04417846b0a72 0x20d437987db07ea) (w 0x3072052c8251292 0xe6415d892b03ee 0x257447c41f78cb2 0x33c07542d985be)))) (q (q (q (w 0x119435940cf84b6 0xdfc19c834281d7 0x39c015826484b7 0xb7e0a9855e8057) (w 0x1174208866b0bfd 0x14e630e88c48733 0xa221dac65f0769 0x6e00d810f01e2)) (q (w 0x33e4087c01101d9 0x6c231841115e6 0x17fe3458d0a8abf 0x1ace20886870f6d) (w 0x194c19488fd14ed 0x7a400980090592 0x130c00d86b30032 0x157c24784c5096e))) (q (q (w 0x13240b040098822 0x239c447401b8972 0xbfc50586cc83d3 0x118c2858a291462) (w 0x143c37143298de6 0xf22afc67f0d3e 0x7e60ce81cf03f2 0x217224bc0e3092d)) (q (w 0x142c12540d181a2 0x1ace33287108497 0x158236cc19d152d 0x1b7617485d30b5e) (w 0x1b8e07a80ef06dd 0x24ac374c38f0b99 0x182a376c65f0d62 0x24c2305c9c3062e))))) (q (q (q (q (w 0x1bde24f86ff0d8e 0x1f2a388c16f0fd1 0x68c374417382e6 0x1ba60ec80810b22) (w 0x170a38ec0f71211 0x170e4138835141a 0x1f6c29084eb01d1 0x3a632988271052)) (q (w 0x4bc399846d10ed 0xf9c28d44eb982e 0x305c20984eb072e 0x1c8625382ac89d7) (w 0x13ae27585af0c75 0xb2218ec3e90639 0xd4e1ae835300fa 0x1dea1f4cca50a4d))) (q (q (w 0x6425e83e9055a 0x1074199854700fa 0x123c5f580d90e3a 0xffc092839707a2) (w 0x5142d7835307ce 0x1840978c170cd6 0xf9e176846d09d6 0xdec16682a709b9)) (q (w 0xd4c1cb83fb07ce 0x1c7409281450b5e 0x4bc60b846d09d6 0x146a092c2ed0cd6) (w 0x2c92097c4150826 0x1ec18e41458c7a 0x4e4012826480f7 0x207c0748832804b)))) (q (q (q (w 0x20a440e87db02fa 0x4e624b83b281d3 0xa9e4fe81251711 0x2d2176c9e10271) (w 0x2e22051c0a307aa 0xf6c0508345089e 0x208c036838105aa 0x1a3424d8480816b)) (q (w 0x2d44a081210816 0x9b4036808b0146 0xa5c56f874717ae 0xad43de8219048a) (w 0x18640b681890576 0x244417688350de6 0x4e440e8bd91052 0x107440f882f0cea))) (q (q (w 0x20d2036c7db1046 0xa8440e408b955a 0x252440e40a3942a 0x28a05acb8f02da) (w 0x22c05a88330ade 0x272045c45d0822 0x3dc07c8079014e 0xdb43fc84270312)) (q (w 0x242c40e409d87da 0xfb406182390fb6 0x7945b140a38312 0x35c15d81310472) (w 0xdb440e825f02de 0x105452887db06ee 0x28c03c807f06ea 0x62404e83ed0ff2)))))) (q (q (q (q (q (w 0x79414680348147 0x97c06b81310b86 0x1fe41ba8a51082a 0x2bec35840b586ee) (w 0x47c13b82750b86 0x14cc24780b500fe 0x28c1e683cf014e 0x22c41381390ca6)) (q (w 0x2760c4809d07da 0x28e3458a2f1039 0x274091850d106a 0xfb404588270272) (w 0x29e3798bd6813b 0x2834257849b0ef9 0x91414b80a7106a 0x20740bc8c11056a))) (q (q (w 0x1f6c1d4881f105e 0x1ef404588270272 0x293441a409d813a 0x27426380b58146) (w 0x27604588270272 0x22c41380b50271 0x2e2a061c4c7016b 0x4e402581250162)) (q (w 0x123c2c9808b104e 0x20d2058c09d016a 0x264c47e8689087a 0x2c403684e30ca6) (w 0x30c05a848f054e 0x22c4138139013a 0x209c0518138813b 0x7dc43740a38116)))) (q (q (q (w 0x1a4217806101b2 0xd0c08082cf0046 0x20b41538307067e 0x100405087bd089e) (w 0x207c41783d107ea 0x5b440e809d0866 0x28c41a86f30c32 0x22c41381390ca6)) (q (w 0x138c0c2806c8047 0x209c41180230a62 0x186404e84330116 0x8e05188350de6) (w 0x28414480f70149 0x5b4011813d0a0e 0x28c41a86f30c32 0x4e4329841d103a))) (q (q (w 0x274219808b104e 0x11c382402388d6 0x25041eb8248808f 0xd3c10c874d00d3) (w 0xad465c86b715be 0x5dc5cb81f70576 0x207c417881d09de 0x206c01188290272)) (q (w 0x171c034852280db 0x1d3443e81ab09c6 0xa746b7834f0e62 0x207c4178c350576) (w 0x5f4253806d104e 0x24f407080231052 0x20a4253872103ae 0x1f8415340698046))))) (q (q (q (q (w 0x189c34680688117 0x129c4968a870d62 0x207432980231052 0x286c56b847e80d3) (w 0x25ac33588231056 0x144428780a117e6 0xad410c87ff09c6 0x3dc0bb8adf0576)) (q (w 0x20a440f882f08c2 0x1b441384110046 0x20d440e80690fb6 0x1a43388a7a80d3) (w 0x1aaa04ec0231052 0x28e13381a9019e 0x1564086808b1435 0x1074051862b04c6))) (q (q (w 0x20ac21782cf0ca6 0x104424784310cd6 0x209c23087db01ee 0x6f4411408b80da) (w 0x894416896f0176 0x138c45588eb13f6 0x22c132854f0ffe 0x207c417803d0b92)) (q (w 0x128c04e86710d16 0x20ac21782cf0926 0x104424784310cd6 0x1a44b287db01ee) (w 0x209c23080231052 0x1a2c32986b100da 0x2f62034c06100d2 0x1a342938113075a)))) (q (q (q (w 0x2072045c4a70d62 0x8c4532409d9976 0x32ec41440a3846e 0x28c41a40238046) (w 0x20cc03688270046 0x19ea011c81d00d2 0x1194034c985047e 0x209c65d88290dea)) (q (w 0x209468e84971066 0x20ca036c81d0046 0x207441a870f19ea 0x28e011882500da) (w 0x142c1fa84650a61 0x3ac52680a0814b 0x15b45dd867f08ca 0x29637980a50a16))) (q (q (w 0x28c414806d106a 0x209405188290cc6 0x1bd429b40a38046 0x1bcc44480a08163) (w 0x59c2d485ed089e 0x8c4128049104e 0x30e2a88832816b 0x20a40118cf51049)) (q (w 0x1c3c05a881d1066 0x28c416806d106a 0x28e37b806080db 0x2d64198023104a) (w 0x20d2067c4f500d9 0x1b405a84f50e1e 0x27fc35181f2816b 0x174c05086830a86)))))))) (q (q (q (q (q (q (w 0x161c19287f90baa 0x336206bc6830a86 0x15842b18add08ca 0x20a403684e301ae) (w 0x1a0c2a18d03016a 0x40623287fe81af 0x2d4414806d09c6 0x14d206bc0d70c6e)) (q (w 0x11940c285330c06 0x1b427189710fb6 0x2d44148023104a 0x2d441480c301ae) (w 0x10da05ac5a900c2 0x1a2423e40c388ca 0xa9449b86d71066 0x2d441685e70cee))) (q (q (w 0x35c067882881af 0xb441ec833e81af 0x4e607286b28243 0x3945ee862d0075) (w 0x14c419b895a8077 0x1a6c232864508a2 0x20a437a847d1206 0x1b427185d1019e)) (q (w 0x220a067c0b50666 0x4f6588830f0772 0x12a409e82a1097d 0x207401e818f141a) (w 0x35c06788330d16 0x209440f882f0cae 0x19dc03685470046 0x14ba067c0b5105a)))) (q (q (q (w 0x127c41484e307f6 0x8c41284ad0fb6 0x1b424f882908c6 0x8c41280cf1046) (w 0x13ec281836a81af 0x1a2c06b86b0827b 0x35e01188250cae 0x19dc54482170a71)) (q (w 0x20a437a8bba82f3 0x138c06b883309ea 0x33e067882300da 0xd641ae839502c1) (w 0x192431b85670062 0x1fe42d782f1082e 0xc459e82ca8063 0x1b427187f90832))) (q (q (w 0x119c03684e30ffe 0x7ec0558b108063 0x24b44d881d7031e 0x19742a3881f105e) (w 0x8c4128833093e 0x5dc05c40d79046 0x127c40f882f09d2 0x8c4128833103a)) (q (w 0xc2c01088ec8173 0x44c1a284290812 0xb4405583d90242 0x2e424f865d06c6) (w 0x207c419859b01ae 0x207405a882d00da 0x8c41280311046 0x13cc06788350e1e))))) (q (q (q (q (w 0x294414403180da 0x20b406788350062 0x1246914031816a 0x2094018882700da) (w 0x25c403040318046 0x1b601188250fb6 0xad40b684650495 0x209c46f86f1052e)) (q (w 0x29601188250092 0x2840528af51069 0x20cc01884c90972 0x29640e87db00da) (w 0x13344198a110061 0x18c205ac0a50062 0x1bcc12540b98046 0x209c23280b5106a))) (q (q (w 0x12ec05081850172 0x29601880a50996 0x6ac39b87a10b99 0x18940eb80ab125a) (w 0x39c32e85470e1a 0x189c49e40ab8dfe 0x209438680ab016b 0x208c018848f0046)) (q (w 0x2ae03080a51052 0x33e01181391049 0x18406784d50fb5 0x209c4198031091e) (w 0x8c41280ab092e 0x199402185888157 0x27604e8828819f 0x2960558835014a)))) (q (q (q (w 0x1842b480e500b5 0x192426c83a10736 0x119c08687ff045a 0xe0c3ed80a5104a) (w 0x8c01884db0cce 0x32ec41a86f909c6 0x5f40118517104a 0xeb4225405b8fb6)) (q (w 0x2ac26a88328157 0x123c2938521103e 0x20d402d81770062 0x8c41286571976) (w 0x16c113882680b7 0x16e40e8031091e 0x2ae02d80b91051 0xc426584bb0141))) (q (q (w 0x20ca05cc05b1052 0xbc4611406d80da 0xf9422c81070ee6 0x12e400d80a101af) (w 0x118c01887f90992 0x209c02d88290966 0x6e03680a50156 0x12ec05c816101ad)) (q (w 0x118c259801b0996 0x16c41480ab104e 0x6e3fc8031014a 0x12ec050810d08b1) (w 0x14145ea40318996 0x41c3b980990142 0x6140188bcb08ce 0x17842ff405b972a)))))) (q (q (w 0x1bd440e88330542 0x141405083810eee 0x207c1a6853309c6 0x20ac1f88bcb08ce) (w 0x27b441686770036 0x1dcc61485c1106a 0x2e5402d8371023e 0x16e018818508ce)) (w 0x1bd440e8d1d1065 0x17ac229883509c6 0xfc402d83210216 0xc623381850062)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,67),(4,123709488275657),(5,139103322054813),(8,163),(9,119860593524869),(11,2150170653798176453410861072367660),(12,119860593524871),(13,1876008),(14,119860593524883),(15,702641815212294172),(17,1744936),(18,1955499002945951924229),(21,5704687621),(22,139649050722388),(24,1013428127148515368),(26,9408965508355497230498),(27,76170443977821177584451724),(28,116561655931021),(29,9445872502344801230877),(30,8523849836),(31,9445746394417000456352),(33,14647097636781151133702),(34,1324114368627269641),(35,15089756444153048276996),(36,15100207189),(37,16980287575),(38,172884213976857686100321507099853728612424),(47,522468140014272531),(48,52),(49,4612235521360111845453),(50,609136323133350497794323972231),(52,633901772974213054938485366824),(57,468425493705203782),(58,68726725189661),(59,9371648620262064889941),(61,7969925795479465107591),(64,63775634268196),(68,67103315993876210384027793),(69,37783211944467714426535965),(70,631425288912419899384035377314),(71,68010047270111171421732997),(72,65289632116567778966773893),(73,7969714102104635875461),(77,623988277988702335302706036880),(78,15033425960),(79,563003285574385741),(80,119860593524776),(81,1044961016020738133),(83,140202833731774),(86,262470492369517729969126883367),(87,35737148137504),(88,9335065933273747816608),(89,76473007712841929865994260),(90,563017579560869933),(91,807168341448901064183173947460),(93,127008023134409),(94,8781695140107338227888),(97,8302034753247283642513),(99,9076811514592278274198),(100,3099179117818564100100),(101,8301940144665397461127),(102,8275485593014081778220100504617026),(103,8052379083746471807875246555832326),(104,8523409190180960895040),(105,9445881522747592106068),(106,572010485164662857),(110,2535588431865418743148354898239520),(113,16979255381),(116,9298167937124358914088),(117,77078097834468499038855368),(118,7969961802832651796612),(121,9003024536647970824339),(125,8117540287063193264261),(126,116558702747783),(127,69826371108911),(128,123709958054098),(135,972895726811005060),(137,309520072249187610122347094045),(138,1153045214430683343),(145,68010268680586249578455185),(146,15369674953),(147,9445881507353825239200),(149,986374640124461203),(150,77380661434350473959882838),(151,117112150016204),(156,50583239565341),(157,1108012517094449353),(158,15053115179580162408514),(160,2150175607069564678944540112306220),(161,9445881522748464136354),(162,1148548762098712766),(165,9408852909568586088608),(166,36875705900513246224834593),(168,102266460979345),(172,127007083225174),(173,1153045214564786336),(175,8781713156154913759408),(176,8043748802220925706402),(177,69521647351997886754103337),(178,262470492295739760873408970758),(179,127008962699471),(180,9408979005958091751510),(181,9335065932723589333078),(185,963849490866380833),(188,4685968447862754123823),(189,1040450275608510599),(191,140203236450505),(192,69827377356839),(197,15089819494550180372486),(198,1144053409075953751),(199,68727262142555),(200,38387232150448702736736333),(201,53332488618063),(202,118210252128422),(203,6612357717889013334045957464637512),(204,123709353918621),(207,110621398517237324282839118),(210,35667148993257142550298631),(214,9408852910117939150934),(215,11544076420),(216,9002997515050206601364),(217,29140346839060),(219,139103523487844),(222,314473646569884865102522949700),(223,633902378433319108630298624204),(226,572024229798355023),(228,123155772334176),(229,4990042280206309517741330728665222),(235,68725651185700),(237,1134990129024237692),(238,1044962122311327879),(239,1769972931565568044),(241,1139536064413335652),(243,436884902143926289),(244,64080447601127274584899666),(245,12685009052),(246,138552828133500),(247,121504424427571),(248,3726625148993387438100),(251,562985691106353184),(252,38388006927186405009727526),(254,141304223498304),(255,436895898267099168),(257,9445746394416463192209),(258,1153052362061512877),(260,9408884439714115485872),(261,1071984268623061157),(263,65289853135172510507507753),(264,138554371768461),(265,76471494859125663271723153),(266,1139514620446482479),(269,1315893708569132548068715563213403113769811972),(272,4021840607618468773892),(275,53332488675393),(276,1035946126091026566),(277,123709421158464),(278,1148538315999994006),(279,62871743399174749788635270),(280,140204712845519),(281,13825794191),(282,633902378470230605124483653782),(286,1139532215585316928),(294,876630),(300,77078356129417375983075356),(301,4686036001855554265096),(304,7748474768760792842387),(306,3557064724),(310,14647246270964299276292),(311,4990042280206309504225031604060308),(312,8302016735550037934284),(316,1148544913472413897),(318,140204712829133),(319,1099008066954502340),(320,1153061709118496958),(323,1148557007093473442),(324,1013427027905683604),(327,1139514621251829917),(333,1013427024684040328),(335,990910679572619397),(341,1139490979067232343),(342,68725651185684),(344,19275956097152051163223448050393677844),(347,9445881507353757843618),(348,15436791927),(350,69823657410009289765077124),(351,1144038014773264510),(352,207989946379853442644585889798),(353,8560248631284561641617),(354,468412297619251205),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(361,9408979022453182972091),(364,4280099535395781509125),(367,69827377242135),(368,1013427578130890780),(369,9445795941160532385968),(370,11953940565911115702276),(371,1035951623716372582),(378,1031444175261311109),(380,468430991934496847),(381,123708816728197),(382,1026937276964839556),(384,9335065932173967360145),(388,37783285817035493674246214),(391,32947139744644019507281964),(392,116558367064148),(393,309517049934625060001749147689),(394,2150158270771006118245676999884844),(395,105016045478050),(396,7969961827575354916999),(401,8449599695888791928980),(403,139103657705574),(404,5172571586936033450239025335820386),(406,631424986976031819071848169606),(407,1035941177416278150),(408,68010194893611054184792209),(410,17047404663),(412,69827377619015),(413,436899197472735261),(419,77380587552798587014054061),(420,9335007374925397393436),(423,1751958533525987372),(424,1044962122311213191),(426,74357940935342691024519315),(427,628933389016735290321900470288),(432,59926940852244),(434,140200551743650),(435,954848891298914397),(436,3837314620635906121735),(437,15053020595190753755202),(439,923326993851793540),(440,7969898751339095310469),(441,2150098845719447346883892655210500),(442,932334193106534532),(444,53332018634781),(445,986377388634980484),(446,4353900032388126728239),(447,69827377635407),(451,139103255052384),(452,68726724927539),(454,140203236565158),(456,418863904819781661),(457,8449622214436684669076),(460,69219305198682468769243342),(462,42540427866933579254128202743440547976),(463,5172623585254309380679531505172630),(465,66800826302577616448790664),(471,968378385436033159),(472,139102583947328),(474,68726724927508),(475,563017029201076269),(477,38387453479846891496267846),(478,1008885487811174433),(479,1139528367697264668),(481,53332153114644),(483,4381522934052738601692297142878353),(485,995412629462950021),(494,3984965149814021595209),(495,1008892638194090080),(496,101553347930352102320373776),(510,76473265967258962538922144),(519,1648386740299874350),(525,38388006918186353922916405),(529,77379554490087314836422684),(533,139103724937380),(535,990910679573102740),(538,2353021977261596608880445774528518),(541,17614360203194986091019809019274780693),(544,51682885550102),(545,572013783363952705),(546,571993587560425658023180025988),(547,1153060608667254972),(550,76473561142190688398115016),(551,140203236532443),(553,999917878962077846),(554,5755956176876042977333),(556,1013428127551529110),(564,4612172464368526991396),(567,3726571094802407170056),(569,9298172442926567243900),(570,4575283464424686755886),(571,802216581217963559589350285382),(572,123705863176220),(573,20273120547288234065272001951097569324),(574,1139548160047980764),(575,20771337609746077662833545067477958688),(578,77380661366789332052598982),(579,954873078943883304),(580,628947897159993720095716720790),(582,982955826953629079724622422086),(587,8322211925),(594,436891499951816733),(597,141302344679488),(600,10134519894),(601,1031448024156020871),(602,2515281262251981731506388558430236),(607,4612235521357964099629),(619,574474001996506921287833665669),(623,633901470742785173434417152207),(624,4686036001855420047430),(626,4686036009553142407215),(627,1139534415615606868),(635,140204712960188),(636,522464290582994973),(639,123705862881296),(649,257522056647699684106539704326),(655,9335097462319832735945),(661,544758907139085354416674603140),(662,9408879935014238273736),(668,554003234286264358),(670,122610378350624),(672,140204712976574),(674,15436906723),(676,572024230804725807),(678,4612208489316315996228),(685,1013431426018943123),(686,3837386678229943779335),(687,1153061708313092311),(690,1134987380178100348),(693,77077544427583856064520274),(696,8389607531),(697,125907840344228),(698,89618654216292),(699,563005484932964393),(700,4362412049),(703,9371959419221404950654),(704,35667112162827638801768480),(709,1026935627428962436),(710,3837377681477190885412),(711,572025879535558743),(712,68726724976693),(716,563003284903239712),(722,1135035214705164388),(729,262472305868950137102397882384),(732,53330676359185),(734,3837251565841264443409),(735,1108012517295775942),(741,1040450275608535175),(743,1639378441399271468),(751,1153047412447191216),(756,1648378493358686254),(759,68726725238869),(760,1182081069604079713180101155827970467391127618),(762,77380661420849021664755887),(763,9408884439714182652111),(764,1148545463832322223),(765,1144045712428351662),(766,9335178535360335151292),(768,4686036009553343733807),(770,454910296508121096),(771,463926292795170823),(772,972894631259349149),(773,5192928284428498133166724539195554),(777,3984965150914137202761),(778,8389492828),(779,9445872507300859060397),(781,562979093835259945),(783,4949492321115697447272464794386473),(784,69825297104947),(796,1416263397510015113272272336360687254958055490),(800,1004371442890612801),(803,2150158270771006118245676664299552),(805,1040453574143320214),(808,4095636594410358423596),(813,1148544913673625776),(817,123709420118056),(823,4538394495273078022217),(829,633901772974222062693402279976),(842,436896997912944672),(843,468400752277233669),(848,1148555905367113890),(850,1144052860663316666),(857,50583239565332),(858,9076653866060902113415),(859,563003286044237856),(861,69823350833199),(864,6612657301796372035301741402112072),(865,534855084150575988102627770513),(866,1130533264211607716),(867,70126146709430938404036629),(868,463922444504735766),(870,1153061708313116883),(872,609138438975003871660595593416),(873,1099005318041018564),(876,4021858611570007154696),(877,1153061707238965410),(878,1099004218328064201),(881,923326994590113926),(884,110016861793418370311692329),(885,15435898944),(886,13429792702690895503404),(891,8560320643241886785589),(893,495452590436827177),(894,8275532635339926829490472726577196),(895,563000536660877332),(896,1751958533056086060),(897,17114325164),(898,1842008532686258180),(899,3984965149814021595204),(900,9371648620261259255829),(901,3837359656632179826705),(902,68727664812117),(903,140204712960220),(904,963856087936147489),(905,76775349870719781553152165),(906,1062976521022120100),(907,9445881522749001294014),(908,287234128083636945251157049350),(909,7674624745370176069774),(911,1148557009107083426),(913,12684927108),(914,127008694264015),(916,85768417050657),(917,51133398310982),(925,7674566190327676338225),(926,3252519),(928,1139534415615606848),(929,130300517498933),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(937,3350833),(939,14499618272979467206722),(941,1148557005885292701),(942,8560257638483816398993),(943,4280131070491999150116),(944,3252549),(945,3318085),(947,139653010940109),(951,1148557009174118615),(952,14942340130748496445506),(953,80273342496808),(954,14610298737421724516418),(955,69826907979835),(956,1099008066954502308),(960,3318097),(962,572010484829118496),(963,1639370194458026028),(965,3837251556495415623687),(967,1026900988382969956),(968,29140078370836),(969,900800198816596040),(970,954843394345042004),(971,80273342496832),(973,1134987379439861884),(979,1143994578694602878),(982,963850593599782998),(983,1035908187637710950),(984,1008886589873487968),(994,3984965149811403989012),(1001,414377899861377029),(1009,10134519872),(1016,1148538315932745878),(1021,9039863975001919627396),(1023,122060287959250),(1024,6510092336),(1025,122060220809417),(1026,567041827846159105533728432178),(1034,3800484189480675614761),(1040,4280113054991763546148),(1053,468429891147571241),(1061,46733808017437),(1065,127008694149255),(1077,125357748199465),(1079,2353021977261153855499127815716868),(1081,2353021977261153855499129225117702),(1084,38387748699819012279222310),(1086,14899929301),(1087,125909182521477),(1088,13221855397),(1090,108312768209028),(1091,1148557009711014095),(1092,9445804950009323200717),(1094,140202833797265),(1101,3837377677628094717993),(1109,69827377872990),(1116,69827377856604),(1127,127558852821167),(1135,1148557008301646014),(1137,68727664771125),(1139,463922444504809545),(1141,572025880072405054),(1143,68726255427661),(1145,9445881522747256512685),(1146,66498963579883003948712076),(1147,9445881522748330311893),(1149,9408839395470833500310),(1152,1067469668241670228),(1154,4353927054535982620742),(1157,4362469405),(1161,1148557009576755388),(1162,119303454752840),(1163,119303454769224),(1165,9335151505515361149124),(1166,119302649348160),(1168,572025880072536158),(1169,9335034403677772824780),(1170,7933005284632488460420),(1171,9003056068993060733060),(1172,1139528917520589001),(1173,68727664902197),(1174,68726725247029),(1175,9445881522748867313852),(1176,68725986992196),(1177,9335097462319832735908),(1178,1148557009174143191),(1181,1153045214430568608),(1183,69827176415294),(1184,262470492037476332793191841836),(1185,563017029335531597),(1186,633901773380059439514267467926),(1188,8523358240),(1190,70125667499474967975755911),(1192,1153060606586618013),(1193,414377898519330836),(1194,88521222914112),(1196,572022030372397118),(1200,9224371956933029240979),(1203,563017030140600349),(1204,55528894308372),(1206,3837386689776091471910),(1207,274854729019115366590001463342),(1208,68725181423645),(1211,9445881522749001547998),(1212,68727262249019),(1213,2150190453584585897409895756611588),(1214,9002970490152766119957),(1217,572010484829143110),(1218,9445872500154771898583),(1219,463926292795432998),(1223,3837377660034230853670),(1230,8412616064271777267732),(1234,1130522268155822230),(1239,563009334029361220),(1240,8389361747),(1241,68725651447876),(1242,382843355278901268),(1244,887272903971323924),(1247,63775634268180),(1249,9445881522749001547966),(1250,62870636653085369849487502),(1256,1139529467276443805),(1260,554007631661555782),(1261,66498890031568349148127273),(1262,68010194893611054185111712),(1263,572024230804963393),(1264,69827377684545),(1265,9261238420729274294334),(1266,118207835963539),(1267,9445881510651621875888),(1270,118761685827731),(1275,572025879938113565),(1276,69827377668125),(1277,314470321470415540720478142508),(1278,15436906601),(1280,77380587521266241387438240),(1283,9445746394417134690464),(1286,8523849820),(1287,117654724190272),(1289,8707854109071897624645),(1290,69827377741886),(1291,572013783632502857),(1293,15302459497),(1294,126457259827241),(1295,16913170549),(1297,463918595878494230),(1301,1040457422433992870),(1305,8301827554674377588872),(1308,1139534415213011092),(1311,157908300264026684373581145366796356141092),(1312,77380661402821425928437922),(1313,2150158270771006118244577152737324),(1317,14942340133497879494722),(1318,1148541614803321039),(1322,55528894382121),(1323,68723033915428),(1324,46733808017428),(1325,9445881522749001416894),(1329,53332488708128),(1331,53332421550112),(1332,522470889196527684),(1333,572010485097603104),(1335,9445881522747390746814),(1337,238717721037144073),(1338,119860593524800),(1340,140203236565190),(1341,69826908004411),(1342,16912384107),(1343,53331616145440),(1344,1103499020117516429),(1346,4362461201),(1347,68727262117947),(1348,572024230804594735),(1351,752705931634138946563052240912),(1352,17614238548355979832402798062946484240),(1353,37480722203628425615786028),(1358,262470492148165809933201719312),(1365,1148557008100319422),(1368,727940178934488086356751859717),(1369,4353900032388327940143),(1371,59380540940324),(1373,35667149065323536439697440),(1380,69825297129531),(1381,141295700901952),(1384,1148544913740849353),(1388,69823350923296),(1389,1148555359436914878),(1390,108312969494662),(1391,4362559520),(1392,20605386951702276787986697789051879460),(1394,563013731270139949),(1395,5172623582532897679568863211782182),(1397,60480052568102),(1399,1031444175731146949),(1401,972895731106521223),(1402,8523358237),(1403,887266307975061545),(1404,468429892288651341),(1406,9445881522746249461917),(1407,9445804952206936744081),(1416,269902968788186869195566759980),(1418,1153049061915754605),(1419,8389353557),(1420,14905446628855839596585),(1421,564563529583925776382690467982),(1422,3099179116718851145732),(1423,981902380337037398),(1425,9408879931166014644374),(1428,113261375807631),(1431,563003286043754525),(1435,1139534415213011140),(1438,999917878962102407),(1442,66498484090639526938181777),(1449,4353900032388126875727),(1451,53332622778385),(1452,123709958054086),(1453,9408947490108965724358),(1454,126459138875433),(1463,77380661366798127675728034),(1466,1153060609606852828),(1469,4990042282926429514369593045598345),(1471,9371594577064388534304),(1479,139103322153120),(1481,69827377766485),(1483,53332153073729),(1485,572025878461734974),(1486,9076770979996407218326),(1487,1153052362329686097),(1493,563003285842878496),(1498,8449631216137508806790),(1499,68725986992195),(1500,16912982191),(1501,9445746397716005183689),(1503,9408852909568585629841),(1506,1153061709118496990),(1508,4362584093),(1511,69823350833169),(1518,46732801359901),(1519,1139536614907412668),(1522,4058752127208505663561),(1524,53332622876701),(1527,9335065929974743187604),(1528,9076770979996205965462),(1529,9002984002601856114836),(1534,53330676531248),(1537,139102651064477),(1538,69825498677277),(1542,77380661308244735987212496),(1546,1013428677844263047),(1548,1148544913942175945),(1549,12818587713),(1554,9076798003793396162695),(1556,127008023060627),(1557,7563957791726800871560),(1561,53330676416541),(1562,53330676531229),(1564,1107983376009314367),(1568,968378385436033174),(1569,6510092350),(1570,8560262140434176311432),(1573,123314344747336099095494722),(1583,9445746396616023679136),(1584,954875284611965093),(1585,4362469423),(1586,1153060607593250989),(1587,1153045214564909201),(1589,69219305180665321144688788),(1591,463926291520200745),(1592,454910296507981865),(1593,3557179412),(1599,1139532208202579996),(1615,139652338819167),(1616,1144031959606591520),(1619,9408852905719624155286),(1621,6375874583),(1628,53332622811168),(1629,8523620417),(1630,1144037465621504206),(1632,262463237744553761983627837444),(1633,35667149065323534828773383),(1636,1026938368556441637),(1639,1008926177124515936),(1644,122060287959187),(1645,9445872504003733618864),(1646,8744747577974843482260),(1647,8191327264454791561351),(1648,572004986935435337),(1651,7933005263191206428817),(1658,563003286044188737),(1660,120960574890117),(1661,35738288988177),(1666,66498963746517840032841861),(1675,1013431426018943040),(1678,69827377741889),(1689,2150190453584401461496005454520324),(1692,534850247008262334054359171206),(1697,76775866181380616597323926),(1700,14905446628855839531040),(1708,1139534415548457120),(1719,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e233810d06e1 0x75a036c0310139 0x127c49689310aa6 0x30944b087728133) (w 0xa3a04ec67f0a1e 0xfcc2eb89510bea 0x8c402d809d0142 0x26441986ef0d32)) (q (w 0x1b441a867f00c2 0x20ac01188250ff2 0xc441484670036 0x1dbc3b486c080b7) (w 0x127427188330eae 0x20bc2938525093e 0x209455d8439103e 0x6c415853f0046))) (q (q (w 0x103c0cb406d8ce6 0x2763ab87690f46 0x299c55d806d15f2 0x27f429f8673150a) (w 0x32ec41a817f105a 0x5b40c1881d0f7a 0x209440f882f00b6 0x10e400d882b0046)) (q (w 0x16e01888290666 0xf5c5428a670139 0x14fc339852715f2 0x20d40bf882d13fa) (w 0x209440f882f1976 0x10e400d882b0046 0x2d4c548406d8666 0x27f4339852715f2)))) (q (q (q (w 0x8c412881f105e 0x6c415882d0a7e 0x2740bf8834813b 0xccc0bb806d1976) (w 0x16c247806d903a 0x1212018c0311052 0xb6202dc1610be6 0x1fe43ad409d81ce)) (q (w 0x29bc2ec8702814b 0x284260850f088e 0x1bbc11880a512a2 0x28449888328143) (w 0xc400d882b090e 0x20ca050c023104a 0x29601188251726 0x1da43118639016d))) (q (q (w 0x2a4c3ab86130aaa 0x1e72055c49d0cc2 0x155418285cf0086 0x6f41e98623067e) (w 0x2ae24e86610156 0x1c1c06a81911525 0x296441081a70156 0x19c421c881f105e)) (q (w 0x6c415866114d2 0x286c0308023104a 0x208c00d882b090e 0x20d405286a70046) (w 0x19ea050c0310142 0x1bd40c28465130a 0x6c50d40a59066 0xd141d586048157))))) (q (q (q (q (w 0x20d4285814a816f 0x614232862f0ce2 0x1aa4131848f083e 0x208452c89b30a96) (w 0x121c4128661135e 0x20a400d882b0046 0x18401880ab0142 0xc60508829014a)) (q (w 0x28601188250cc6 0x20a424f82271039 0xc441384970142 0x3a2018c023104a) (w 0x12b407184390092 0x1f6c0118825092e 0x1a440e40a18062 0x1a6050882708c6))) (q (q (w 0x198403489f71065 0x8c412801b1056 0x209a034c0310fb6 0x19cc19480a1021a) (w 0x9e441689fd0a7e 0x20ac03488350a16 0x1a605088270036 0x1f6c33084f900c1)) (q (w 0x6c41584870062 0x1a60348023104a 0x29a40fd81131525 0x149c1e983d90b1a) (w 0x208c24380ab07ba 0x6c4158661103e 0x5f401188250942 0x209a00dc0310fb6)))) (q (q (q (w 0x209425080a100da 0x6c01887db0046 0x1a640e80691052 0x1bcc41989f91069) (w 0x1f6c01188250dea 0x6a034c0690062 0x1a441484a100da 0x1f6c0118825103a)) (q (w 0x6e05088270062 0x1e2a011c3f70185 0xcbc4a240318b4e 0x1dd42d9848c80d3) (w 0x179427e83ba80db 0x10844df40a186fe 0x29fc0a040a5950e 0xffc10540ab88fe))) (q (q (w 0xa1414a40b98b5a 0x3562cb86128187 0xd1419f8021008d 0x22bc07188bc8043) (w 0x9f41438b1e808f 0x107440580d31226 0x34e37a8669098a 0x22f45ba868913bd)) (q (w 0x216437a812d066a 0x38e266871081af 0x35e271885901ae 0x4b445e894910b1) (w 0x35c05840e98dea 0x5ca058c0e907ea 0x2c458f83fd02a2 0x202c5ba869b0d3a)))))) (q (q (q (q (q (w 0x3a42e888590dea 0x2c642c80e901c6 0x2c6058816d01d1 0x6a06bc1891275) (w 0x6243e580e38af2 0x5b44a488bc81d3 0x2082069cb8f01a6 0x18445986551992)) (q (w 0x34c45082d70b42 0x34e05888b31122 0x34c0b580e91ab1 0x3a4340888681d3) (w 0x3a457a88bc81d3 0x34e069800b0fd2 0xc641ad85af05f9 0x196324806481d3))) (q (q (w 0x44e4358a2b1439 0x125a090c1590889 0x168c001412d8a9a 0x228a0a0c78f0f2a) (w 0x129c30a414b89de 0x5862ea860e82b3 0x5ae26784bd0031 0x119c21c8c290241)) (q (w 0x5ce0d184688243 0x2c7a0c8cc710035 0x3220cbc483099e 0x6641884027804e) (w 0x414084801f110a 0x3260bb83bc803f 0x6a63e580490f91 0x6ae2588049003d)))) (q (q (q (w 0x1e4a0f9c6c50d95 0xaac3d684670322 0xaac3d680ed0f1e 0x7ee23080ec8323) (w 0xaac3d681910f2a 0x82e333891a8323 0x3032112c011058d 0x63c35b42378de6)) (q (w 0x9163438c38847f 0x4402581fb0f59 0x32ec3cb41fb8f36 0x15a439184f70f4e) (w 0x89416686670ba2 0x6443cd42498f36 0x3b20c8c2490022 0x248c0c887b108ca))) (q (q (w 0xdbc3cd837b03f6 0x6b20c8c01106ea 0x16ec2b841ad8a16 0x24e0c1809283f7) (w 0xc62040c65f0101 0x199c226424988ce 0x9d633c84e48497 0x84a13bc6790c01)) (q (w 0x1bcc15b42138522 0x3ae33f80ea84f3 0x125a142c5b5061d 0x16dc4b74287962e) (w 0xa562da8b10851b 0x272153c4670d85 0x8740bc409d8cca 0x96070802482f3))))) (q (q (q (q (w 0xe72155c00f1a09 0x1a2c2a442b78892 0xb560c183c6858f 0x2da16cc6ef0c15) (w 0xc3405040b78b42 0x13633c804c8143 0x182176c465021d 0x34743d341918322)) (q (w 0x64467a87b1194e 0x138c3cb82cb0592 0xb2c16484b108b6 0xbf634387950872) (w 0x298a187c6d90079 0x16bc11443118926 0x1ec2114c2fd0b52 0x64407686f708ca))) (q (q (w 0x184493866b0f2a 0x3b616682250452 0x217442a812510ad 0xbf61c48a568453) (w 0x114218cc67d16b5 0x1eb433f84670c82 0xb2416581910006 0xc742ce801a863b)) (q (w 0xb2418c87af0f2e 0x1654107431d859a 0x11b43c780610036 0x1ebc18e8795024a) (w 0xb240c882cd0632 0xc662538b1c8593 0xc760eb897d04c9 0x169c3c781250f25)))) (q (q (q (w 0x83c3c743298b46 0x1eb4230801101da 0xcde00d83290322 0xa40d283190f61) (w 0x994316825708d6 0x2954107883b0aee 0xa620e81910346 0x1714496897d0769)) (q (w 0x19ac18e819b0ad2 0x4416580290f1e 0xca40c882cd044a 0x18419b86750036) (w 0x50417687ac8053 0xb5c49841418a8e 0x1e9c2ba82c8844b 0x16742d387931726))) (q (q (w 0xb260c880290f2a 0x3b63d6801101d9 0xa43ca82c90006 0x12407642c98f1e) (w 0x1e543c782c90f62 0xa40a080ed8052 0x50404c87b08283 0xa43ca819101da)) (q (w 0x692014c01b00c2 0x3b613385130c5a 0x149c1d6818f01b9 0x195c02f40dd8a42) (w 0x5060c38a3280bf 0x2bf20c3c49f1259 0x292c3a4418f8dde 0x31402980c08323))))))) (q (q (q (q (q (q (w 0x40378ab080a7 0x223a000c73d04da 0xa8420d406f8096 0x3161e580fa8183) (w 0x114a07dc5a3041d 0xc7c3268649073e 0xb26086867f0176 0x8b2094c12904c1)) (q (w 0x14443ff422d821a 0x22c4208822d199e 0x3ec463422d9146 0x19ac45f80611806) (w 0x6c07b841117e6 0x8b645188b1045a 0x98626882f3085d 0x6ba165c7fb085d))) (q (q (w 0x16bc62242cd8e26 0x19424442e985d2 0x196341817b0656 0x2e720bdc4110395) (w 0x231a02ac05500b2 0x216c21c838713c2 0xbb62d1898e8397 0x216c00d823b18c5)) (q (w 0xc761c688be8633 0xca65118cab11cd 0x29e42ea86a10659 0xe340e081c30e2a) (w 0x10e440683291182 0x72c464868110b6 0x2302196c1251126 0x2324139838d0652)))) (q (q (q (w 0x2c72139c85b0396 0x9040fb86970722 0x20412b838f050a 0x69452b82fd03ae) (w 0x169c139832d0336 0xc642a381251126 0xe1c463885b0cea 0x9ce00d88a30872)) (q (w 0x95c16d85c91981 0x5cc48a81a50102 0x3ec0d18a551076 0xc6446188750b46) (w 0x10e41c388c70cea 0x9cc45f432d9146 0x11da139c01b065a 0x230450e8b53061a))) (q (q (w 0x1c543b887631126 0x17141c7879f024a 0x1ac4376819b117e 0x295c30d8a551256) (w 0x18b431286290816 0x230c43a88a304e6 0x231c32986750036 0x11ea139c439070e)) (q (w 0xd2131c19d04c6 0xa140e081f50d42 0x203435482630102 0x642131c8c10ca6) (w 0x98c17e8979033a 0xbfc254843f09c6 0x17b41c68a791366 0x167445f88c10d8e))))) (q (q (q (q (w 0xc20285930b46 0x2324461887504e6 0x19d400d83190396 0x10e41c388c70ca6) (w 0xe3c142419180c2 0xed415689bf0346 0x64403082650f22 0x231c18c86530036)) (q (w 0x1aba0c8c439070e 0xdf400b41cb8c46 0x27ec36b89051242 0x5e34586770a7e) (w 0x197c2e481a70aad 0x82e2a1820a834f 0x2954575843b12d1 0x230c43a88bf02c6))) (q (q (w 0x12f445142639182 0x7d4131870f0076 0x2f142f186db04b2 0x2034287855f14de) (w 0x22fa12cc699070e 0x39413281a30076 0x964667827d1146 0x1faa01dc3870462)) (q (w 0x964667803b031e 0xe1c118880d00c2 0x96600d803b918e 0x12f4131c13910ad) (w 0x1c3c11e87df091e 0x98a139c0610462 0x123c1398a7504fa 0x8c4387823d0fbe)))) (q (q (q (w 0x41c3f8426380c2 0x41c47d4273865e 0x1064287827308ce 0x12844a941078ada) (w 0x217a139c1a301ca 0x1a642878bc5020e 0x63c3ef41078462 0x9f4030885704e6)) (q (w 0x217400d810714ea 0xa400882630462 0x43419787f0820f 0x8c428784171006) (w 0x1f7c139881c855b 0x9f442e885705fb 0x8c41568013031e 0x63c17e42ad8022))) (q (q (w 0x217413e885700c2 0x17b42af801905fb 0x5ac47b430d8462 0x1f7c11e823482d7) (w 0x17140b5885704e6 0x6c0d18111156e 0x8c442e830d10be 0xa2088c2630022)) (q (w 0x4e0098019003a 0x183a00ec4c90972 0x5ae2fd861704a2 0x29d211acc650db5) (w 0xd1c440423d87ea 0x5ae0f5816a84a3 0x3ac11b8a4d08e5 0x293411e41eb88ca)))))) (q (q (q (q (q (w 0x3ae23280eb046e 0x137a11bc1390fe9 0x12cc014423d87d6 0x16a4444427390fe) (w 0x236102808c861b 0x16c218cc5ed0412 0xfac2f9861102c2 0x12dc283853682c3)) (q (w 0xfd42ed860e865b 0xd165078856866f 0x820c8c1911161 0x2372010c0df0842) (w 0x63c3f241fb83f6 0x2b7c05543478022 0x3721a6c2b50432 0x64a06ec86d06ce))) (q (q (w 0x1bbc12c419387a6 0xa5c5e44353918e 0xd7606981ec86b3 0x41a1b1c4cb0025) (w 0x2b2c1318111055a 0x8d2083c6cf10ca 0x1d6c009850f0982 0x4463778231031e)) (q (w 0xed20c7c2310039 0x37211ac9bf050a 0x37642b87e702fa 0x2b7c15a82f91485) (w 0x32e40fb82bb0d6e 0x22a40a58177172e 0x4a156c8a310da 0x4426584bb00b6)))) (q (q (q (w 0x142c3798bbb08c6 0x1d603a82e080b7 0x37650f80dd1159 0x219219dc17d0675) (w 0xd9e42a885d044a 0x24ba1b7c24b0e1d 0x19f4377871f05b2 0x157c53a42d98bda)) (q (w 0x2194565823105fa 0x4a17ec5ed0d9e 0xc642fb837587ea 0x1bcc2858bc50c86) (w 0xa646a44319889e 0xdf60dd803086f7 0x2d1202fc0df00bd 0x10c437437f8306))) (q (q (w 0xb240e1822e8087 0x1f0404b8467010a 0x1c32117c7df10aa 0x16ac28f42c98d1e) (w 0x1a5c3e943838a86 0xe262cc80aa870f 0x299c0ff8a7f0ee1 0x1f94088889c83ff)) (q (w 0x39c16289b48723 0x20041a942c58342 0x5a60b481ec872b 0x21621cbcc3306a5) (w 0x1504083c497020e 0x1b3c565825910ca 0x18414b839504b3 0xf7c6738892872b))))) (q (q (q (q (w 0x35ba1bec04106fa 0x6521cdc29d0086 0x186c0e78253036a 0x6d418e4195833a) (w 0x224c035803108de 0xdf41ef88c119ce 0x4340ca839b0082 0x5b40bb80c90fd6)) (q (w 0x195c01582bb000a 0xe5400d8971052e 0x22fa064c439049a 0x23040cac8931832) (w 0x3242ce85a70b46 0x20040c8801b1002 0xc7636e80128193 0xa52064c0c900c1))) (q (q (w 0xe2c0ce82210326 0x24c458b861503ae 0x141bec49f0056 0x21521cec49f0aee) (w 0x217c1cfc85d1832 0xe862ce85a70b46 0xe76030839d0035 0x263c0ea821f0089)) (q (w 0xe741ca40458346 0xa12064c0c910b6 0x1e1c30a421f8716 0xa121cac49f1262) (w 0xe7635886af0952 0x224c45f8c190321 0x1b9c3228100875b 0xa5c379867f0a16)))) (q (q (q (w 0xd741dcc0c90767 0x86a1aec0c90092 0x1b9400382e70bc6 0x188c16280430502) (w 0xe7403086890c3a 0x21c437982970cae 0x6c06486810092 0x1e6b7829d0532)) (q (w 0x263c02281bb0735 0x35bc39e8061013a 0x6c32b8871049a 0x9341ae83b9000e) (w 0x232003c0c90092 0x17b4140865b0b5a 0x2162022c3fb0de6 0x32400380490766))) (q (q (w 0x190c34f831c800f 0x1b9c5ae8a1d0c66 0x4433f850b0632 0x164c05386f30036) (w 0xb9c0228890811b 0x442ce85a7011a 0x142c52040458036 0x2162046c6f30cfe)) (q (w 0x36401b409d81a6 0xb843c884cb012e 0x5b40b780610352 0x6c04e82bb0af2) (w 0x1bcc36d81ad10b2 0x11400381f5011a 0x4414b80c90092 0x2365fe8352800f)))))))) (q (q (q (q (q (q (q (w 0x182064c0070565 0x25ec57340d384b2 0x127c02f82c50592 0x93433f801b00c2) (w 0x187a10dc8510006 0x1ab42d4838d0b8a 0x1a9c32b801b06ce 0x18cc3448ad1093e)) (q (w 0x217c2f68adb028a 0x324069885b0436 0x25ec176837c8437 0x127c02f82c50592) (w 0x1c140da803084b3 0x64c1b386fd071a 0x8bc1998225070e 0x5d41e8825910be))) (q (q (w 0x17c290851d02da 0x214424f806112e2 0xc126801b10b6 0x138c06480d30d4e) (w 0x143c28880130702 0x96442f40318436 0x232069c01b000a 0xbf4083408d800e)) (q (w 0x219413180610022 0x234565803b020f 0xdf2046c01b0d9e 0x34c5918855044a) (w 0x2edc001824d021a 0x1ac0b240d38036 0x34e069806082cb 0x5d42ed8aff0f81)))) (q (q (q (w 0x4c37086df06ca 0x14841e8850f0a22 0x34c27180110a3a 0x234159885b093e) (w 0x231a018c031000e 0x22c201dc03b0dde 0x1c018885917fa 0x41c42c40078006)) (q (w 0x127c0eb40318006 0x18400d819d0062 0x1e00380c910b6 0x63c5e28bbb01d5) (w 0xc628586f30d32 0x8f4211408d90ca 0xc428586f308ca 0x2164030808d12e2))) (q (q (w 0x1c00180c90063 0x30641b7889c800f 0x2b4431a82d881a7 0x44069886b11a2) (w 0x6c2d185a70b26 0x3ae1d0801a81a7 0x168c42d856b10b9 0x216420286750036)) (q (w 0x324075c6eb01d6 0x336413940c9800e 0x287410dc50b08c6 0x6c2ce82e716ba) (w 0x2dba117c0c9000e 0x17b418c889107f6 0x169c2c98011045e 0x12402286f30036))))) (q (q (q (q (w 0x1c3a003c0c9000e 0x1d22022caab0a7a 0xd6a064c29903fe 0xffc08684671a72) (w 0x1041c885af010a 0x1fd43ea839b0192 0x44157802b008a 0x90411d8247049a)) (q (w 0x1d72022c379000a 0x16bc1ff810d054e 0xec0228c428193 0x6c00380030cae) (w 0x24c4543821e845f 0xd020c3c49f030e 0xe3c14a81cd0606 0x25e454380a50102))) (q (q (w 0x29658b80050482 0xe7402186231985 0x90411d80a50e8e 0x8d2052c02b000a) (w 0x324449421f8952 0x1f343f58673014a 0x195c4b881871182 0x90411d82470a8e)) (q (w 0xec60d822e8193 0xc12680110192 0x326030801b000e 0x61e38087990729) (w 0x8be32b849f150e 0x41e00d81070075 0x2a1c0038ae5030d 0x217a0c3c657093e)))) (q (q (q (w 0x87424f86b10a72 0x1c32b8187042e 0x151c0c3c003049a 0x32442d80c9020e) (w 0x234408887ec8193 0x95416e8ae0842f 0x68c52a883b0c56 0x6c11d8657043b)) (q (w 0x441bc8217000e 0x32400d803b00c2 0x1e040bb83e0847b 0x2a1c47782251632) (w 0x93432b849f045e 0x90411d82470006 0x98e210826484b3 0x22fc0b181a30aee))) (q (q (w 0x6c11e825900c2 0x61a064c0c9000e 0x18424f801b0aee 0x326064810710b6) (w 0x8720b1c37900c1 0x78c0c3c0610476 0x58c3f4875b09ee 0x2164003801103da)) (q (w 0x78e32b801b0006 0x78c117809900c1 0x2164458823b0482 0x6c001824d0192) (w 0x1bbc66d4099800e 0x32411788d88193 0x8ec12087d107fe 0x1bac46088d5048e)))))) (q (q (q (q (q (w 0x16742d18b5d143a 0x8e400d80990b26 0x8ec1174099800e 0x32632b849f15ca) (w 0x18462182970089 0x6c00180070cae 0x78e33382d8808b 0x442d4804503da)) (q (w 0x31c43e740458132 0x279c307834707f2 0x8c42af80130bae 0x1c11c801b0dde) (w 0x874468422f8bda 0x2641238379045e 0x6c11d8657008a 0x2242117c061000e))) (q (q (w 0xefc63882130172 0x1f2c459836502c6 0x8bc0b481ed00c2 0x6c0088247008a) (w 0x17b42b680070472 0x2162022c0030132 0xea05cc003020e 0x11600d80b9008a)) (q (w 0x18cc34f86d30025 0x4c1e880bc8173 0x2f6271850f0a3a 0x2e400985d502bd) (w 0x17e456d869f0d42 0x16a40b380bd0022 0x8e404c85ed093e 0x13a40b240b9800e)))) (q (q (q (w 0xf4428e8343067e 0xe7c2ea860d0326 0x4402f80b906ca 0x93424f85ed0472) (w 0x1c022825910b2 0x16a42a380030036 0x18404c8a7905fe 0x8940bf885480bf)) (q (w 0x96442c809910ba 0xc00d8007008a 0x2041b9405f80be 0x1b1c1a081cd00d6) (w 0x87c37f40b981be 0x65417f802b0172 0x151c2d48a7900c2 0x90411d88c310ea))) (q (q (w 0x98c41d402b90b6 0x2e603081a30aee 0x195c003802b117e 0x22c404c801b008a) (w 0x22ca015c00300be 0x4406981ed03c6 0x11600d85a30b26 0x17e0158099092e)) (q (w 0x17c01585930145 0x28c46680c88147 0x6c003802b0b46 0xeb401580eb00be) (w 0x26401585a70b46 0x1c3c0f5402b8036 0x8dc25d836280bf 0x58402f848f031e))))) (q (q (q (q (w 0x9e400386f30472 0xac10d80110056 0x85c1ac88de80bf 0xac008805f11a2) (w 0x24d42d2405f80c2 0x4402f85ed0632 0x2c40f6405f8056 0xac024805f1166)) (q (w 0x3542d88b1480bf 0x61a04cc5470666 0x17c003801b0cae 0x17b4366810080bf) (w 0x12404688588147 0x63c387408d8056 0x11446c82e71196 0x23402f859d0b46))) (q (q (w 0x11601580490036 0x17e015888d0f8d 0x23632b86730149 0x17c046888d0fa1) (w 0x6c0158007048e 0x1754171405f808a 0x17c02d87ed011b 0x8e4008897104f2)) (q (w 0x93402286f3000e 0x16e030802b0092 0x16c00d80b90089 0x142c37980a280b7) (w 0x9e202dc05b0056 0xc6444b88cb011a 0x164c2ce85a70b46 0x8e400d801100b6)))) (q (q (q (w 0x16e01586f3000e 0x8e404c80a500c1 0x17e32b82b9116e 0x56c04283a30359) (w 0x62402f88911276 0x11437980490472 0x6c12381a90802 0xac02d82e7000e)) (q (w 0x250403380b680bf 0x25e40a088ef05ae 0x84445980750bde 0x183c44885a90b8a) (w 0x17c2f6865b0412 0x1a9c37982390cae 0x22dc120823b008a 0x6a4200804910e2))) (q (q (w 0x1c00d824700b6 0x82417340458056 0x100402285930b3a 0x6c123805b0352) (w 0xc401580070472 0xe22003c02b0092 0xa6415d81f70432 0x22a403081771886)) (q (w 0x228c00388ad10da 0xd643f3402b800e 0xc600881111556 0x223c04485b90f91) (w 0x374008810d0056 0x1c00d88a30062 0xa140e58aba8057 0x160418a40319282))))))) (q (q (q (q (q (q (w 0x2f2405784951566 0x1c3c3f388a5072e 0x22a400888ad0222 0x5dc00d867310da) (w 0x11624780071146 0xa744a085810061 0x22a415a81770622 0x2bc56f800710da)) (q (w 0x6c339865302ee 0x5dc2908cb9008a 0x229c451802b09c6 0x306c52d402b800e) (w 0x1a0400388a30dde 0x11615688a68063 0xac01888ad1142 0x144a018c061000e))) (q (q (w 0x123c38788a50c0e 0x22b400d85211972 0x178c5f28177000e 0x1bbc27186811386) (w 0x2e7a02dc007115a 0x17643e48b9702a2 0xaa4370836503ce 0x17e3778011052e)) (q (w 0x22b402f805b00c1 0x11400d8007114e 0x1c45188a10062 0x1f9a015c0610056) (w 0x17c4508bc90222 0x1bbc2a08977052e 0xc62f6867d0022 0x223c25182990155)))) (q (q (q (w 0x5143448ad10d62 0xaec14b823b15b6 0x21b445481f7056a 0xc44568a1f0bda) (w 0x1c00d88a30056 0x18400388a302ee 0x3b2022c0071142 0x32e4142805b8346)) (q (w 0x52c49582990626 0x8ec14b8adb0d12 0x22a40fb82bb056a 0x11433a8a1f10da) (w 0x228c0158031115a 0x228c0bb80070036 0x5ca022c061000e 0x16b4452860d0b8a))) (q (q (w 0x8e41c4888f1832 0xad415d83f9053a 0x5dc56f801303ee 0x21b445485110a1e) (w 0x16e43e4802b0bda 0x17e003801b1146 0x1e641d589d90dd9 0xc4c1a7894100b6)) (q (w 0x8fc65c852515be 0x7dc15a82bb0476 0x6c271886d1152 0x22840bb8675000e) (w 0xc44568a1f00be 0x11400d88a30056 0x11d2015c061000e 0x1f9c12a890b0476))))) (q (q (q (q (w 0xe2c223875b14aa 0x31bc0d1875f0b8a 0x221c273870f114a 0x1bcc0038011115a) (w 0x1964340801b0056 0x15e444687c8808b 0x17e00d802b000e 0x245424789b10651)) (q (w 0x145c0c48c67177e 0x15e43e4802b0de6 0x80a03ac0070036 0x2260c48c2b023a) (w 0x1b24136815d0049 0x177c45240258ce6 0x1f9c012888f00b6 0xad411c8d6f0112))) (q (q (w 0x19cc45481f70576 0xe042bc87c90cb2 0x295c1608268804b 0x1b24316840d0206) (w 0x80c06b891503d2 0x940b787e70996 0x138c286850704e2 0x145c2bc87c900ea)) (q (w 0x196400d802b0de6 0x17c00388a1008a 0x960308007114e 0x4c19b8317088d) (w 0x150438f814309ce 0x17b434086f3110e 0x1d0c3074045889e 0x1b6c5e2824f0d12)))) (q (q (q (w 0x2f2458e405f8bda 0x18b412b8d6f034a 0x9942e4800105b6 0x5cc02d883b14aa) (w 0xc3433a88a50346 0x142c00988a10702 0x100402f84e30a1a 0x22a432c85790f92)) (q (w 0x17b42b6801b0de6 0x9402288ad089e 0x18400380110056 0x8cc39d82ba804b) (w 0xe34042818302ee 0xffc06e8a790636 0x229401885b90f92 0x223c2ce88a70b46))) (q (q (w 0x1c00d80250b4e 0x113c18680128057 0x228a018c5ed0de6 0x29e418d80310056) (w 0x168c453888f114a 0x6c012859d0b4e 0x1e0038857000e 0x22a012c76308ed)) (q (w 0xc632c802b82fa 0x1160fb834d0575 0x17e0ec82950b21 0x22fa03ac0fb0fd9) (w 0x29fc323408981f6 0x22e2cc831115be 0xa2046c87d000d 0x2bbc191409981f2)))))) (q (q (q (q (q (w 0x11459787de8147 0x10bc57b88d0808b 0x29623080f70146 0x2f24057823b0629) (w 0x9f443240ab872e 0x234288850f0026 0x125405540b1800e 0x29fc24780a50fea)) (q (w 0x237405881770a42 0x9f41c0850b09c6 0x234288850f0026 0x6c2d38005000e) (w 0x2ae107885c814b 0x22c02280f70146 0x138c290848f0702 0x9f400d85a703f6))) (q (q (w 0x234288850f0026 0x294002800708c2 0x784594871a808b 0x134407b803711ea) (w 0x1f043ef83f9012e 0x4c5ab817102ee 0x9f402284e302da 0x234288850f0026)) (q (w 0x2fca022c061000e 0x8d445f80d90cd6 0xa74120803b041e 0x104442d82b50576) (w 0x18432c84610702 0x1c288850f0026 0x142c022801b0b4e 0x8b43f5403b811a)))) (q (q (q (w 0x118442d803b02de 0x114003841d0872 0x182201dc08d0a16 0xbcc44a404588be) (w 0x2fcc21680d912d2 0x28e44e8669099e 0xaec14e829915c1 0x2ec46c853f056a)) (q (w 0x219446885a30346 0x10440518929024a 0x144428780130702 0x118432c803b011a) (w 0x3ec44a40a3800e 0x1f92052c0f704c2 0x4c27180a5165e 0xec04685110a1e))) (q (q (w 0x296051800708c2 0x28c2718b2f00e9 0x11840528609024a 0x234288850f0026) (w 0x1ca203ac01b000e 0x5dc42a40a382ee 0x1c03a80a3008a 0x234288850f0026)) (q (w 0x222022c0610076 0x24a4463845f024a 0x4c003803b1126 0x142c02285110a1e) (w 0xee030801b011a 0x11645783790fed 0x1e9a03ac077115d 0x188203bc0ef01ea))))) (q (q (q (q (w 0x2fc2044c253048a 0xdea046c4250806 0x934621817703fe 0x6c00288670872) (w 0x1b8c0a440a58076 0x233c0ee8039051e 0x199c2a185a904fe 0x1632058c0110bae)) (q (w 0x32ec05240b78346 0x2c4630827e8173 0x92c21585d10cce 0x7cc10a89408163) (w 0x44333819b033a 0xb3c52c40bd84ca 0x123c6258021017a 0x1bea010c49d0922))) (q (q (w 0x7142f283030c46 0x862e88020817b 0x3264fd80ff1281 0x127c42e802110c9) (w 0x1ac0dd81d08043 0x26d419e81d481a7 0x84069818b0366 0x13d453d80c9033a)) (q (w 0x312c24e8491102a 0x19c421c824d000a 0x6c05280bd0172 0x33c0ce80d28043) (w 0x2562067c7750192 0x33c2038691029a 0x29ec28e852107b2 0x1405e802109ea)))) (q (q (q (w 0x19c421c824d0036 0x6745474021814a 0x13c38581d103a6 0x10840c5806b0682) (w 0x13d40cf862704d2 0x312c3b887530f52 0x12742488439049a 0x2194058885e809f)) (q (w 0x5b444d80cf90ba 0x13c27883d30a4a 0x6c0028659093e 0x8405c80a50ce2) (w 0x34e27a80a4809f 0x2e4c290816d019d 0x8402780b701a6 0x86052801b0172))) (q (q (w 0x13e01d8cbb113d 0x1f7a010c02110aa 0xec03a84a11976 0x32ec02240a58042) (w 0x1f7a05bc03b0042 0x11405280b7180a 0x6f2010c03b0042 0x68414a876305ca)) (q (w 0x1ba40408a550f3e 0x1a2c0ec82550b22 0x3102022c4930946 0x3dc3f640a58c9a) (w 0x2e60c18ce6816f 0x4a067c7911281 0xe62069c3ed07ee 0x4a06ac5050a12))))))))) (q (q (q (q (q (q (q (q (w 0x35e2318459018e 0x221206ec0110d41 0x4415e40df8022 0xd6008803481d7) (w 0x542076c0110eb5 0x4415340f98022 0x40600882d481ff 0x2492081c0110dc5)) (q (w 0x440d541078022 0x46008801e8223 0xb3200fc31f09ad 0x16bc17485730106) (w 0x1224324813a823b 0x1a0c233810d0176 0x106408040bb863e 0x119460a414184de))) (q (q (w 0x6e40bc81d28287 0xd606e8034828b 0x142406a84c30025 0x3fc22b40d590fa) (w 0x3b6076891281bb 0x2620a5c59f12d9 0x134c076409981e2 0x271402980a881db)) (q (w 0xdc5dc8201012a 0x40421840378292 0xaac335801101e6 0xdb41bb83cd1636) (w 0x48c20e8185026a 0x4607b819908d6 0x234a04ac12511a1 0x1c0a054c89f024a)))) (q (q (q (w 0x3c605385f3040a 0x2272091c5190be1 0x844574095812a 0x53619388d88293) (w 0x5463fa804b0fd1 0xa8c0a7c14f0505 0x1a2c33882550eee 0x57651c88ae82b7)) (q (w 0x57e18581bb0af9 0x58642c8a3910ad 0x10e415f804b11c9 0x232401088bc82c7) (w 0x22ea0b2c007115e 0x74a0b4c8e50076 0x1a2c3388a890302 0x219c01d885882db))) (q (q (w 0x5e604b803682e3 0x954639417f8026 0x10bc54084308303 0xed20c3c41108ba) (w 0x14060418f86c2 0x64e29f81a68183 0x65634583b71305 0x199c13f801d04a1)) (q (w 0x150c2d4842b0ba2 0x2a1a0cfc6f502ce 0x169c32c8671008a 0xce416f8440808b) (w 0x163c022847f0ca2 0xc002827709da 0xfac07841a18b4e 0x3c6379852d0b52))))) (q (q (q (q (w 0xc13b80450e91 0x5144a040458b4e 0x1384036805f00e2 0x20400b405f8b4e) (w 0x1dc4022805f0346 0xc50b80a109c2 0x33200bc3070b4e 0x19d414284770612)) (q (w 0x1d9418386590006 0xf6404f40458e96 0x17e2d38005008a 0x48c01381bb12d9) (w 0x2a1c04084a3094e 0x19640018005137e 0x92013c3070b4e 0x1ba414a879f05f2))) (q (q (w 0x2a1c2c880730e56 0xc1c2d386590006 0x654038806c804b 0x138400b8193061e) (w 0x169c0018a170142 0x103c3374017860e 0xd7c03987ab0d62 0x196401280450e96)) (q (w 0x9600b83070b4e 0x261c52a82db1a65 0x22ca012c02518de 0x223a036c8d30076) (w 0x11a039c891092e 0xa9443c4047800e 0x167433985e70372 0x1be03788908103)))) (q (q (q (w 0x179c0dc85390da9 0x224401d889e813f 0x1fdc01d87e88143 0x2d605a88e2819b) (w 0x16742d180d110bd 0x19640c7823481a3 0x15dc1c7805a8247 0x196433a85a302e6)) (q (w 0x5ce32c8804828b 0x2760c8809d1175 0x26c40fb84af0089 0xca40b78adf0432) (w 0x116002890b1792 0xb4a076c66901d9 0x1c3c47982930a8a 0x1c5c0cb85fd025e))) (q (q (w 0x30d414b8a5b1386 0x9f437780ed0fd2 0x1a6433488590d02 0x56c25f874a831f) (w 0x19641508949027a 0xa8450a868b000a 0x1a2c4958a0d071e 0x281c1ba853a82b7)) (q (w 0x11944c2847918fe 0x3dc635419390b6 0x19b432741978822 0x279408341a78a8a) (w 0x145465e848b19f2 0x2bcc04c81a990fa 0x10445f88b9d0076 0x3dc16581b08357)))))) (q (q (q (q (q (w 0x43434381aa8367 0x36465c80ce8357 0x11c40d9852b0146 0x1d9c28a8cbd14f6) (w 0x138c338801b000a 0x217c006809f017a 0x10e4126803b02f6 0x10445f8801b0ce2)) (q (w 0x21f42718687021a 0x3665d81ab10aa 0x19a4049845510c9 0x2d5c29584310f82) (w 0x21542718767197a 0x6ac00685cb0132 0x104443e8bf11976 0x3608686870076))) (q (q (w 0x6ec044818b04d5 0x90c0ce81cf036a 0x312c05d885f0192 0x14942908cb907ae) (w 0xec002817514d6 0x13d421c824d021a 0x6c32c867114f6 0x43c4dc807a813f)) (q (w 0x36407784890806 0x2e407f80dd0126 0x2fa43ef809f0f82 0x434343803b09ea) (w 0x3465d88570cb2 0x8465d885680f7 0x36006807b0043 0x100c45189b90491)))) (q (q (q (w 0x36407b83df0912 0x1f3405c80ff01ba 0xec15081c919f6 0x6c32c810d0d0e) (w 0x4a03dc00d10b6 0x1d9c4f6812b064a 0x50403c80eb021e 0x24c343803b023e)) (q (w 0x21ca04fc183021a 0x143c880410102 0x192051c01b0cb2 0x46405188c10386) (w 0x1f3404f80d907be 0xec15081c919f6 0x6c21c824d021a 0x36006807b10b6))) (q (q (w 0x19600d823b0d75 0xd0c2158b531181 0x22c050407b860a 0x27445f881690352) (w 0x6c0028411173a 0x5dc126810d0d0e 0x27e01d88c90872 0x27c0a480b916fd)) (q (w 0x23240bb810d0036 0x2cbc0b4409f8076 0x138c65e84310cd2 0x10e4208887d17e2) (w 0xec464810d0d0e 0x22bc03a81388147 0x5dc04f80cd0146 0x27e01d88c90872))))) (q (q (q (q (w 0x12243b383c101d1 0x524083807d167a 0x1dc07b80ef01ea 0xec464810d0d0e) (w 0x10421a4077813e 0x6c00286590132 0x28e06c8439049a 0x28c45780750d65)) (q (w 0x5dc04f80d900ee 0x340b8803b1192 0x840b2400d8872 0x3421c846108ce) (w 0x10e44a481648043 0x1884168813c80eb 0x1941348a590e96 0x1432c81810f22))) (q (q (w 0x228c48b801b049a 0x594010885b0542 0x10e4006846108ce 0x27e035855c80ef) (w 0x954349814f1591 0xb441f140b98542 0x57c04f83430bca 0x10c3bf806b0616)) (q (w 0x230405c874703be 0x87446388bf0162 0x194159815b0482 0x60c03b80e700ea) (w 0x19641508cfb0f9a 0x594338824d000a 0x245c42d801b08ce 0x118401088a30872)))) (q (q (q (w 0x1ac03d4043801a 0x66c24c88bf1282 0x25a446382d10e32 0x1acc31582550f22) (w 0x25c4425806504ca 0x1432c8bdd01ca 0x21ca035c01b0ce2 0x1e44002865900ca)) (q (w 0x10c3f540758036 0x216c48b88a300d6 0x118423381650042 0x3621c824d001a) (w 0xa7c2c58037010d 0x2fbc02a8bf1030e 0x240cb84c70332 0x614232811f0822))) (q (q (w 0xcc41bf80128013 0x142010c18508ca 0x55c0aa8b5905fe 0xacc49f81c709c6) (w 0x69a021c2a11292 0x2c028c6a5023a 0x30a412f84190252 0x35c03e8371021e)) (q (w 0x119408f80c70076 0x1a1c0868009030a 0x10c132406b801a 0x189c21c824d00ea) (w 0x10e00d865904d2 0x1594392855b02fd 0x56c3ea80d30282 0x31c21c824d0af2))))))) (q (q (q (q (q (q (w 0x1194086811f0d0e 0x340358065030a 0x11f43e740778036 0x6c32c87c9043a) (w 0x278c15983010d4e 0x61423282a10af2 0x194343810d0012 0x3403b84cd0036)) (q (w 0xd0435f8a1280ef 0x80c17f8021006e 0x4c4f6855b012e 0x50403c8725021e) (w 0x15e43eb857f0126 0x10e400d806b0142 0x19c34380c70076 0x614232810d023e))) (q (q (w 0x1d2035c077001a 0x10406c8439049a 0x1ac07780f50052 0xacc12e8c388083) (w 0x14c119823901f2 0x1f5c2bf8097017e 0x464020803b01c6 0x1a1c0638019030a)) (q (w 0x340a184650216 0x1ac07780f50052 0x2bd40ad87f48083 0x934020805380ca) (w 0x160c49940658872 0x9ec3f681af0b0a 0xa2c302801303ca 0xbfc2848b7b0262)))) (q (q (q (w 0x336412f841913ca 0x1e43f2802913da 0x339c3f3806700fe 0x1a1c0638a39023e) (w 0x193a035c465021a 0x97c20c8509176a 0x1d634389ed19b2 0x3641598a730085)) (q (w 0x33ec27f87b900d6 0x19400d8af50542 0x4c2021c00d0082 0x2794032c0750d3a) (w 0x83c036406b8052 0x6c4b888af01aa 0x31c21c80cd0076 0x1de232810d0d0e))) (q (q (w 0xec06c870902b9 0x2794333806480f7 0x1fc0f8802900da 0x47c45780a100f2) (w 0x10e400d8a3919ce 0x43434380c70076 0x1960c4807b08ca 0x22bc359848f0601)) (q (w 0x1f5c0c480650146 0x1dc0b4807b01c6 0x10e402180cd02de 0x10400684650076) (w 0x4cc145827a8083 0x345c22b81470c9a 0x540a1805900ae 0x255408f8687018e))))) (q (q (q (q (w 0x10e08684650a2e 0x142032c48f0119 0x106409480d71852 0xec014808704be) (w 0x119408f8687018e 0x30c1d74051821a 0x23d422b820d0c9a 0x5402c80570086)) (q (w 0x119408f8687018e 0x3428b8955021a 0x219434586b1091e 0x196401d804110ce) (w 0x3c01788f480db 0xcc409f8036801f 0x1444f280d30042 0x123c036800f0052))) (q (q (w 0x219c432868b0d62 0x47c06386590076 0x1a1c086800908ca 0x34020851712aa) (w 0x840058086805f 0xbc266800f0086 0x43434380c7023e 0x3428b895508ca)) (q (w 0x15a442e400b8082 0xe9431b864914aa 0x138c22b80890072 0x16402b88f50032) (w 0x540a180cb19be 0x6bc004803b10ce 0x3c00d800b0522 0x31c08f802f099a)))) (q (q (q (w 0x2554232810d0d0e 0x56020800d0a2e 0x28041a586bf074d 0x1d442e402187f6) (w 0x80c30286bd0d72 0x4c010808710aa 0x279417f89dd027e 0x2c00a802913da)) (q (w 0x215c01784cd001e 0x31c08f800900ce 0x145c4aa810d0d0e 0x2600684650082) (w 0x104259896910b9 0x1bf2005c00d0036 0x1c40b6874b04b6 0x292007c01b000a))) (q (q (w 0x8cc50a8457052e 0x25c05f84e300ba 0x3c3e080d30046 0x26fc005885503e2) (w 0xec43388610f22 0x215c06c801b0cb2 0xe0468b811901ee 0x1a1c06381430032)) (q (w 0x10428b8955021a 0x3bc014800d08ca 0x64a004c00901ea 0x2443285170956) (w 0x26020800d026a 0x1094432848f08f9 0x3944b88403133a 0x16442b89a508ae)))))) (q (q (q (q (q (w 0x1f7c32c80550196 0x47c34380410012 0x2e086800d08ca 0x25c442b80d50155) (w 0x10400487df0036 0x11940868687018e 0x7f4500400f801a 0x434343851701ae)) (q (w 0x3c432800d08ca 0x281c3a040158082 0x119401980b30956 0x1040078865001a) (w 0x7c442e866700d6 0x47c005801510aa 0x43434380c70036 0x21940b080e508ca))) (q (q (w 0x1f7c21c800d001e 0xada005c0410012 0xfec59e8af30a52 0x2f7c1fa816a8043) (w 0x21742ee84ab033e 0x39401d801b03e2 0x31c00c80090fbe 0x74232810d0d0e)) (q (w 0x3c432800d0286 0x1f401040238082 0x50c00c802310aa 0x11940868687018e) (w 0x624020800f10ca 0x1f1442e4019801a 0x1c043cc85cf0166 0x23c18f885f0102)))) (q (q (q (w 0x1e440c0846505d6 0x219422c801d0036 0x1a1c06b8381001e 0x218401d8867021a) (w 0x2172010c00d0082 0x4c44b4869d08fa 0x74010802913ca 0x1a1c063801b08b2)) (q (w 0x640728465021a 0x3c43281610016 0x243ef8439001a 0xbd405940218082) (w 0x19408a4023803a 0x43434384650cb2 0xbc00e8068805f 0x2174255819f0ba2))) (q (q (w 0x1194010885503e2 0x64072810d0036 0x3c43281610016 0x243ef8439001a) (w 0x2e005811b0082 0xb3c42e8c6f10bd 0x3f459b80d50b96 0x43434380c70036)) (q (w 0x3c432800d08ca 0x2600580410012 0x3364284819f065d 0x2174006846513da) (w 0x215c42a801b03e2 0x2c06c80090132 0x66020800f10ca 0xa401181fd005d))))) (q (q (q (q (w 0x21540f8885d0032 0x31c00d8517002a 0x34232810d0d0e 0x215c06c800f10ca) (w 0x10400580090132 0x44a004c00b022e 0x6c02c807d00ae 0x230465d88da8017)) (q (w 0xf042448683001b 0xec190845306b6 0x42c00d859d0b26 0x59c244400f8016) (w 0x287443586830656 0x42c01d801b001e 0xa4614800c801f 0x6c2ce803b0106))) (q (q (w 0x20c6148028802b 0x6400f81208033 0x6c2ce800c8033 0xd6c1e08488801b) (w 0x54006831f0c96 0x362c9803b001e 0x2e2c9800b1299 0x2c00c811d16b9)) (q (w 0x6c2c9803b01ae 0x1a1c006810d0d0e 0x5e4028400b821a 0x61417d84cb0206) (w 0x4c1fa8af50fca 0x224c063819f01aa 0x2840868687009e 0x7740b384390b4e)))) (q (q (q (w 0x28742c9886b0a86 0x2e004801b0016 0x119c48b8cbb0141 0x242d384390016) (w 0xec05d400b8036 0x2154068859d10be 0x2c00d80090b4e 0xb6c0d28b1c8013)) (q (w 0x20ec132862d04ae 0x2e00d81a314aa 0x7e447184930159 0x1400b81a1032a) (w 0x3613b868b0036 0x17a430d862d19c1 0x5c00087a50e8e 0xa8c4558275000a))) (q (q (w 0x17a007c01b1736 0x88c013862d0c36 0x2404e40158296 0x64465d8858802f) (w 0x15040c740198012 0x1fa40be82b5052e 0x6445e885901da 0x240c888a11176)) (q (w 0x2465d81908033 0x7e09281b6803b 0x64010c517002d 0x64465d80468033) (w 0x11c65d83448047 0x22ec00c841d0322 0x6a00cc0210012 0x22c44840218b72)))))))) (q (q (q (q (q (w 0x2445b801b000a 0x244062402782ee 0x47c258802f85de 0x60c07b846d010a) (w 0x1fa401087cb004e 0x22f2013c0190012 0x1c019c8a11726 0x216400c8009004e)) (q (w 0x9e00481910012 0x15c0f081e51a85 0x40414d8a4d0136 0x18fc326812f0f5a) (w 0xbdc21880f30962 0x240c2866b0726 0x11ac263819901ee 0xe607d801a806f))) (q (q (w 0x11ac01c80371165 0x9c3f480190d4e 0xb1c0ad40378012 0xdc00382bf066a) (w 0x2445b802710b2 0x1401840278032 0x9a01bc0270032 0x62401f403995ea)) (q (w 0x22f43798c67035a 0x11ac07187cb0072 0xde00480370322 0xde01b800910b1) (w 0x9c01b89711141 0x239200cc0090032 0x12c00481911976 0x29e40a640278032)))) (q (q (q (w 0x102c39588e705fe 0x13bc1ec83d3096a 0x240028227172e 0x25401380190006) (w 0x6402581fb0a8e 0x76a013c0090322 0x21408f8105005e 0xde0c180f708da)) (q (w 0xc01b800b1139 0x9c46880210faa 0x19d400481510322 0x58a010c0190096) (w 0x6462f86f3179e 0x6c12384c7030a 0x19ac3bc814c804f 0x68c1a088d1060e))) (q (q (w 0x22742de80710336 0x1f5404d8cdd004e 0x12c07b801b0012 0xb3c26381850032) (w 0x6c457740278332 0x276c46840398cd6 0x100401b80110072 0x664263846b004e)) (q (w 0x64025801b0042 0x86004815101ee 0x4626383ed0021 0xccc09281450f9d) (w 0x6c00c85b90006 0x9c18987c6804f 0x64401085b9000a 0x6402581fb0012))))) (q (q (q (q (w 0x14b444b40278036 0x2eac54e83a905f2 0x2e5c0bb8227070a 0x227c2dc8009000a) (w 0x7ec00d80191976 0xde09280190096 0xf141e4871b0069 0xe3453c83ef0382)) (q (w 0xda01ac5ed0a5a 0x64401080050626 0x6402581fb0012 0xbc3c740378036) (w 0x21408f81050212 0x6c0a2889508da 0x60c07b80190006 0x8400280370626))) (q (q (w 0x12c0fd80090322 0x9e013801b0032 0x19d400d800b0289 0x1fb201dc0190006) (w 0x8401d8027006e 0x942df87d0804f 0xacc123823b0f8e 0x15c0fa827b052e)) (q (w 0x193414d809b00b2 0x44401480110c7e 0x6c417b8aef0862 0x6140cc84c701e6) (w 0x6c0fd800501ee 0x11ac01080190096 0x463358125004e 0x49c01f832d0025)))) (w 0x14c3fb40258de6 0x13fc3dc8401004a 0x12c0fd801101c6 0x46013846b0032)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8052408797934819377209528872771625),(1,6980034645),(2,67),(3,2089172),(4,1761333),(5,292185285069293887476034084892),(6,2576175536713955068362028122447925),(7,2576175540340806345711256905261109),(8,8449568109658571710492),(9,14631420108),(10,11419219377303036911455431434049837561667815546903),(11,68176164077621),(12,6980026421),(13,40),(14,123153825669173),(15,1139528367764742244),(16,7858871478933030084636),(17,1139533865390080065),(18,9408852906269581377696),(19,8265100668921476194332),(20,9798992004),(21,4612208489314906546205),(22,139649050722388),(23,7969952817074612084869),(24,4612122903879489069085),(25,9371909876321331454038),(26,631419243951199351074526044305),(28,69218973125757346327535764),(30,8523849836),(34,20771337627079959292141765651811704861),(36,15100207189),(37,16980287575),(38,21104029996760115457125443911306281032),(45,19608465954863589477516511566398660649),(47,1393940871747577351132312344979248485190959145),(48,52),(49,4612235521360111845453),(55,1139528366891368520),(57,963886881912619080),(74,1135024212408041544),(76,14295408774),(83,140202833731774),(84,1144031411797000264),(87,35737148137504),(90,68725651185709),(91,1026937823028871196),(96,572025878998425653),(111,13221683332),(113,532497),(120,9408879935014976536776),(121,9003024536647970824339),(125,7969952775289411379241),(136,123705192644636),(145,4612136420175123955732),(146,15369674953),(150,522470888928092228),(157,1108012517094449353),(162,37782658497119402940866601),(166,126458199507046),(172,68726725287965),(177,1144038008866963543),(185,69218973125751843936706610),(198,1144053409075953751),(200,15034138720),(202,38388006895679900993626157),(204,123709353918621),(215,11544076420),(219,139103523487844),(223,633902378433319108630298624204),(235,68725651185700),(246,138552828133500),(247,121504424427571),(253,2064491),(261,1139537714687320260),(263,65289853135172510507507753),(272,4021840607618468773892),(276,54981219123264),(277,123709421158464),(315,572025878663061551),(320,1153061709118496958),(322,4021840609816753848364),(323,6107619413),(324,1013427027905683604),(326,33551455035463848864268334),(333,1013427024684040328),(344,19275956097152051163223448050393677844),(351,1144038014773264510),(353,8560248631284561641617),(355,572025880072167471),(370,11953940565911115702276),(371,1035951623716372582),(410,17047404663),(413,436899197473005597),(420,9335007374925397393436),(424,1044962122311213191),(426,74357940935342691024519315),(427,628933389016735290321900470288),(436,3837314620635906121735),(437,15053020595190753755202),(449,1139537714687353033),(472,139102583947328),(481,53332153114644),(533,139103724937380),(544,51682885550102),(545,572013783363952705),(572,123705863176220),(587,8322211925),(594,436891499951816733),(668,554003234286264358),(699,563005484932964393),(700,4362412049),(711,572025879535558743),(732,53330676359185),(808,4095636594410358423596),(842,436896997912944672),(858,9076653866060902113415),(868,463922444504735766),(872,609138438975003871660595593416),(886,13429792702690895503404),(896,1751958533056086060),(898,1842008532686258180),(906,1062976521022120100),(931,1783483730447679532),(944,3252549),(954,14610298737421724516418),(955,69826907979835),(962,572010484829118496),(1009,10134519872),(1065,127008694149255),(1077,125357748199465),(1116,69827377856604),(1139,463922444504809545),(1141,572025880072405054),(1152,1067469668241670228),(1157,4362469405),(1166,119302649348160),(1169,9335034403677772824780),(1174,68726725247029),(1184,262470492037476332793191841836),(1185,563017029335531597),(1203,563017030140600349),(1217,572010484829143110),(1264,69827377684545),(1286,8523849820),(1294,126457259827241),(1311,157908300264026684373581145366796356141092),(1317,14942340133497879494722),(1318,1148541614803321039),(1322,55528894382121),(1342,16912384107),(1347,68727262117947),(1388,69823350923296),(1390,108312969494662),(1402,8523358237),(1420,14905446628855839596585),(1451,53332622778385),(1454,126459138875433),(1481,69827377766485),(1485,572025878461734974),(1508,4362584093),(1522,4058752127208505663561),(1593,3557179412),(1615,139652338819167),(1616,1144031959606591520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506578 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3ec00885790f9d 0x9c010801b08d6 0x944f088d2806f 0x1fb40c280370802) (w 0x9c23580fb0022 0x46010801b0032 0x18fc32686b50535 0x3cc21881110052)) (q (w 0x3dc235866b05ee 0x2192010c4c70332 0x6400880278096 0xde09288548053) (w 0x642778b570f81 0x13b4031800c8077 0x3600c86590d16 0x644008803b006d))) (q (q (w 0x34433403f8012 0x239c00a8be4801b 0x5600c801b0d92 0x24006803510bd) (w 0x21842a380150306 0xa401f803709de 0x240c880110032 0x514114400d824a)) (q (w 0x6400d8003002b 0xec00c804b10ca 0xbc3f140298022 0x215448e8085023e) (w 0x64001818301ee 0xc005885c805f 0xbc005c0190cea 0x240c8800d0052)))) (q (q (q (w 0x3600887df0022 0x6c001820f0451 0x44006886508d6 0x2e6a014c0190096) (w 0xfac433853309c6 0x8401c8297149a 0x66407b847908d6 0x440068865098e)) (q (w 0xa400580190096 0x443ef400b8022 0x95451f400b8016 0x16c52a835f0c56) (w 0xaec04a823b0346 0x1419d817d0056 0x6c32c86750006 0x3600c800b0096))) (q (q (w 0x5400680270031 0x3400c801b0006 0xda2006c0090322 0x9543828a5505ca) (w 0x25043b080e101b6 0x8ec1b587750562 0xaec25280af0d2a 0x1419d817d03f6)) (q (w 0x12c00d86590006 0x6400481910016 0x6e42bd4011801a 0x1c5442f830700be) (w 0x2a1c05a81fb001a 0x259c31181590b8a 0x15dc42e81d70336 0x2c0048191094e))))) (q (q (q (q (w 0x219400d86590cea 0x3600880190096 0x46469871511b5 0x560128af502c5) (w 0x38c1fd87d50312 0x640258865113a 0x86006846b0016 0x4dc0578ad90509)) (q (w 0x283416384af0246 0x6c00c8675007a 0x14e41448896804f 0x71c28385e30026) (w 0xa0437386e501b2 0x189c3448c7304ce 0x1c0405387990dda 0xa6414b829d0482))) (q (q (w 0x7ec3798bc91216 0x9c05486810096 0x11ac10780030452 0x640058021001a) (w 0x52009c01b0cb2 0x38c3ea81890802 0x34235800b0096 0x6402588650032)) (q (w 0x42578a4a802b 0x2c642e28747125a 0xa64008829d0482 0x140228bc91216) (w 0x34235820f0026 0x6c33a800b14fa 0xc01686590096 0x11ac10780270032)))) (q (q (q (w 0x2c00a801b001a 0x4c02287d08003 0x29f4006846b041e 0x38c32c804b0036) (w 0x92005c00b0032 0x4623581890802 0x443e780f10015 0xccc00480e30002)) (q (w 0x34235820f0026 0x3a000c01b002a 0x4c00c86750a02 0x64025801514fa) (w 0xb3c0b9400b8cb2 0xc1c47383410c5a 0x64009800d08d6 0x40058866801f))) (q (q (w 0x5cc0f785308017 0x3c16783d109c6 0xc1c03883410686 0x6c32c885f0f82) (w 0x64009800d08d6 0x1bcc008885d01e2 0xccc00480010016 0x34235820f0026)) (q (w 0x22ba000c01b002a 0xc0008007003a 0x2bd41a4400b8032 0x1c457800900de) (w 0x6400180010a2e 0x63422182e6801b 0x1c4578009001a 0x640018001115a)))))) (q (q (q (q (q (w 0x22bc4f0800b0a2e 0x640018001000e 0x64001800110ae 0x2400f806e8003) (w 0x6c00085a30b4e 0x4944594003883a 0x168c2d380091122 0x1942005c01b0002)) (q (w 0x1b4417f83a9032a 0x243bb86850b0e 0x150c33a859d0b26 0x9dc2768125143a) (w 0x254005858f0bc6 0x42d185a70006 0x60c01a400d8036 0xc42dc87e50f8e))) (q (q (w 0x287400680a90452 0x10740048005024a 0x168c2d38003012a 0x8a2006c01b0002) (w 0x254005841d13c2 0x37c08f400f8006 0xffc161818305de 0x1fb405b87cf010a)) (q (w 0x11b411480310b72 0x164c002800d10d6 0x169c0018095083a 0x3600d80010b46) (w 0x2a2008c6f3037d 0x49450e80f1001e 0x168c004800d0322 0x3e00d80010b4e)))) (q (q (q (w 0xa2400889e10151 0x2d7442983fb0132 0x644114800f10d6 0xc04a800b001a) (w 0x169c2c98009083a 0xe00d80010b46 0x1a2c4a1804d0321 0x227c2028049050e)) (q (w 0x1cc448888f1132 0x6c000859d0b4e 0x2e0048003000e 0xc28b80230761) (w 0xd54365400d8012 0x248c103825f0d36 0x4ec17881af15ba 0x125c480820b0856))) (q (q (w 0x7b41c186670b46 0x150c1a886850006 0x1674004814d0016 0x2e00085930036) (w 0x7b4005800d002d 0xcc005c0030012 0x360048003000e 0x102c14681530f09)) (q (w 0x161c17f89830882 0x1a1447580630bc6 0x13b413b858f0a86 0x196445788a70d16) (w 0x42ce8593000a 0x1c19a801b0016 0x1600680090006 0x5d421f82ff06ad))))) (q (q (w 0x88445c8c9f1942 0x4b405a80e7059e 0x14202849f0786 0x168c2d38659001a) (w 0xcd400d80010b3a 0x2c0048003000e 0x1c06082be800b 0x140c8800b0456)) (q (w 0x6c2ce80090006 0x2e4c0c840058002 0x22cc46981ed0092 0x1c00288a5036e) (w 0x2400085a30006 0x610036 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h15 h28 h30 h44 h60 h64 h76 h91 h92 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u90 := (R u92 (R u91 (R u76 Z1423 76) 91) 92)
  have u96 := (R u92 (R u91 (R u76 Z1426 76) 91) 92)
  have u84 := (R u92 (R u91 (R u76 Z1428 76) 91) 92)
  have u124 := (R u92 (R u91 (R u76 Z1430 76) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3989,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u120 Z2057 120),(R u120 Z2891 120)⟩,⟨⟨Z180,Z4091,Z180,Z180⟩,(R u21 Z1467 21),(R Z2299 u173 173),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u15 Z525 15),Z1770,(R u15 Z2401 15),Z3323⟩,⟨(R Z803 u12 12),Z1905,Z2626,Z3694⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4021 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1141 21),Z2135,(R u57 Z2922 57)⟩,⟨⟨(R u15 Z308 15),Z4114,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u15 Z1563 15),Z2342,(R u121 Z3144 121)⟩,⟨(R u15 Z621 15),Z1800,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3418⟩,⟨Z897,(R u101 Z1939 101),(R u60 Z2661 60),Z3817⟩⟩,⟨⟨⟨Z88,(R Z4040 u90 90),Z88,Z88⟩,Z1193,(R (R Z2192 u44 44) u171 171),(R u121 Z2938 121)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u37 (R u1 Z1672 1) 37),Z2365,Z3204⟩,⟨Z708,(R (R Z1842 u44 44) u164 164),Z2511,Z3506⟩,⟨(R u91 Z980 91),(R u101 Z1986 101),(R u101 (R u85 Z2745 85) 101),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4073 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1280 121),(R u76 Z2253 76),(R u57 Z2954 57)⟩,⟨⟨Z476,Z4160,Z476,Z476⟩,Z1734,Z2381,Z3257⟩,⟨(R u15 Z741 15),(R u37 Z1874 37),Z2588,Z3635⟩,⟨(R u85 Z1060 85),(R Z2034 u56 56),Z2804,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3996,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1108 85),(R u57 Z2074 57),(R u120 Z2906 120)⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,(R u85 Z1481 85),(R u101 Z2313 101),Z3105⟩,⟨(R u91 (R u76 Z546 76) 91),Z1774,Z2413,Z3351⟩,⟨(R u76 Z821 76),(R u37 Z1910 37),Z2642,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4025 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),(R (R Z2143 u44 44) u170 170),(R u57 Z2926 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4118,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u91 Z1592 91),Z2346,Z3166⟩,⟨Z650,Z1810,Z2471,Z3449⟩,⟨Z903,Z1958,(R u120 Z2674 120),Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4044 u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1205 u56 56),Z2197,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u101 (R u65 Z1698 65) 101),Z2369,Z3208⟩,⟨Z723,Z1847,Z2547,Z3524⟩,⟨Z992,(R u101 Z1997 101),Z2771,Z3907⟩⟩,⟨⟨⟨Z148,Z4079,Z148,Z148⟩,(R (R (R Z1311 u28 28) u30 30) u154 154),Z2260,(R u121 Z2978 121)⟩,⟨(R Z480 u12 12),Z1750,(R u15 Z2386 15),Z3261⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 Z1885 37),Z2592,Z3644⟩,⟨(R u85 Z1065 85),Z2044,(R Z2829 u56 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u121 Z2093 121),(R u120 Z2910 120)⟩,⟨⟨Z284,Z4104,Z284,Z284⟩,Z1546,Z2330,(R u57 Z3117 57)⟩,⟨(R u91 Z558 91),Z1785,Z2425,Z3359⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1914 37),Z2646,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4029 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),Z2166,(R u121 Z2930 121)⟩,⟨⟨Z369,Z4124,Z369,Z369⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2351,(R (R (R Z3181 u30 30) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),Z1817,Z2482,Z3491⟩,⟨(R Z932 u84 84),(R u37 Z1962 37),(R (R Z2697 u84 84) u124 124),Z3868⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4065 u96 96),(R Z113 u131 131),(R Z113 u131 131)⟩,(R (R Z1229 u84 84) u96 96),Z2217,Z2946⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1723,Z2373,Z3226⟩,⟨(R u15 Z729 15),Z1854,Z2557,Z3550⟩,⟨(R (R Z1013 u28 28) u148 148),Z2011,(R u120 Z2790 120),Z3911⟩⟩,⟨⟨⟨Z160,Z4083,Z160,Z160⟩,(R u92 (R u91 Z1369 91) 92),Z2276,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u76 Z489 76),Z1754,Z2390,Z3293⟩,⟨(R u15 Z781 15),(R u101 Z1891 101),Z2606,Z3661⟩,⟨(R u85 Z1073 85),Z2048,(R u120 Z2839 120),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u121 Z2106 121),(R u57 Z2917 57)⟩,⟨⟨Z291,Z4108,Z291,Z291⟩,(R u15 Z1556 15),Z2336,(R u121 Z3132 121)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1796,Z2437,Z3385⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),Z2651,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4036 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,Z2170,(R u121 Z2934 121)⟩,⟨⟨(R Z377 u136 136),Z4128,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2358,Z3188⟩,⟨(R (R Z692 u30 30) u142 142),Z1822,Z2486,Z3498⟩,⟨Z943,(R u37 Z1972 37),(R u37 (R u21 Z2719 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4069 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1254 57),Z2221,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,Z1727,Z2377,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u15 Z734 15),Z1868,(R Z2565 u178 178),Z3560⟩,⟨(R u21 Z1046 21),Z2022,(R u120 Z2794 120),Z3942⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4087,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u91 Z1384 91),(R u37 Z2285 37),(R u57 Z3011 57)⟩,⟨(R u76 Z500 76),Z1760,(R u15 Z2395 15),Z3318⟩,⟨Z791,(R u101 Z1896 101),(R Z2616 u179 179),Z3668⟩,⟨(R u21 Z1080 21),(R u120 Z2053 120),Z2850,(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1105 85),Z2064,(R u120 Z2893 120)⟩,⟨⟨(R u76 Z182 76),Z4092,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1470 u30 30) u157 157),(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨(R u15 Z530 15),Z1771,(R u15 Z2402 15),Z3325⟩,⟨(R u76 Z814 76),(R u37 Z1906 37),Z2630,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R (R Z2138 u44 44) u170 170),(R u57 Z2923 57)⟩,⟨⟨(R u15 Z309 15),Z4115,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u15 Z1569 15),Z2343,(R u121 Z3150 121)⟩,⟨(R u15 Z622 15),Z1801,(R (R Z2459 u64 64) u176 176),Z3445⟩,⟨Z898,(R u101 Z1940 101),(R u60 Z2662 60),Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4041 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1194,(R (R Z2193 u44 44) u171 171),(R u121 Z2939 121)⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,(R u37 (R u1 Z1677 1) 37),Z2366,Z3205⟩,⟨Z715,(R (R Z1843 u44 44) u164 164),(R u121 Z2516 121),Z3517⟩,⟨(R u91 Z982 91),(R u101 Z1987 101),(R u101 (R u85 Z2746 85) 101),Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4074 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,Z2254,(R u57 Z2955 57)⟩,⟨⟨Z477,Z4161,Z477,Z477⟩,Z1735,Z2382,Z3258⟩,⟨(R u15 Z743 15),(R u37 Z1875 37),Z2589,Z3639⟩,⟨(R u85 Z1061 85),(R Z2035 u56 56),Z2806,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u57 Z2076 57),(R u120 Z2907 120)⟩,⟨⟨Z258,Z4101,Z258,Z258⟩,(R u85 Z1487 85),(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨(R u76 Z547 76),Z1775,Z2414,Z3352⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z2643,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2148,(R u57 Z2927 57)⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,(R u91 Z1597 91),Z2347,Z3175⟩,⟨Z651,Z1811,Z2472,Z3471⟩,⟨Z906,(R u37 Z1959 37),Z2676,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4045 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1206 u56 56),Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u101 (R u65 Z1703 65) 101),Z2370,Z3209⟩,⟨(R u15 Z725 15),Z1848,Z2548,Z3525⟩,⟨Z995,(R u101 Z1998 101),(R Z2774 u56 56),Z3908⟩⟩,⟨⟨⟨Z151,Z4080,Z151,Z151⟩,(R (R Z1312 u28 28) u154 154),(R u76 Z2262 76),(R u121 Z2980 121)⟩,⟨(R Z481 u12 12),Z1751,Z2387,Z3262⟩,⟨(R (R u15 Z749 15) u143 143),(R u37 (R Z1888 u5 5) 37),Z2593,Z3645⟩,⟨(R u85 Z1066 85),(R u120 Z2045 120),(R Z2830 u56 56),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R u121 Z2096 121),(R u120 Z2911 120)⟩,⟨⟨Z286,Z4105,Z286,Z286⟩,(R (R Z1547 u90 90) u96 96),Z2332,(R u57 Z3118 57)⟩,⟨(R u76 Z593 76),Z1787,(R Z2430 u79 79),Z3372⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1915 37),Z2647,Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4032 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2167,(R u121 Z2931 121)⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2353,(R (R (R Z3182 u30 30) u64 64) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),Z1818,Z2483,Z3493⟩,⟨(R (R Z933 u84 84) u90 90),(R u37 Z1969 37),Z2700,Z3870⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4066 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1235,Z2218,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z429 u137 137),Z4147,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1724,Z2374,Z3231⟩,⟨(R u15 Z730 15),Z1865,Z2560,Z3551⟩,⟨(R (R Z1014 u28 28) u148 148),Z2016,(R u120 Z2791 120),Z3913⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4084,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u92 (R u91 Z1372 91) 92),(R u37 Z2278 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z492,Z1755,(R u15 Z2391 15),(R u120 Z3298 120)⟩,⟨(R u15 Z785 15),(R u101 Z1892 101),Z2610,Z3663⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2049 120),(R u120 Z2840 120),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4017 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1132 21),(R u121 Z2109 121),(R u57 Z2918 57)⟩,⟨⟨(R Z296 u69 69),Z4109,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1557,Z2339,(R u121 Z3137 121)⟩,⟨(R u92 (R u76 Z608 76) 92),Z1797,Z2450,Z3412⟩,⟨Z883,(R u101 Z1936 101),(R u60 Z2655 60),Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4037 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1187,Z2185,(R u121 Z2935 121)⟩,⟨⟨(R Z378 u136 136),Z4131,(R Z378 u136 136),(R Z378 u136 136)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2359,Z3193⟩,⟨(R (R Z695 u30 30) u142 142),Z1825,Z2487,Z3500⟩,⟨Z946,(R u37 Z1974 37),(R u37 (R u21 Z2720 21) 37),Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4070 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1256 u27 27),Z2222,(R u57 Z2951 57)⟩,⟨⟨Z465,Z4153,Z465,Z465⟩,Z1728,Z2378,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u15 Z735 15),Z1869,(R Z2567 u178 178),Z3609⟩,⟨(R u21 Z1050 21),Z2024,(R u120 Z2795 120),(R Z3943 u84 84)⟩⟩,⟨⟨⟨Z174,Z4088,Z174,Z174⟩,(R u91 Z1393 91),(R u37 Z2287 37),(R u57 Z3013 57)⟩,⟨Z503,Z1761,(R u15 Z2398 15),Z3319⟩,⟨Z792,(R u101 Z1898 101),(R Z2618 u179 179),Z3670⟩,⟨(R u21 Z1083 21),(R u120 Z2054 120),Z2858,(R Z3983 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),(R u57 Z2067 57),(R u120 Z2896 120)⟩,⟨⟨(R u76 Z185 76),Z4094,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u91 (R u76 Z541 76) 91),Z1772,Z2409,Z3327⟩,⟨(R u76 Z816 76),(R u37 Z1907 37),Z2636,Z3697⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4023 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1144 21),(R (R Z2140 u44 44) u170 170),(R u57 Z2924 57)⟩,⟨⟨(R Z323 u5 5),Z4116,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u15 Z1573 15),Z2344,Z3155⟩,⟨(R u15 Z634 15),Z1808,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z899,(R u101 Z1941 101),Z2663,Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4042 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,(R (R Z2194 u44 44) u171 171),(R u121 Z2940 121)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,(R u37 (R u1 Z1678 1) 37),Z2367,Z3206⟩,⟨Z719,(R (R Z1844 u44 44) u164 164),Z2537,Z3519⟩,⟨(R Z985 u84 84),(R u101 Z1995 101),Z2753,Z3905⟩⟩,⟨⟨⟨Z139,(R Z4077 u96 96),Z139,Z139⟩,(R (R (R Z1309 u28 28) u30 30) u154 154),(R u76 Z2256 76),(R u57 Z2956 57)⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,Z1737,Z2383,Z3259⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 Z1876 37),Z2590,Z3641⟩,⟨(R u85 Z1062 85),Z2042,Z2823,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u57 Z2080 57),(R u120 Z2908 120)⟩,⟨⟨(R Z270 u5 5),Z4102,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1493 85),Z2325,(R u57 Z3111 57)⟩,⟨(R u91 (R u76 Z548 76) 91),Z1782,Z2416,Z3353⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1912 37),Z2644,Z3749⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4027 u84 84),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1157 85),Z2164,(R u57 Z2928 57)⟩,⟨⟨Z354,Z4122,Z354,Z354⟩,(R (R Z1603 u79 79) u96 96),Z2348,(R (R Z3179 u64 64) u190 190)⟩,⟨Z654,Z1813,Z2475,Z3475⟩,⟨Z908,(R u37 Z1960 37),(R u120 Z2679 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4048 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1218 120),Z2207,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z414 1),Z4142,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u101 (R u65 Z1704 65) 101),Z2371,Z3210⟩,⟨(R u15 Z727 15),Z1851,Z2551,Z3545⟩,⟨Z1001,(R u101 Z1999 101),(R Z2776 u56 56),Z3909⟩⟩,⟨⟨⟨Z154,Z4081,Z154,Z154⟩,(R (R (R Z1314 u28 28) u30 30) u154 154),(R u76 Z2264 76),(R (R Z2998 u90 90) u124 124)⟩,⟨(R Z482 u12 12),Z1752,Z2388,Z3263⟩,⟨Z777,(R u101 Z1889 101),Z2594,Z3649⟩,⟨(R u85 Z1068 85),Z2046,(R u120 Z2837 120),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R u121 Z2100 121),(R u57 Z2915 57)⟩,⟨⟨Z287,Z4106,Z287,Z287⟩,(R (R Z1548 u90 90) u96 96),Z2333,(R u57 Z3124 57)⟩,⟨(R u92 (R u76 Z597 76) 92),Z1788,(R Z2432 u79 79),Z3375⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),(R u60 Z2649 60),Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4033 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2168,(R u121 Z2932 121)⟩,⟨⟨(R Z375 u136 136),Z4126,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2354,(R (R Z3183 u30 30) u190 190)⟩,⟨Z671,Z1819,Z2484,Z3495⟩,⟨Z936,(R u37 Z1970 37),(R u37 (R u21 Z2710 21) 37),Z3871⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4067 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1242 57),Z2219,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1725,Z2375,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u15 Z731 15),Z1866,(R Z2562 u178 178),Z3557⟩,⟨(R (R Z1015 u28 28) u148 148),Z2018,(R u120 Z2792 120),Z3916⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4085,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u92 (R u91 Z1373 91) 92),(R u37 Z2281 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u76 Z496 76),Z1757,(R u15 Z2392 15),(R u120 Z3304 120)⟩,⟨(R u15 Z786 15),(R u101 Z1894 101),Z2613,Z3665⟩,⟨Z1076,(R u120 Z2051 120),(R u120 Z2841 120),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4019 u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),Z2117,(R u57 Z2919 57)⟩,⟨⟨(R Z298 u69 69),Z4112,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u15 Z1561 15),Z2340,(R u121 Z3138 121)⟩,⟨(R u92 (R u76 Z611 76) 92),Z1798,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3415⟩,⟨Z894,(R u101 Z1937 101),(R u60 Z2656 60),Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4038 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1188,Z2188,(R u121 Z2936 121)⟩,⟨⟨(R Z379 u136 136),Z4132,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1659,Z2361,Z3197⟩,⟨Z700,Z1831,Z2488,Z3501⟩,⟨(R Z957 u27 27),(R Z1983 u167 167),(R u101 (R u85 Z2736 85) 101),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4071 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2250,(R u57 Z2952 57)⟩,⟨⟨Z466,Z4158,Z466,Z466⟩,Z1729,Z2379,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u15 Z736 15),Z1870,Z2583,Z3613⟩,⟨(R u21 Z1057 21),Z2029,Z2796,(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4089,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1458 21),(R u37 Z2290 37),(R u121 Z3036 121)⟩,⟨(R Z510 u90 90),Z1763,Z2399,Z3321⟩,⟨Z793,(R u101 Z1901 101),(R Z2619 u179 179),Z3689⟩,⟨(R (R Z1102 u30 30) u150 150),Z2055,(R u120 Z2887 120),(R Z3984 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3994,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u57 Z2070 57),(R u120 Z2903 120)⟩,⟨⟨(R Z190 u84 84),Z4099,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1478 85),(R u101 Z2310 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u76 Z542 76),Z1773,Z2411,Z3328⟩,⟨Z818,(R u37 Z1908 37),Z2641,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4024 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1145 21),(R (R Z2141 u44 44) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R Z1575 u27 27),Z2345,Z3158⟩,⟨(R Z643 u5 5),Z1809,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3447⟩,⟨Z901,Z1957,(R u60 Z2667 60),Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4043 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1199,(R (R Z2195 u44 44) u171 171),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R u101 (R u65 Z1692 65) 101),Z2368,Z3207⟩,⟨Z720,Z1846,Z2541,Z3521⟩,⟨Z990,(R u101 Z1996 101),Z2770,Z3906⟩⟩,⟨⟨⟨Z141,(R Z4078 u96 96),Z141,Z141⟩,(R (R (R Z1310 u28 28) u30 30) u154 154),(R u76 Z2258 76),(R u121 Z2977 121)⟩,⟨Z479,Z1749,Z2385,Z3260⟩,⟨(R (R u15 Z746 15) u143 143),(R u37 Z1879 37),Z2591,Z3642⟩,⟨(R u85 Z1064 85),(R u120 Z2043 120),Z2824,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),Z2086,(R u120 Z2909 120)⟩,⟨⟨(R Z272 u5 5),Z4103,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1536,Z2329,(R u57 Z3112 57)⟩,⟨(R u91 Z554 91),Z1784,Z2420,Z3357⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),Z2645,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4028 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),Z2165,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z364,Z4123,Z364,Z364⟩,Z1614,Z2349,(R (R (R Z3180 u30 30) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),Z1814,Z2476,Z3488⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1961 37),(R u120 Z2685 120),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4049 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1224 120),Z2214,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z415 1),Z4143,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1712,Z2372,Z3211⟩,⟨(R u15 Z728 15),Z1852,Z2554,Z3547⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2000 101),(R Z2777 u56 56),Z3910⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,(R u92 (R u91 Z1368 91) 92),(R u76 Z2267 76),Z2999⟩,⟨(R u76 Z486 76),Z1753,(R u15 Z2389 15),(R u120 Z3292 120)⟩,⟨(R u15 Z780 15),(R u101 Z1890 101),Z2600,Z3651⟩,⟨(R u85 Z1069 85),(R u120 Z2047 120),(R u120 Z2838 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u57 Z2916 57)⟩,⟨⟨Z288,Z4107,Z288,Z288⟩,Z1553,Z2335,Z3129⟩,⟨(R u92 (R u76 Z603 76) 92),Z1791,Z2435,Z3380⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),Z2650,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4035 u90 90) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),Z2169,(R u121 Z2933 121)⟩,⟨⟨(R Z376 u136 136),Z4127,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2356,(R (R (R Z3184 u30 30) u64 64) u190 190)⟩,⟨Z684,Z1821,Z2485,Z3496⟩,⟨Z942,(R u37 Z1971 37),(R u37 (R u21 Z2716 21) 37),Z3872⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4068 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),Z2220,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1726,Z2376,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u15 Z733 15),Z1867,(R Z2563 u178 178),Z3559⟩,⟨(R u21 Z1044 21),Z2020,(R u120 Z2793 120),Z3917⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4086,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u92 (R u91 Z1377 91) 92),(R u37 Z2284 37),(R u57 Z3010 57)⟩,⟨(R u76 Z498 76),Z1758,Z2394,Z3317⟩,⟨(R u15 Z787 15),(R u101 Z1895 101),(R Z2615 u179 179),Z3666⟩,⟨(R u21 Z1077 21),Z2052,Z2849,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4020 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),Z2124,(R u57 Z2921 57)⟩,⟨⟨(R u15 Z305 15),Z4113,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1562,Z2341,(R u121 Z3143 121)⟩,⟨(R u76 Z613 76),Z1799,(R (R Z2457 u44 44) u176 176),Z3417⟩,⟨Z896,(R u101 Z1938 101),Z2657,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4039 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R (R Z2191 u44 44) u171 171),(R u121 Z2937 121)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,(R u37 (R u1 Z1666 1) 37),Z2362,Z3199⟩,⟨Z705,(R (R Z1839 u44 44) u164 164),(R u57 Z2490 57),Z3505⟩,⟨(R Z962 u27 27),(R u101 Z1985 101),(R u101 (R u85 Z2742 85) 101),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4072 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2251,(R u57 Z2953 57)⟩,⟨⟨Z469,Z4159,Z469,Z469⟩,Z1732,Z2380,Z3247⟩,⟨(R u15 Z740 15),(R u37 Z1873 37),Z2586,Z3632⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2032 u56 56),Z2797,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4090,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1462 21),(R u37 Z2296 37),(R u121 Z3037 121)⟩,⟨Z512,Z1765,(R u15 Z2400 15),Z3322⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z2625,Z3690⟩,⟨(R u85 Z1103 85),(R u120 Z2056 120),(R u120 Z2888 120),(R Z3988 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
