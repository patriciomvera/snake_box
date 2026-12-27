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
private def s2506578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640232) (lf 57349) (lf 57349)) (lf 12819243183) (lf 9003002018649834406036) (lf 2056419)) (node (node (lf 9887797121271134789636) (lf 15772319828) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4362592303) (lf 105181121531399715726917660) (lf 69827243663423)) (node (lf 14563942551) (lf 127008023109831) (lf 9445746397715736690848) (lf 3326251)) (node (lf 55528894341157) (lf 7449747535) (lf 1941739) (lf 9664200720))) (node (node (node (lf 1597587) (lf 1925172) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 9076798002144061571270) (lf 7852564533)) (node (node (lf 26940249612297) (lf 126459138850916) (lf 26940249612297) (lf 26940249612297)) (lf 581699) (lf 139103053717661) (lf 141304359002337)) (node (lf 2214830101) (lf 119310502125765) (lf 4280131069392286416932) (lf 3178821)) (node (lf 26940786663433) (lf 14966972559) (lf 139104127590573) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 13423370312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 516155) (lf 1008925627905638600) (lf 16577781975)) (node (lf 7748434236364146507923) (lf 97926681079912863791333380) (lf 6376087639) (lf 3326217)) (node (lf 423372451980984334) (lf 876635) (lf 4353927054535982366758) (lf 3178833)) (node (lf 1532077) (lf 14027432137) (lf 16040960233) (lf 548899))) (node (node (node (lf 13355901063) (lf 17046683715) (lf 13355901063) (lf 13355901063)) (lf 4362510365) (lf 1810525) (lf 16846119099)) (node (lf 14295408773) (lf 56630151028807) (lf 1843297) (lf 3178789)) (node (lf 15100813457) (lf 6241755205) (lf 7047274537) (lf 3342701)) (node (lf 15906250925) (lf 14295916691) (lf 1007715) (lf 876579)))) (node (node (node (node (lf 155655) (lf 16912449576) (lf 155655) (lf 155655)) (lf 35737416622121) (lf 1761367) (lf 1859763)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 8523341871) (lf 123709890977949) (lf 572024230804963390)) (node (lf 1319049) (lf 8486430125394151096454) (lf 106993846205060452603936802) (lf 3227955)) (node (lf 94569074278532) (lf 5302181903) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 4630585349) (lf 1597504) (lf 4630585349) (lf 4630585349)) (lf 1532083) (lf 9076798002144061472918) (lf 16443547861)) (node (node (lf 2951695242168969052172) (lf 139653278580836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1630403) (lf 9298154428528259072156) (lf 3187075)) (node (lf 990879889489084564) (lf 128107668906183) (lf 8707908163813707907236) (lf 3342661)) (node (lf 468396903785332744) (lf 53331750412305) (lf 69826438291503) (lf 123155772080156))) (node (node (node (lf 2617319431) (lf 14362894422) (lf 2617319431) (lf 2617319431)) (lf 8254906427) (lf 8255152219) (lf 8523849851)) (node (lf 46732801122323) (lf 112713432342661) (lf 8523604055) (lf 3326223)) (node (lf 6509830173) (lf 1794253) (lf 127008828350631) (lf 3244381)) (node (lf 1925295) (lf 15101206729) (lf 17248919785) (lf 13422362659))) (node (node (node (lf 40134925950983) (lf 123158724870216) (lf 40134925950983) (lf 40134925950983)) (lf 8389140509) (lf 68725718605909) (lf 8389615725)) (node (lf 5838659603) (lf 56629748359175) (lf 436900847076114464) (lf 3309861)) (node (lf 417827) (lf 14027432133) (lf 57731139051561) (lf 3309935)) (node (lf 1062946280693858444) (lf 1744981) (lf 811059) (lf 16912449571)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055115281) (lf 423386199232135190) (lf 1024117)) (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 139650796044462) (lf 123709890928845) (lf 140203773386943)) (node (lf 10404369013426366930962) (lf 57729259987013) (lf 59930162520133) (lf 3195197)) (node (lf 56627600613383) (lf 14027448519) (lf 13429788191944845393964) (lf 138548129792016))) (node (node (node (lf 9463472261) (lf 15033172032) (lf 9463472261) (lf 9463472261)) (lf 3557187605) (lf 14564384981) (lf 974951)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 46734412161093) (lf 6510338139) (lf 3260675)) (node (lf 2214780943) (lf 8560226109437932765320) (lf 1892455) (lf 3293511)) (node (lf 368675) (lf 12396644407632502292496) (lf 17114718439) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 1126004372998078618) (lf 8255135771) (lf 8523833403)) (node (lf 46732801122309) (lf 125908377247941) (lf 123710025162959) (lf 3293461)) (node (lf 35736342732817) (lf 1925327) (lf 9076843046387410583718) (lf 3318163)) (node (lf 1417261) (lf 1728595) (lf 1071986469257216176) (lf 14362001443))) (node (node (node (lf 9740205138888510980100) (lf 15772221512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11658630516849915559964) (lf 68725987057749) (lf 563017031416119388)) (node (lf 14429642899) (lf 98531217785703672605851654) (lf 141302345490593) (lf 3227943)) (node (lf 1466531) (lf 15906480325) (lf 15638257865) (lf 3219847)) (node (lf 3288719375) (lf 51132995510293) (lf 2056437) (lf 426024)))) (node (node (node (node (lf 1204359) (lf 15033172020) (lf 1204359) (lf 1204359)) (lf 11879702673) (lf 122610110882003) (lf 8389566565)) (node (node (lf 113261375774854) (lf 15033262176) (lf 113261375774854) (lf 113261375774854)) (lf 4362477601) (lf 123709890863261) (lf 9445881521099197104318)) (node (lf 119859250954395) (lf 468418346611163204) (lf 59930162274341) (lf 3326269)) (node (lf 15503515783) (lf 14966972615) (lf 16980484301) (lf 10469310492))) (node (node (node (lf 11074117765) (lf 1925184) (lf 11074117765) (lf 11074117765)) (lf 1564851) (lf 123709622493385) (lf 7986798679)) (node (node (lf 1812111379) (lf 17047576702) (lf 1812111379) (lf 1812111379)) (lf 55530236715013) (lf 69825498701903) (lf 3178761)) (node (lf 4228079639) (lf 647245) (lf 61029808136231) (lf 3244363)) (node (lf 876603) (lf 15101206735) (lf 17114718383) (lf 426019))) (node (node (node (lf 11208302727) (lf 1597547) (lf 11208302727) (lf 11208302727)) (lf 3959857181) (lf 16846135515) (lf 16980599003)) (node (lf 14295408787) (lf 8412634141899923931268) (lf 140202699579599) (lf 3277083)) (node (lf 10625756967207516209168) (lf 1679437) (lf 7047274597) (lf 3178861)) (node (lf 368677) (lf 6107619411) (lf 958563) (lf 15301640227))) (node (node (node (lf 9731907717) (lf 123159530176596) (lf 9731907717) (lf 9731907717)) (lf 11658900732827557789724) (lf 68725987057693) (lf 1153060609606910172)) (node (lf 14429642899) (lf 113812943986823) (lf 9445746397716005191888) (lf 3195179)) (node (lf 55528357437477) (lf 8707854109071898083468) (lf 893035) (lf 85771570872336)) (node (lf 7449468967) (lf 4280059003001081724948) (lf 2056439) (lf 13422362664))))) (node (node (node (node (node (lf 155653) (lf 15435874344) (lf 155653) (lf 155653)) (lf 11879702671) (lf 9002984002601856041108) (lf 2056403)) (node (node (lf 86321394720901) (lf 138552693194836) (lf 86321394720901) (lf 86321394720901)) (lf 69823350956079) (lf 105181121517887267174711324) (lf 69826438225983)) (node (lf 1319061) (lf 118211393151111) (lf 9445746396616225063072) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 5436465167) (lf 1958123) (lf 9664225296))) (node (node (node (lf 873787397950718084) (lf 16912449588) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 8191327264458147414166) (lf 7852433461)) (node (node (lf 44533509398537) (lf 15301697636) (lf 44533509398537) (lf 44533509398537)) (lf 680003) (lf 139103053652125) (lf 17249067233)) (node (lf 6241394717) (lf 128106595147973) (lf 4280131071041755185188) (lf 3227973)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 9298226494919463764140) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (lf 483379) (lf 1794139) (lf 2023655)) (node (lf 1220629) (lf 97926681115943859833552900) (lf 8523604059) (lf 3244301)) (node (lf 423372451980951566) (lf 12175328519692063703106) (lf 135805726957799) (lf 3211601)) (node (lf 1925293) (lf 15101206733) (lf 16040960209) (lf 1597475))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (lf 8389140533) (lf 53332555817045) (lf 9372081034554964132026)) (node (lf 117108525670533) (lf 43435608825863) (lf 53332690051153) (lf 3195173)) (node (lf 1335331) (lf 7315497029) (lf 57731273269289) (lf 3211631)) (node (lf 11611185293) (lf 14698602707) (lf 1007699) (lf 1925155)))) (node (node (node (node (lf 286727) (lf 17046683688) (lf 286727) (lf 286727)) (lf 26941189333009) (lf 47834326425623) (lf 1728691)) (node (node (lf 112710479093893) (lf 126458199326806) (lf 112710479093893) (lf 112710479093893)) (lf 11732696719620923932718) (lf 139103053766869) (lf 572024230268092478)) (node (lf 1777825) (lf 8486466157489704943750) (lf 15504023779) (lf 3277107)) (node (lf 1368103) (lf 7449862223) (lf 68726792429645) (lf 125353990062096))) (node (node (node (lf 2483200005) (lf 13422362688) (lf 2483200005) (lf 2483200005)) (lf 1466515) (lf 9076798001593970114710) (lf 138554908639444)) (node (node (lf 88520417992841) (lf 15435915366) (lf 88520417992841) (lf 88520417992841)) (lf 1728707) (lf 1826911) (lf 3195139)) (node (lf 990879889489084556) (lf 128106595147913) (lf 9003056068993060733092) (lf 3162439)) (node (lf 468400752277372936) (lf 53331750395977) (lf 13503584176538450182222) (lf 125354795368476))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (lf 8254873627) (lf 6241869851) (lf 8389615707)) (node (lf 29139004465157) (lf 125908377215173) (lf 8523604047) (lf 3178773)) (node (lf 4362346513) (lf 1925325) (lf 9076870068535266394310) (lf 3277149)) (node (lf 1532067) (lf 123709085524113) (lf 17248886961) (lf 13423108168))) (node (node (node (lf 40134925950981) (lf 125357748158536) (lf 40134925950981) (lf 40134925950981)) (lf 3557138461) (lf 51133398294557) (lf 8389615709)) (node (lf 5838659591) (lf 56630687948871) (lf 53332622934048) (lf 3326245)) (node (lf 811043) (lf 14832771277) (lf 7047028777) (lf 3342703)) (node (lf 1433647) (lf 51132995625029) (lf 679987) (lf 16912769148)))) (node (node (node (node (lf 1106053) (lf 13422362676) (lf 1106053) (lf 1106053)) (lf 35737416605713) (lf 531476438915366934) (lf 958565)) (node (node (lf 3154255887) (lf 139652339056726) (lf 3154255887) (lf 3154255887)) (lf 4362592305) (lf 139103322218709) (lf 9445881521099734106334)) (node (lf 102814874558611) (lf 40136939708425) (lf 59930162520101) (lf 3244349)) (node (lf 10846892702916925472774) (lf 14966989007) (lf 16980484325) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 15301640256) (lf 11074084997) (lf 11074084997)) (lf 29140480991253) (lf 123709622509769) (lf 974935)) (node (node (lf 7674638256168252850312) (lf 16912449643) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 55530505183301) (lf 53332690001999) (lf 3293443)) (node (lf 4228128791) (lf 8560262138234951729288) (lf 61029942616135) (lf 3342663)) (node (lf 483373) (lf 123709085573321) (lf 16040911055) (lf 139648446742556))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 4362559541) (lf 4501428942933745877018) (lf 8255135803)) (node (lf 10182836931262867980292) (lf 125907840311429) (lf 140202833862871) (lf 3326229)) (node (lf 53328528777233) (lf 1794243) (lf 9076870068535266164902) (lf 3162467)) (node (lf 3288703013) (lf 5839167571) (lf 1153052362329948336) (lf 14362632278))) (node (node (node (lf 9731907719) (lf 138551887888456) (lf 9731907719) (lf 9731907719)) (lf 11658900736126495391788) (lf 53332555767837) (lf 9445872513900345131228)) (node (lf 1237127) (lf 98531217821735768159698950) (lf 123709890961617) (lf 3309863)) (node (lf 1859747) (lf 13758931085) (lf 15638241481) (lf 3277179)) (node (lf 7449485359) (lf 522468140014780484) (lf 2007267) (lf 524328)))) (node (node (node (node (lf 1335431) (lf 15301640244) (lf 1335431) (lf 1335431)) (lf 11879686289) (lf 122610110881991) (lf 8389566549)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 35738289045536) (lf 139103322218653) (lf 9445881518900173848766)) (node (lf 119859250946194) (lf 468414498119122952) (lf 4280131071041755430980) (lf 3244351)) (node (lf 1035923583015338118) (lf 16040714439) (lf 16980484269) (lf 10469408796))) (node (node (node (lf 13221601413) (lf 16912449600) (lf 13221601413) (lf 13221601413)) (lf 1466535) (lf 15101272277) (lf 17114783975)) (node (node (lf 3422724115) (lf 139654889193596) (lf 3422724115) (lf 3422724115)) (lf 55531042086981) (lf 6510338127) (lf 3211529)) (node (lf 6375858199) (lf 745549) (lf 4353927054535982596166) (lf 3260747)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 140203773452495) (lf 1335348))) (node (node (node (lf 13355786375) (lf 1925315) (lf 13355786375) (lf 13355786375)) (lf 8389091381) (lf 14967070931) (lf 16980598971)) (node (lf 117108525670547) (lf 8412670172895966150788) (lf 1008928926708973774) (lf 3293467)) (node (lf 10805813393) (lf 5436448837) (lf 57731273498697) (lf 3195245)) (node (lf 7315234853) (lf 5839151123) (lf 1007735) (lf 15302156388))) (node (node (node (lf 13490004101) (lf 125358553464916) (lf 13490004101) (lf 13490004101)) (lf 1564735) (lf 68725718556749) (lf 1139548161054703836)) (node (lf 14429642887) (lf 127008023060679) (lf 8302034753247350751392) (lf 3244331)) (node (lf 29139809902597) (lf 1695823) (lf 909419) (lf 9663963152)) (node (lf 7449600047) (lf 522468140014665748) (lf 2023651) (lf 14227767336))))) (node (node (node (node (node (lf 286725) (lf 876584) (lf 286725) (lf 286725)) (lf 11745419407) (lf 9003002017000365523092) (lf 2056371)) (node (node (lf 112709673787525) (lf 139652204838996) (lf 112709673787525) (lf 112709673787525)) (lf 8523358271) (lf 123709890978005) (lf 572024230805094494)) (node (lf 1220745) (lf 127008023044231) (lf 1859683) (lf 3244337)) (node (lf 88255274378863047984037892) (lf 6375989319) (lf 1925347) (lf 116557896908816))) (node (node (node (lf 1089541) (lf 17046683700) (lf 1089541) (lf 1089541)) (lf 3959840787) (lf 9076798002144061571222) (lf 16980549861)) (node (node (lf 44533509529617) (lf 15772450916) (lf 44533509529617) (lf 44533509529617)) (lf 811075) (lf 9298167940976811344076) (lf 17249050849)) (node (lf 6241361941) (lf 110514274869385) (lf 9003074085041039229124) (lf 3260741)) (node (lf 216195324652584968) (lf 1712209) (lf 1957999) (lf 116558702215196))) (node (node (node (lf 1006706695) (lf 14228676692) (lf 1006706695) (lf 1006706695)) (lf 483355) (lf 6376104027) (lf 2023639)) (node (lf 29139004465171) (lf 117111747322053) (lf 69825364418639) (lf 3244303)) (node (lf 1318945) (lf 1695949) (lf 131407277777095) (lf 3293521)) (node (lf 1433763) (lf 123709085556881) (lf 16040927441) (lf 1335363))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 4362444829) (lf 68725987057755) (lf 2072701)) (node (lf 954848892909928580) (lf 56630687899719) (lf 53332555735073) (lf 3227941)) (node (lf 303139) (lf 5167947789) (lf 7047258185) (lf 3244399)) (node (lf 15906218149) (lf 14430134419) (lf 1007667) (lf 1335403)))) (node (node (node (node (lf 548871) (lf 524340) (lf 548871) (lf 548871)) (lf 35737416622097) (lf 52232641372183) (lf 9224480056518695862450)) (node (node (lf 112711552835717) (lf 14362173526) (lf 112711552835717) (lf 112711552835717)) (lf 17114325179) (lf 121510733455517) (lf 572022031244836926)) (node (lf 1777801) (lf 1646665) (lf 8634112179769926238370) (lf 3309875)) (node (lf 25841275035655) (lf 7449731087) (lf 68726792429613) (lf 126453501706256))) (node (node (node (lf 4630683653) (lf 14227767360) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 123709622509781) (lf 2023543)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1859779) (lf 53332690034775) (lf 3227907)) (node (lf 990879889489035404) (lf 8560262142083443769540) (lf 9003074083391570215076) (lf 3211591)) (node (lf 468400752277356552) (lf 53331750363153) (lf 13503516619794991923246) (lf 126454307012636))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (lf 12819325083) (lf 6376087635) (lf 8389615675)) (node (lf 46731190509573) (lf 117111478853765) (lf 123710025195735) (lf 3227925)) (node (lf 6509830161) (lf 1695939) (lf 9076870068535266394278) (lf 3293533)) (node (lf 1925307) (lf 14027399313) (lf 1153052362330144976) (lf 14227767331))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (lf 8389042221) (lf 68725718605853) (lf 68727329366109)) (node (lf 1252047976952643590) (lf 56630687883271) (lf 53332622835744) (lf 3162407)) (node (lf 1351843) (lf 15906513101) (lf 15638257893) (lf 3252619)) (node (lf 3288719399) (lf 51132995624981) (lf 4501537042519412064306) (lf 17046683683)))) (node (node (node (node (lf 1335429) (lf 14227767348) (lf 1335429) (lf 1335429)) (lf 35737416572945) (lf 531472590289027094) (lf 958549)) (node (node (lf 3154239495) (lf 125359358771296) (lf 3154239495) (lf 3154239495)) (lf 4362592289) (lf 123709890928797) (lf 9445881521099734106302)) (node (lf 120407060603027) (lf 44535120453641) (lf 55531981545509) (lf 3277117)) (node (lf 10847144907794593103878) (lf 16040730831) (lf 15906676941) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 15435874368) (lf 13221568645) (lf 13221568645)) (lf 3557072917) (lf 15101272279) (lf 8523800679)) (node (node (lf 7674638256168252833928) (lf 16913358972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 55531042054213) (lf 69825498701911) (lf 3326211)) (node (lf 6375612439) (lf 8560262142083443769480) (lf 61029808365639) (lf 3162443)) (node (lf 483375) (lf 14027448521) (lf 16040911023) (lf 327715))) (node (node (node (lf 9597689991) (lf 15436636262) (lf 9597689991) (lf 9597689991)) (lf 4362559517) (lf 14967087323) (lf 114248139091603012690067514)) (node (lf 10182981046450943836164) (lf 125908377182341) (lf 140202833862863) (lf 3227927)) (node (lf 53330676293661) (lf 1925339) (lf 9076870067985174806694) (lf 3309923)) (node (lf 401453) (lf 6107603027) (lf 1153052362061512880) (lf 15033172003))) (node (node (node (lf 110510650499207) (lf 139651399532616) (lf 110510650499207) (lf 110510650499207)) (lf 11658900736126495391772) (lf 68725987057741) (lf 1153060609606975724)) (node (lf 14429642887) (lf 118211393167559) (lf 141302345474257) (lf 3326247)) (node (lf 1351717) (lf 15906611405) (lf 128108541542600) (lf 3309947)) (node (lf 4228243495) (lf 522468140014780436) (lf 2007251) (lf 548904)))) (node (node (node (node (lf 1597575) (lf 15435874356) (lf 1597575) (lf 1597575)) (lf 97318457409680) (lf 122609976631495) (lf 8389566517)) (node (node (lf 26939175854089) (lf 138553498501216) (lf 26939175854089) (lf 26939175854089)) (lf 1597507) (lf 139103053717709) (lf 9408965512754617893054)) (node (lf 1286173) (lf 468418346611163144) (lf 4280131071041755430948) (lf 3277119)) (node (lf 26940786663461) (lf 13893165199) (lf 15906480301) (lf 10469507100))) (node (node (node (lf 13221666949) (lf 17046683712) (lf 13221666949) (lf 13221666949)) (lf 1564839) (lf 14564368585) (lf 17114783959)) (node (lf 5570207763) (lf 55531042021381) (lf 8523620447) (lf 3227913)) (node (lf 279240770828025870) (lf 876621) (lf 4353927054535982596134) (lf 3293515)) (node (lf 1433773) (lf 14027448465) (lf 140203773452463) (lf 524323))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (lf 8389091357) (lf 14967070875) (lf 17114816731)) (node (lf 10537312389) (lf 1630279) (lf 1144037465621479630) (lf 3244321)) (node (lf 15100813469) (lf 6241787981) (lf 57731273498665) (lf 3244397)) (node (lf 892973) (lf 14430150867) (lf 974931) (lf 15435874339))) (node (node (node (lf 13490069641) (lf 126458065109076) (lf 13490069641) (lf 13490069641)) (lf 4362592315) (lf 51132995575837) (lf 1153060609204256988)) (node (lf 10134659209) (lf 118210990497927) (lf 9445746397716005191840) (lf 3260715)) (node (lf 55528894308389) (lf 5436465223) (lf 876643) (lf 9664004112)) (node (lf 4058562945784431820814) (lf 9003002018649834406084) (lf 2023635) (lf 14362001448))))) (node (node (node (node (node (lf 548869) (lf 1925160) (lf 548869) (lf 548869)) (lf 1450033) (lf 9003002018649834291348) (lf 1859795)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 8523341883) (lf 139103322218715) (lf 572024230805094462)) (node (lf 1777813) (lf 7896134315035445444742) (lf 6913040483) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 7449731143) (lf 2056427) (lf 117657408552976))) (node (node (node (lf 1409359877) (lf 548928) (lf 1409359877) (lf 1409359877)) (lf 11289668610479358230546) (lf 9076770979996205891734) (lf 16980549845)) (node (node (lf 2951695233922430500872) (lf 138553766936676) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1614019) (lf 9298167940976811278492) (lf 3162371)) (node (lf 88521223348365) (lf 114912455614601) (lf 9003074085041039229092) (lf 3293509)) (node (lf 468400752277372964) (lf 53331750412361) (lf 69826438291535) (lf 117658213859356))) (node (node (node (lf 1543577607) (lf 14362001475) (lf 1543577607) (lf 1543577607)) (lf 1007675) (lf 6241869907) (lf 2056315)) (node (lf 46731190509587) (lf 125907840344261) (lf 6376054863) (lf 3293455)) (node (lf 4362346525) (lf 1679555) (lf 128108608413863) (lf 3178845)) (node (lf 1532079) (lf 14027432081) (lf 17248936145) (lf 1597603))) (node (node (node (lf 22541129293831) (lf 117661166649416) (lf 22541129293831) (lf 22541129293831)) (lf 8389140525) (lf 53332555816989) (lf 68727732019293)) (node (lf 1237015) (lf 47833655336967) (lf 53332622934096) (lf 3260709)) (node (lf 319523) (lf 7315628109) (lf 7047258153) (lf 3285391)) (node (lf 15906218125) (lf 14698569875) (lf 811091) (lf 1925283)))) (node (node (node (node (lf 286739) (lf 548916) (lf 286739) (lf 286739)) (lf 35737416605737) (lf 531476438915366982) (lf 2007157)) (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 17114325167) (lf 139103053766813) (lf 141304358756543)) (node (lf 972865490509791368) (lf 44535120453701) (lf 1876069) (lf 3178813)) (node (lf 56628003282983) (lf 4058707078566841466894) (lf 13429720636300764741676) (lf 15771762704))) (node (node (node (lf 4630814725) (lf 14362001472) (lf 4630814725) (lf 4630814725)) (lf 3557187621) (lf 119311441764553) (lf 1040503)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1613893) (lf 69825498701915) (lf 3252619)) (node (lf 4228128795) (lf 7969930299079227113608) (lf 9003074085041038983332) (lf 3227975)) (node (lf 385069) (lf 12396576851988690042896) (lf 13503584176538449985582) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 15301640259) (lf 2617434119) (lf 2617434119)) (lf 16845856923) (lf 8255168603) (lf 8523833435)) (node (lf 46732801187861) (lf 125907571875973) (lf 140202833862875) (lf 3277077)) (node (lf 6510092321) (lf 1794255) (lf 8781695141208057757862) (lf 3342685)) (node (lf 1053944579064430754) (lf 15101206673) (lf 1153052362330144944) (lf 14228414548))) (node (node (node (lf 9740061023700435124228) (lf 13422649416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8389042205) (lf 53332555767885) (lf 8389501021)) (node (lf 1237139) (lf 98530627489893313900199942) (lf 53332488618016) (lf 3211559)) (node (lf 1368227) (lf 14832738501) (lf 128108608659657) (lf 3187075)) (node (lf 4228259887) (lf 46734814781461) (lf 2023669) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 14362001460) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 531476438915268630) (lf 958517)) (node (node (lf 9961593105863934074886) (lf 126458870415456) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35738356162593) (lf 139103322218701) (lf 9445881521099733975230)) (node (lf 120409073885339) (lf 44535120437257) (lf 59930430971973) (lf 3309885)) (node (lf 15503581351) (lf 14027448463) (lf 15906676909) (lf 10940022812))) (node (node (node (lf 10000375941) (lf 876608) (lf 10000375941) (lf 10000375941)) (lf 522446697188851732) (lf 14564384969) (lf 8523800663)) (node (node (lf 1543675923) (lf 17046683755) (lf 1543675923) (lf 1543675923)) (lf 46734143692805) (lf 6510338135) (lf 3350935)) (node (lf 6375612431) (lf 8560262142083443753096) (lf 56631493189671) (lf 3195211)) (node (lf 483363) (lf 114912858284177) (lf 17114718415) (lf 1335336))) (node (node (node (lf 10134560903) (lf 1925187) (lf 10134560903) (lf 10134560903)) (lf 8389140539) (lf 14832853203) (lf 17114833147)) (node (lf 10537312403) (lf 7822338331541218279556) (lf 140202699612375) (lf 3244315)) (node (lf 53330676293649) (lf 1053962173398220994) (lf 1908841) (lf 3342691)) (node (lf 7315267629) (lf 5704933395) (lf 1153051262549885104) (lf 15033720928))) (node (node (node (lf 13490004103) (lf 117661971955796) (lf 13490004103) (lf 13490004103)) (lf 11658900736126495326236) (lf 53332555702301) (lf 1153060609606975708)) (node (lf 1761431) (lf 127007486189767) (lf 123709890896033) (lf 3162411)) (node (lf 29140078370853) (lf 15906480269) (lf 1925227) (lf 3342715)) (node (lf 3154436111) (lf 522464291522641940) (lf 2007219) (lf 1597480)))) (node (node (node (node (lf 1335443) (lf 876596) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 122609976533143) (lf 7852564565)) (node (node (lf 44533509398543) (lf 139653010145376) (lf 44533509398543) (lf 44533509398543)) (lf 565315) (lf 121510330736797) (lf 17249067261)) (node (lf 1946378261) (lf 468418346611146760) (lf 4280113054993776934948) (lf 3350935)) (node (lf 22542605918217) (lf 16040845519) (lf 139104127590605) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (lf 1107989973884518550) (lf 15101272265) (lf 2089207)) (node (lf 3422740499) (lf 97926090784102505085681668) (lf 69825364451415) (lf 3293449)) (node (lf 423355958903881742) (lf 745551) (lf 4353900032388126785574) (lf 3342667)) (node (lf 1417379) (lf 123709085556937) (lf 9372022478413690945710) (lf 1335360))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (lf 4362510381) (lf 9224371956933029675162) (lf 17114816699)) (node (lf 14295474325) (lf 47834058006599) (lf 1144036915530088654) (lf 3326241)) (node (lf 123705863938193) (lf 7315529805) (lf 7047274569) (lf 3309933)) (node (lf 11879686309) (lf 14698586323) (lf 974899) (lf 15436374118))) (node (node (node (lf 900799099506311300) (lf 14227955796) (lf 900799099506311300) (lf 900799099506311300)) (lf 69823350956091) (lf 68725718556701) (lf 2089087)) (node (lf 1319063) (lf 127007083520135) (lf 9445746397716005126304) (lf 3309867)) (node (lf 55528088969221) (lf 6376005711) (lf 1007723) (lf 9664102416)) (node (lf 11879702695) (lf 8117540287063797563540) (lf 2023603) (lf 15033172008))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a32ac57f0ca9 0x12cc20748bd85ca 0x192434448bf85d6 0x230e1e984129183) (w 0xfca462c0dd0311 0x1a22463c6710bc6 0x1042464c5dd0bc6 0x242208c4170bba)) (q (w 0x17c433c441786e6 0x136421046798cfa 0xb94208467d8c7a 0x14a42f9852e9197) (w 0x17fc304854c8a53 0x17fe31f86928a5f 0x23362fe86030d25 0x10042c9803d05b1))) (q (q (w 0x189c32c867307fa 0x17d41ff48cf87be 0x180c20043ff880e 0x19ca203c6270ce6) (w 0xfd2468c6270cae 0x18f421248d387a6 0x108c2fe842891ab 0x10a626882f50847)) (q (w 0x235e41185931035 0x2366441859310f5 0x14ea46dc5f90ce5 0x10f440a48dd8a0e) (w 0x164c46848df9026 0x20b441d883d1066 0x238e3b8873691c3 0x19da472c3c909f1)))) (q (q (q (w 0x10f443c48e78cae 0x10ec43248e990d2 0x221a474c8e9087e 0x219a475c869086e) (w 0x23ae4758435087e 0x1492476c5e70a3d 0x23c616588ef8b26 0x23ce415843d1059)) (q (w 0x1a1247ac2fb084d 0x178c34248f78c92 0xfea47dc40f11f3 0x23f623983fb8c2a) (w 0x20c247fc2c507f9 0x227a480c82b087e 0x19d2481c875087e 0xbf421149058cae))) (q (q (w 0x239a484c4d3120f 0x18541fc490b8d42 0x2436317868687f3 0x140a487c2c507fd) (w 0x164c33c49118792 0x245631388149227 0x1cf248bc62f0d11 0x6ec1a186ff0ea2)) (q (w 0xe241c688fa9233 0x23ee17e8022871b 0x1c060dd86b70e01 0xfda48dc5f5084d) (w 0x1db436a491d87a6 0x1e6c06f88148dab 0xccc1b48334923f 0x248e25584ec9243))))) (q (q (q (q (w 0x128c492c5990cf1 0x24a614681ce924f 0x23ea491c9230849 0x141c28f48fb8552) (w 0x24b60ae88309257 0x2472497c5890cf1 0x1334483491d8c2a 0x24c60ae810e920f)) (q (w 0x117a499c64f0d11 0x17ac1fb49358cb2 0x1bfe37f81ba926f 0x24e61f3811508bd) (w 0x243a22cc4590c19 0x1f4087493b893e 0x24fe165852a927b 0x16b41a188e30ec5))) (q (q (w 0x2506142829a91c7 0x195c3494943829e 0x251e3b686ac928b 0x1ce24a4c0110df6) (w 0x251e1a18011128e 0x103a4a5c76d0e71 0x14924a6c637096a 0x167c293494f8b3e)) (q (w 0x254e25e84ec92a3 0x146a35ac6b70d69 0x183235bc3f30bce 0xf8c33089558452) (w 0x255e0be81a68cc3 0x25661e98637081d 0x18324adc6490ce1 0x33c1fa495d8cb2)))) (q (q (q (w 0x147a4afc62308e6 0x20aa4b0c17d0ad2 0x17324b1c833056a 0x168c0f0c5d503c2) (w 0x197c0e745a38b9a 0x259e15a83f292cb 0x1ab635786ad0021 0x17ae11b85eb07e9)) (q (w 0x1abe40982b51035 0x19c24b4c7010ed5 0xeb43bf496b86c6 0x25264a481ba92db) (w 0x19c237dc6fb0375 0xd0a4b7c3f50bc6 0x24dc11b47398e72 0x20c09649378c46))) (q (q (w 0x25ce15783f692e3 0xfca4bac5e50d11 0x1a9c008497788de 0x11cc27546a78d52) (w 0x256625a89588d53 0x25924bcc0e70821 0x12ac27549658b0e 0x25f632b869492f7)) (q (w 0x7ec2d6827f12d1 0x6a24b4c6850d12 0x2c24bfc17d0ad2 0x12d440549818436) (w 0x1e405749838ffa 0x261e2508400930b 0x10924c4c14909d5 0x20c4c2498b87ba)))))) (q (q (q (q (q (w 0x263e137879c931b 0x264626482850d11 0x264e11b85e90a39 0x26562ea836d0b9d) (w 0xfd2102c2050131 0xf24197499788fe 0x133421049998866 0xf94213499b87c6)) (q (w 0xff24cec64501f2 0xabc296499f85a2 0x268e30f83f69343 0x14f24b1c83312c6) (w 0x78c09649a58a0e 0x169c2d48918934f 0x26ae2f3853e9353 0x140a4d6c50b0a99))) (q (q (w 0xfda4d7c497077e 0x26c618683d30d5e 0x14024d9c3b90a01 0x14fa4dac3b909a2) (w 0x1a124dbc50705ca 0xb7429f49b98b4a 0x26f631788c09377 0x152a4dfc2af0a3d)) (q (w 0x26ac20749c18b4a 0x18441fa49ab85ca 0x21b24e1c47f07a6 0x19d24e2c56b0ac2) (w 0x19d445a49c78b26 0x272e17284149393 0x230a4e6c05b0aa1 0x273e26488c38c66)))) (q (q (q (w 0x140a4e8c6410aa9 0x1ad400849d386da 0x275631d854c8d6b 0x142c2b686410aa1) (w 0x2766036831e93af 0x39c07b89cf111d 0x276e31b8990939f 0x2352147c28f1251)) (q (w 0x141c29f492989a6 0x18dc324899093bb 0x26de31c89b69323 0x277e1e485710669) (w 0x27024f0c4930801 0x33c4cb49c185ba 0x142c2a549978c46 0x279601a840293c7))) (q (q (w 0x1a6c34b85b912c9 0xd0c4a5872293cf 0x1804296494b8582 0x1a6a4f5c67313d3) (w 0x105a34cc6990bf2 0x17410244178076 0x8162c3866280bb 0xc2a2dfc5830b7d)) (q (w 0xaa4184430b8552 0x1436156850c8613 0xb6a183c2a9060d 0xa9c16b42db854e) (w 0xb6615382d885af 0x66a214c4330851 0x5b40c4419b82de 0x16462bc85908313))))) (q (q (q (q (w 0x64a2c7c5790b1d 0x59c0ca419382ce 0x89e0b48226832b 0xb0a331c16d1189) (w 0xa7c16042c3853e 0xbbe15082ee8583 0xbc2179c2a105e5 0x5940c142f18542)) (q (w 0x16be2bd85ae8307 0x16aa15fc29f057d 0x15ec2d645ab8af6 0x14262be85088b5b) (w 0x61a0c2c1650309 0x10cc484418782ca 0x231631289508d37 0x2632484c629127d))) (q (q (w 0x156c4db493f82b6 0x22f631c88bc92a3 0x258245fc639117d 0x18944f549618c42) (w 0x233e1a988ce931b 0x26221c6c4c50719 0x15ec4d449b788f2 0x272e31c89ca9353)) (q (w 0x42359c6b30021 0x1ac400846ab8d56 0x1ac637b81ba8023 0x6ea37bc6f90375) (w 0x1c2411341bb8dfa 0x1bf638582268df3 0xd0a113c70d044d 0x1cdc1a147098e6a)))) (q (q (q (w 0x1c3639d83428e17 0xd0a39ac73d0685 0x1d5c28443438e7e 0x1cee3aa85088e6f) (w 0x1952284c7530a11 0x1ddc32a473d8ee6 0x19563ba86548e7f 0x1caa376c76f0dd9)) (q (w 0x1dbc358472b8ede 0x1c263b787088d63 0x1b8a284c76f0a11 0x1dc438846e38ee2) (w 0x1d4e3b8875a8e23 0x1bda355c7710d55 0x1dc438546f78ee2 0x1af63b686bc8e17))) (q (q (w 0x1b92366c76d0d99 0x1db437846e58eda 0x1c8e3b687228de3 0x1be2397c76d0e5d) (w 0x1d9c37346f98eda 0x1c963b387248dcf 0x6ea008c7670021 0x1d9c38641bb8ece)) (q (w 0x1afe3a886be8e1b 0x1b42363c7510d8d 0x1d4436d46d18ea2 0x1c9e3a887268db7) (w 0x1d12398c7510e61 0x1d443a647458ea2 0x1ace3a886b28e9b 0x1b2239ac7510e69))))))) (q (q (q (q (q (q (w 0x1c7c37546c98e3e 0x1bd638f86f48dd7 0x1b4a360c71f0d81 0x1c7c38c46d38e3e) (w 0x1b7e38f86de8e33 0x8a383c71f0e0d 0xd34011471f90b6 0xaae1558022869b)) (q (w 0x8a153c2a70045 0x216401147518f86 0xa7614e80228eab 0x8a154c2a90045) (w 0xd1c01142ad855a 0xd4e1a98022868f 0x8a3abc7f70045 0x2104011475b90a2))) (q (q (w 0x1db642280228ecf 0x8a3b7c8290045 0x218c011477190be 0x1dd642480228ee7) (w 0x8a3bbc8550045 0x204401147c3909a 0x8e3d080228fef 0xd5a010c02106ad)) (q (w 0x5c1ab47a18f8e 0x7600e8356802f 0x1c7a1abc7e70f41 0x5cc286471f8fce) (w 0x58e0b187508a1b 0xa723a8c7e50ea9 0x5cc156429d8f8a 0x1cde0b58736855b)))) (q (q (q (w 0x142239dc16b0e75 0x1edc3ab450982d6 0x1d5e3ed875a8eab 0x1db23adc7cb0ecd) (w 0x1efc3b747678f9e 0x1dbe3f587708edb 0x1dd23b8c7ef0ee5 0x1f7c3bb47738fa6)) (q (w 0x1dde3eb87c28eeb 0x8a3d0c7bb0fed 0xd2446740238f2e 0xe3631b838c8f87) (w 0x264a3e3c5e9046d 0x3bc3b647cb82fa 0x5f429147cf81e6 0x98413187b08fef))) (q (q (w 0x15ac2b3886a9023 0x15cc16583369053 0xcda422c3c91083 0x21262b983c9059e) (w 0x213607980ef054d 0x21462ca83c30b99 0x215626784d50039 0x21ea42cc0cf07ed)) (q (w 0x207242dc6150c26 0x1ab242fc81305ca 0x104c20883db05ce 0x131c260873487b7) (w 0x22a415a887490c7 0x21ec2b28864919f 0x27ae134879a9327 0xee427c49ed84c6))))) (q (q (q (q (w 0x185c40d49ef89aa 0x3bc3d049f18c26 0xabc20249f381e6 0x14742f0867093eb) (w 0xf544a349f78c32 0x6444a4494787ae 0x195c34b4949831e 0x5d40c581a693f3)) (q (w 0x27f625e84ea93f7 0x109a499c4af1265 0x12c427549ff8c06 0x59c0b281a69403) (w 0x281623183429407 0x2802503c0c307ed 0x118c1f94a0988c6 0x283625784ea9417))) (q (q (w 0x18f44fc4a0f88c6 0x284e230892e9423 0x283250ac6310a75 0xbe41974a0d88ce) (w 0x23fe24e88fe85f3 0x5c00e80210ed9 0x5c00e8770942f 0x11841fa4a199172)) (q (w 0xa1c3444a1b8cf6 0x287632884bd050f 0x5940b5851d0fb1 0x288625d84ec943f) (w 0x288e1b9803b05b1 0xa6a512c57f0ce1 0x7cc3434a278502 0xa7c1f94a2983de)))) (q (q (q (w 0x7cc3464a2b8546 0x28be10b8a2d83de 0x28c634385a50ba5 0xebc3a18a090e15) (w 0x1c243ac85909467 0x15e40eb835f146b 0x28d62bc8a34946f 0x1c0a51cc5ad0d09)) (q (w 0x148a381c2170d62 0x1c243a04a3b805a 0x108251fc3af147b 0x1642520c64105f6) (w 0x1ad43944a4383ae 0x291614f802d057e 0x291e1ee842f0849 0x2512524c69f1289))) (q (q (w 0x15f428e4a4b8b62 0x293e34f8a10949b 0x2892528c2430bd9 0x141c2f64a258af2) (w 0x59c0b281a894a7 0x162c15d86b694ab 0x29663a283ae94af 0x296e0f981ed1349)) (q (w 0x184c52ec5070a39 0xe141c5853a94bf 0x298e2d885d494c3 0x502532c5070a35) (w 0x5fc51d4a678222 0x29a61d387389477 0x29ae1b083670a45 0x15e452187010ec1)))))) (q (q (q (q (q (w 0x15fc2bd868494db 0x9fc328891694df 0x20ec34f883c94e3 0x29d61b3851a94e7) (w 0x15c453bc2fb0a95 0x18c44ee4a798b62 0x13b41c0868493bb 0x15e45264a7b8972)) (q (w 0x199c28985ec949b 0x29f61c184ec8a27 0x148a53fc03f054d 0x7c45334a818cde) (w 0x8400e875694cf 0x16c434e4a83802e 0xf342b88330950b 0x8fc0c581aa950f))) (q (q (w 0x2a2e13d86889513 0x285a53fc16d14fd 0xd7c35b4a179072 0x1d942d64a8d86b6) (w 0x2a3e10d85d28ecb 0x147a548c6510d0d 0x16dc4a24a938a0a 0x2a5e2cd8904952b)) (q (w 0x8fa54cc69f11cd 0x841544a9b8316 0xd6c1af88c6953b 0x1cd43af858e953f) (w 0x2a8e3b585ac9543 0x2a96043859b03d1 0x1bfa553c47109d5 0xa6a554c209041e)))) (q (q (q (w 0x65c2a64aab8506 0x743b94aad8b6a 0x2abe4478021002e 0x16c421586070a95) (w 0x1a72558c57105f6 0x3ec2134ab38c02 0x114a55ac64505fa 0xf541f94ab7823e)) (q (w 0x1a342ed868a9573 0x1a3632d867a8d17 0x26562b885b11329 0x290621783dd1481) (w 0xb6255dc47909d5 0x26ec2154abd802e 0x12e425787349377 0x2afe33784ea895f))) (q (q (w 0x2862505c3d51415 0x13aa50cc8b90042 0xe6c34e4ac188c2 0x161c34988b89587) (w 0xbf454e4ac58b06 0x25741ab4a9d85ea 0x2b1e15682a902e2 0x2b2603a83cd0669)) (q (w 0xcb2286c5850a19 0xcb2565c335006a 0x3ec2114acd85b6 0xf941554acf85fa) (w 0x2b4e044812c95a3 0x2b562cc849d11a1 0x2b5e18c838509d9 0x2b5a56cc6eb0305))))) (q (q (q (q (w 0x8345134ad7874e 0x289e52d829a841b 0xb6256dca2b1085 0xe9c5104add86e2) (w 0x298653084ec9443 0x1d7a56fc05305dd 0x2b862c782c10e4e 0x2b8e1fa81dd005a)) (q (w 0x18642c582bb118d 0xe041be853a8c33 0x16ba530ca61118f 0xa045134ae58ec6) (w 0xa7c18c883e944f 0x135c2104ae78542 0x29e631e8a7895d3 0x15162a2839b0611))) (q (q (w 0x22f2575c4b709d5 0xecc2804aed8bc6 0x2bc631f897c95df 0x19ca579c4ab122d) (w 0x12ac2074af58d4a 0x2be62c9867295ef 0xc2257dc2b50635 0x109c2688afd80b6)) (q (w 0x1644e64aff884a 0x2c062ca85d6939b 0x1092581c5e30825 0x39c2094b0581ee) (w 0x2c2603b82aa960f 0x230a585c3990611 0x157c4014b0d896e 0x18cc2094b0f8ff2)))) (q (q (q (w 0x1a9c39082c09623 0x2c5625b84e69627 0x2c5e06b80dd0ea9 0x2c660a784b709d9) (w 0x149a4b3c61f12cd 0x1b4c1a14b1b8a16 0x18dc4604b1d874e 0x2c861ee8426963f)) (q (w 0x28d2591c3a50ba5 0x2c9e28f8b2583b6 0xff21c6c38d071d 0xad428f438f87ba) (w 0x2cae24986789653 0x2c82596c3c90bad 0xad41fd40fb81f6 0x2436324890c965f))) (q (q (w 0xfd2598c3c90a01 0x1002226c445089a 0xc22599c3fd007a 0x186c5154b358a16) (w 0x25344304a2b88e2 0xf2421984f8966f 0x38c16683fe9673 0x213c165883e9677)) (q (w 0x2cfe1e784fe967b 0x152a5a0c07d0f05 0x18ec2dd8b4385ee 0x2d1e2b3851e968b) (w 0x2d2631d85b10d25 0x2d2e15182a11299 0x12ac26988c110c1 0x22e045812c969b)))))))) (q (q (q (q (q (q (q (w 0x2d3e26883b309f5 0x25025a8c64114ed 0x15ac3fa4b538296 0xa84032831b16ab) (w 0x135434c4b57853e 0x5c14e4b598b6e 0x2d761dc8b5b8042 0x2d7e03d8b57107d)) (q (w 0xa7c150856b0635 0xa7c0be8b4696c3 0x6225a3c617054a 0x190447a4b6383ca) (w 0x2d761e18b5c91eb 0x19ea5b2c2cb0805 0x2b325b3c6270942 0x191c2f64acd9596))) (q (q (w 0x2dae31389e096d3 0x43a5b6c5990ce5 0x2dbe06e812d0062 0x2dc62128399084d) (w 0xa6a5b9c14f09d5 0x215c5ae4b75842a 0x93c126869696bb 0x10840308424849f)) (q (w 0x2dde181842280c3 0x149a5bcc14f0535 0xb2c2924b7b8b26 0x2d963148b6496fb) (w 0xf74217862711fd 0x189c06f898691ff 0x2dfe1ee8431130f 0xa7c1518a07021d)))) (q (q (q (w 0xbf44904a078c2a 0x2e0e515885c9703 0x19da57cc62515f1 0x180c0304b858c06) (w 0x274c33c4b878bf2 0x2e265b087f493a7 0x2e2e1df82c7065d 0xf0c1dc801d16b9)) (q (w 0x164c33985030cb2 0x725aec8570d4a 0x13e2483c429120e 0xf842004b8d89a6) (w 0x215c00e8b5a971f 0x2dde07a8b7696b7 0x1ec4244b9189a2 0xbf45c589069093))) (q (q (w 0x43a483c07701ea 0xf845b24b8b8186 0x2e5626689349727 0x2e5e14f82a10635) (w 0x2d6a4e3c625138d 0x1825ccc4cd09a2 0xf9447a4b9b87c6 0xb2c2858524973b)) (q (w 0x15cc165832c973f 0xcba5d0c2f5076a 0x3d421180770726 0x2e9603b834c9747) (w 0xfca5d3c3090841 0x28ac4254ba988e2 0xe3e165838e9757 0x2d6c4ce8ba50665))))) (q (q (q (q (w 0x2e9642b87c5153a 0x3643cf88fd1085 0x8ac06080c301ae 0x11745cc829d1096) (w 0x2e941f18425156a 0x23f607b8645053e 0xcda5d2c27b047d 0x23f647e8bad8782)) (q (w 0xa6c544c27b1511 0x21825d7c21502ae 0x2ebc425892916a6 0x214c2b08827042a) (w 0xa7411583e511ea 0x1f403b87f50f06 0x191407b88fd00ca 0x2ebe1f1842491fb))) (q (q (w 0x19141df8b5b1732 0x8541e687829763 0x135c430814f1282 0x2ece32283e3084a) (w 0x1fd45d983c116b5 0xe445d8884b104e 0x3dc03d83370666 0x53c27648fd91fa)) (q (w 0x12ac5cc884b104e 0x3dc32283e3084a 0xe4c2114bb1874a 0x3dc5d88b5b0722) (w 0x1e0c49f879e9763 0x203c5b0806d10b2 0x210c14e86150fea 0xf741f28303073a)))) (q (q (q (w 0xa7c15184250846 0x23f441f864501ee 0x210c2c98b828607 0x181c1ee85251707) (w 0xe6442584270bea 0x191407b83031732 0x1e7c0ad87828607 0xa8418c86a9075a)) (q (w 0x2ece5038145053e 0x2ecc421862907f9 0x12ac5cc84551096 0xc0c5ad83e3084a) (w 0x23f441f8b551762 0x2172181c64501ee 0x124424e884b136e 0x10941fe879f0956))) (q (q (w 0xf74314840301be 0x14925ccc0f70c8a 0x16542fa8bb18c0e 0x210c5d984ab084a) (w 0x3dc5aa83031732 0x2ed647e883f0c8a 0x1e7c03688590fe1 0x281c0b0815d0f06)) (q (w 0xa8c5da884b172e 0x2e644218615053e 0x20fc07b8b550606 0x23f441f8b5711fa) (w 0x14ac5b185248607 0x13ea47ec5f50c0e 0x12dc4258b558792 0xfcc20784610956)))))) (q (q (q (q (q (w 0x210c14f82a30542 0x1ec03b829d1726 0x4140848b61107e 0x203c30b87f500ca) (w 0x2d5e18188470c66 0x5745b1c4b71095 0x39c087879f176b 0x105420780c3019e)) (q (w 0xa7c15182a107ee 0x1e7a5dbc6330c2e 0x2eee06f8bb984c2 0x2edc42186290806) (w 0x211c413880f16ae 0x12544084bbd8606 0xffc2078b630926 0x210c5de88fd01c2))) (q (q (w 0x203c3198b57176e 0x211c15182a1104e 0x12dc20743038606 0x2ede15182a116af) (w 0x2d6a5c9c0d91725 0x109c21284550732 0x19141ee8b9907fa 0x15cc1814b9981ee)) (q (w 0x211c3198414977b 0xa8c15080e701ee 0x28ac5a6884a977f 0x18c42b68852969b) (w 0x24a414288609783 0x2f045158b4d1096 0x18a4212885d1086 0x2d3632285f50c4a)))) (q (q (q (w 0xcac483899d0539 0x1945af8b89107e 0x21643cf815d140e 0x185c14f82a310ae) (w 0x1945d94b5f901e 0x20fc5738b6109c6 0x15cc5c4c3e915b6 0x1fd42ab8b5f1096)) (q (w 0x210a5afc80f0c2e 0xc0c5a68b5f1732 0x5845b14b4d904e 0x2d7c5dd810e96bf) (w 0x1940368783081e 0xa845de883f16c2 0x203c3fa88270546 0x2d7e5a688470c66))) (q (q (w 0x1945b08573107d 0x103c0618bb5021e 0x210c42c879f07ee 0x2d34423863316be) (w 0xc0c14f82a30542 0x2efc40786170fea 0x106c527885c8607 0x15342a58a2b047a)) (q (w 0x18bc430862d0b62 0x210c31888530a16 0x211c21a884b0862 0x214c2b683030c66) (w 0x165c292462d8c62 0x1a4c34c85f1051e 0x215c3e286a30b62 0x103c255850b0c86))))) (q (q (q (q (w 0x18b42b682a30542 0xc0c4258435108e 0x23ba5afc4b7169b 0x210c515885d0c4a) (w 0x103a5b0c3030862 0xa845b0884716be 0x18b42b6850b0546 0x10c45c14b4d969a)) (q (w 0x21841818b4b108e 0x13242074b5f969a 0x10d45b1c84716c3 0xa8c1508b5f1096) (w 0x2d34430862d0606 0x2eaa5afc50b0a4a 0x18a44218303086a 0x2d8c5af862510ba))) (q (q (w 0x218431682a30542 0x244a5a6c56d169a 0x21744258b5f8d4a 0x118414d826309ca) (w 0x2e0e322823e89cb 0x103c2f68847043e 0xa8413d86830d02 0x203a340c2a50546)) (q (w 0x1afc37944e589ca 0x684051819300de 0x209a003c00d000e 0x7e4340800709ca) (w 0x14fc29d8ae70316 0xa941508b9715b6 0x18541f4855f061a 0x4ec09a829a801b)))) (q (q (q (w 0x10d44238415081e 0x19ca051c2a30542 0x189432b85930d3e 0x1396515885d0343) (w 0x139442580a3104d 0x2b9c23081f9000e 0x2e5c56d853f0a76 0xfa430a800d10c2)) (q (w 0x157c18682a50542 0x212c5db8846800f 0x210c21d8431001b 0x10dc0064007800e) (w 0xc0c003883f087e 0x2d34429862d177e 0x203c5a387f4801b 0x36006884f0147))) (q (q (w 0xc0e249862707f9 0x203a316c34909b9 0x262a340c82704c6 0x2dfc5b146838c8a) (w 0xa8c15082610f3e 0x18cc20746bf8c5e 0x2d6c26b88471317 0x19cc255839f06e2)) (q (w 0xa8c15089f90d2a 0x1a7c32b863f001a 0x2b6e340885d0c4e 0x16242d0851b109d) (w 0x1f1456d828f0cf6 0x189c152829f10ae 0x1a0442e86570c2e 0x2b6c2508bb895b7))))))) (q (q (q (q (q (q (w 0x218256dc68110ba 0x1a0442e8adb0d7e 0x2cf2340c827101e 0x1a043fa85670ad6) (w 0xda42e84681801a 0x2b6e26986928d7f 0x2d8254ac4d51529 0x195c42388610c66)) (q (w 0x164c5ae8af5086a 0x5741f984610542 0xa7c1fb80cf0f3e 0x210c40782a30c46) (w 0x28c42786250d02 0x203c131884b10ba 0x1bc40ca4b3d904e 0xfcc23084e4968f))) (q (q (w 0xa8c407829f0c46 0x213c3408843167a 0x2d0408744e58146 0x30c413814502ae) (w 0x1fd45c4829f07ee 0x211c07b880f0c46 0xa842728861129a 0x1a044218b3d0546)) (q (w 0x139443088271282 0x78e0f181889683 0x15b4293812d007e 0x1c2c988530a16) (w 0x2d040858437107e 0x11841fb80c3001a 0x1e7c14f862307e6 0x2174312880f12be)))) (q (q (q (w 0x18bc34088431456 0x21844a6884701ee 0xa84051884f09ca 0x149a5a0cb3d0546) (w 0x15b4043803b0312 0xe9442980b50a16 0x10dc41f8ae7000e 0x18bc312800d021a)) (q (w 0x21844a6884701ee 0x164c10382a109ca 0x1e0c0ad8a2b10ba 0x1fd44138b41042a) (w 0x28c427895f0f3e 0x203c3408843167a 0x24f45c440078546 0x8543c1815b000e))) (q (q (w 0x253442380f71682 0x30c3cf84e510c2 0xa8459e83f712be 0x1fd4413829f0546) (w 0x1a04421880f0c46 0x26740cc829c800f 0x158442982fb13ae 0x213c2b5883f059e)) (q (w 0x343fa80070ace 0xf9c08a80c08147 0x152c2d98b5b022b 0xa7406b810f064a) (w 0xb1c2ab823b0332 0x1584429850b0c86 0x15ac41f82cf109a 0x1fd40038567109e))))) (q (q (q (q (w 0x281a11dc00d0f8a 0x1a044218551064a 0x214c28586430aae 0x20fc167884d0ac2) (w 0x1c2b3884f0ad6 0x8ec00687c50fea 0x33c3cf840f176a 0x28c4238633123a)) (q (w 0x210c14f82a30542 0x2cda051c80f0d02 0x212c423854b0b62 0x28c21f84370642) (w 0x213c42986430a16 0x15ac2b38561107e 0x343fa80070aae 0x1bca003c2a30542))) (q (q (w 0xb6a006c3b10e8a 0x28e1968acb06e2 0x7400b80210ecd 0xc14568423b9102) (w 0xc963208423084a 0xc2a272c3d30829 0xcb419b839b00b6 0x1a0631d854a8617)) (q (w 0xd9e1b384450685 0x154a3c1c64312a9 0x6223cfc5b10c76 0x1a340e7483f807e) (w 0x32406886b48d1b 0x121c1f18b94908f 0xecc1df801c90a7 0x21861478af090bb)))) (q (q (q (w 0x2ba21c7c629071d 0x13b24aac63d07c6 0x108a503c3ad029a 0xbc2568c0f7086a) (w 0x98c3dc4ae786fa 0x44404f814095d3 0x1b643bd8941050a 0x1cd4386815b0caa)) (q (w 0x28241be835d0f2a 0x103c58c84eb0d52 0x5a41e986150bda 0x1f040db816b001e) (w 0x6de25b86330fc2 0x109a36cc3e1130d 0x10dc3e447c181ee 0x2bc60aa8aba8fc3))) (q (q (w 0x2ca259bc4d315a1 0x1aea59ec16b02ca 0xd8c03885910ea6 0x1f6450f851f167a) (w 0x5ac0b2800b000a 0xf242e841b18362 0x26b60cb89ac8ea7 0x1f243ec82fb13ad)) (q (w 0x1f325a0c56b0ace 0x184430a87e911e2 0x1fb453c87d091e3 0x825a6c62f0c66) (w 0x29fc16383e512ba 0x25762c985270a4a 0x108421984bd0fa9 0x17b434283d10956)))))) (q (q (q (q (q (w 0x16cc4ae87e90c92 0x6642a587ed0b4a 0x5a45a082fb14f2 0x23c4321816b0fc6) (w 0x159c3ec850b169a 0x15ac3e485610fba 0x234e30a88d291e3 0x26224aec4731311)) (q (w 0x23e42094b41897a 0x2d362858a7891f3 0xb7417d89dd0fb9 0x840b14b5b82ce) (w 0x25f25aec017003a 0x1dea5b0c5b10c76 0xe941e684ed02ae 0x29de2858a7696c7))) (q (q (w 0x1a125c4c3630631 0x725cac649096a 0xc3c2734b97873e 0x15341cd83069733) (w 0x2bae2308aea9757 0x2c325d9cae90f79 0x10fc4884b0d81ce 0x188c2b28b3c9223)) (q (w 0x9843ca4bb58f72 0x2ede3dc815d0f7a 0x24443ec8bb50f91 0x2ede3528bb715f2) (w 0x126c1fa80cf0f29 0x2edc3dc862308c2 0x17b43238bb30fd2 0x1ee4311816b02d2)))) (q (q (q (w 0x164c33d4bb787a6 0xec1b982db0c4a 0xabc1f98461025a 0x8540d84bb987d2) (w 0x155c2b98a551406 0x103c5b182dd0662 0x10240878441096e 0x188c1e983e91766)) (q (w 0x1dea0d8c7d50f72 0x15ac10a87c900fa 0x6c403281a9034a 0x59c3de8b0d1772) (w 0x17b43238bb30fd2 0x1e540b2862302d6 0xf4c3dc87d512be 0x6c63da8169176e))) (q (q (w 0x6de0a281b70f79 0x1ee40b28169046d 0x6dc0d880c30883 0x188c5d98bb70faa) (w 0x1c9438a41b18f72 0x1e520dbc2770582 0x1ee413086770942 0x2e144f047158c4e)) (q (w 0x280e313843b0926 0x2c3632b87150f79 0xabc2c485210fb1 0x128420286791226) (w 0x98438a87950c06 0x185c0b581650f7a 0x6c43e686270f72 0x8dc0618bb30fd2))))) (q (q (q (q (w 0x1ee430b816502d2 0x1c561c985028a43 0x14845d986a50fd1 0x2e1632785ec96c7) (w 0x185c0b5816907b2 0xd742414bb78f72 0x2edc58c8b731773 0x1d3c34f87ed096a)) (q (w 0x1ef413080d50da6 0x14845b187d50882 0x2ecc3f4800f000a 0x163dc86170362) (w 0x3e1e484390a05 0x29ec1be85e31299 0x148632189ac8363 0x2cf2002c6330009))) (q (q (w 0x23d43ee49ad8ad2 0x29ee2b285590f92 0x1943da856714a9 0x143e880f7021e) (w 0x2cf45ad87c896c7 0x1ee430b80050fa2 0x3dc2138a7b167b 0x17d42f780050fa2)) (q (w 0x189c3e686250fb2 0x2d6e3f18b5c94f7 0xcca4eec55913b9 0x2e725aec2cf00f6) (w 0xf8c5cb4b9d81e2 0x273447a84231242 0x2d745ce816301ea 0x190428582fb0a96)))) (q (q (q (w 0x58e00287d10fc6 0x1f8e00280f70fa1 0x15ac3ec81630f91 0x181447841638ace) (w 0x1f643da89c70352 0x59c0878b6300ca 0x30c53d80050fa2 0x1ee430b81650882)) (q (w 0x1dec10a87b491e3 0x23c40a2815b0536 0x1ef43dc82610f2a 0x2d6c2cc890491e3) (w 0x143e884d909ae 0x273614287ec9243 0x1ef44788a7b1242 0x9ec52789cc9243))) (q (q (w 0x1f4449088f10f7a 0xb5a478c7e3000a 0x1494251803f807e 0x180431286790a4e) (w 0x11040678795138e 0x1f245da87d90b26 0x23c421884370f9a 0x1ee430b80050fa2)) (q (w 0x1ee430b8a1e91e3 0x166c2d888609243 0x287e2cd8678939b 0x274a47ac43711e9) (w 0x271c3ec49d3892e 0x180c1ee87cd167a 0x191407b84250846 0x23c42ab80050fa2))))))))) (q (q (q (q (q (q (q (q (w 0x1432287d094f7 0x1fb452587dc967b 0x1f72525c62f0c62 0x271c2b686031376) (w 0x59c07b8bb50fb2 0x292c478855702d6 0x1f3421b87c9167a 0x29ec00287d10862)) (q (w 0x5841e785009377 0x189c21689e09497 0x2c343e649e187ba 0x1ed43ec87c9135a) (w 0x1fb43ee856d0ae2 0x1ee430b862f0c62 0x2b0448949ad91e2 0x1f345da87d9029e))) (q (q (w 0x1ee4130879516fe 0x26ec25580050fa2 0xbba53dc7e90f7a 0x14f43ac83870e56) (w 0x147c1b18a430a7e 0x1f6449087dd034e 0x1f242b985710f6a 0x594005816714f6)) (q (w 0x1ee430b800502d6 0x1fa44d688f10aae 0xbbe24b89248017 0x1f5426884cd16b6) (w 0x1f443f489bb0016 0x288a005cae9000a 0x4b41ff87c98c52 0x2c3de48f18802)))) (q (q (q (w 0xfb45b4867a8017 0x185c0b5816908c2 0xa644fe416b8f72 0x59c3ea87b5034e) (w 0x164c312816502d6 0x1ef42208bb50fb2 0x1fb431787b90c2e 0x1f3400584350d3e)) (q (w 0x2e00287d10862 0x2e005856b0f69 0x1f840058bb30fd1 0x2dc2002c0050fa2) (w 0x58c3ee400b81ee 0x1ed400285570ac2 0x1e540ad877a82c7 0x43c3de8261042a))) (q (q (w 0x59c0d380050fc6 0x8dc0618a5500ca 0x1ee40b486170f6a 0x1cea002c16302ca) (w 0xa9439b4163854a 0x59e152850882cb 0xe3a0b4c69f16c1 0x10f45c9416b885e)) (q (w 0xe3e21b8b9c854b 0x27ba220c4391089 0x10cc5a745098d46 0x3ee32280fa8e6f) (w 0x2e8239dc43f1091 0x15e41b3477b885e 0x1e5624587c286cf 0x2ac23dac6210fed))))) (q (q (q (q (w 0x156452f47b98c7a 0x186623d86188f7b 0x241a106c14b0419 0x29cc47047c3886e) (w 0x1ade30f86b68f9b 0x2a323e8c61b14ad 0x18cc27247d58c3e 0x1f2e31087ca89cb)) (q (w 0x144a3ecc61b153d 0x18dc47c45138cda 0x1f7631d8a848cdb 0x154a3f0c61510b1) (w 0x2e522a7c54f0bf6 0x11ec3e845538c6e 0x1f561ae87d48fa3 0x22823ecc47b0fb1))) (q (q (w 0xfca3f1c5610ace 0x1a44a38847140a 0xc6418d83ab074e 0xd0a3f4c00501a2) (w 0x147a3f6c46308de 0x1fde283817d0c42 0x1fda422c9c5161d 0x284c3da48498ab2)) (q (w 0x23862b2896710b3 0x2c4a47cca5b034d 0x1a844a24907800a 0x26b63518b3e9243) (w 0x26ee2cd821b0bad 0x19e24f7c49b0f39 0xdbc01f4a0586e2 0xfdc42387ec9427)))) (q (q (q (w 0x2956002862312ce 0x141c52bc2e50a75 0xc641e889f494bf 0x229454149f5881e) (w 0x134c21a8a4a94f7 0x179c2ec83f49507 0x64e0248192950b 0x202a2ecc5d90f8d)) (q (w 0x4c07247c78ace 0xf8c2154a8d8032 0x11a41f94a9f8c7a 0x25ac1f94ab18686) (w 0x1b2c0694ac188f6 0x61a574c0050d4e 0x54c27741d383a6 0x12f425b889282a7))) (q (q (w 0x225a587c4eb161b 0x5343bc4b138a0e 0x1c5427e4b3d8292 0xf0c24c84fe8e2b) (w 0x2d3e2168302967f 0x15e02b805b0845 0x2d6e32082fb1335 0x2d7632784bf0d09)) (q (w 0xc625b0c73305e1 0x181c2024b638aca 0xd742754b698be6 0x144b44b9389da) (w 0x26a600289a892d3 0x1a9a4a4c0051291 0x1400846a7800a 0x1aae00286aa8023)))))) (q (q (q (q (q (w 0x1ad24a3c005128d 0x1435646b5800a 0x1ace00286b28d5b 0x1c0237fc0050dfd) (w 0x1437d4701800a 0x1ac600286b08df7 0x6ea37bc0050ded 0x141ed41bb800a)) (q (w 0x2466002891887b7 0x1c0a554c0051551 0x145224703800a 0x29b60028a6c948b) (w 0x2462002c005108d 0x177c4ba4847874e 0x25d6386874a8bbf 0x115426e4b959772))) (q (q (w 0x29de2b78a76972f 0x84e51f82131231 0x16425cec0970281 0x141c3fb851d06c6) (w 0x17425d0c17d0c42 0x1ae20f2c1e503be 0x1b5c5334bb38d4e 0x299e35986ad0dfe)) (q (w 0x1a2a5dac4c50d15 0x1cf62f6873d096a 0x8400b801d0eed 0x1ad41a14bb79136) (w 0xc625ddc37d1773 0x10925dec3a705be 0x2efe1f2864501f2 0x28125e0c5930bad)))) (q (q (q (w 0x5f411b4a0586de 0x79e0f3812c9787 0x2f1607a8057021d 0x103a341c0f70d05) (w 0x2f1e31784c505be 0xb94173800502c9 0x2f2e21b893c9793 0x1ce25e6c0b715d1)) (q (w 0x24ca5e7c4b3095a 0x7cc2d64bd18c6e 0x2f56147869c97a7 0x2dca5ebc2b11771) (w 0x10f41ff4bd988e2 0x2f7616680e117b7 0x16042c386250ce9 0x149401f852697bf))) (q (q (w 0x2f862c285810696 0x2df25f1c47107e9 0x16142c086290ade 0x161c313867496fb) (w 0x14a44524be58b02 0x69c0ba817d17cf 0x15342a5818b0642 0xc862c285810b06)) (q (w 0x6b25f4c56d0a99 0x18c2a54beb82fa 0x16142c18bed8a9a 0x1ce439782f097df) (w 0xd4426d8ac497e3 0x2f9445a4bf386aa 0x2fd60a684ee97cb 0x1a1c46084c31351))))) (q (q (q (q (w 0xc7c0ba89a097ef 0x26862c28581035a 0x136a5fcc4bd09cd 0x2fee34a86990c7a) (w 0x160c2c3863f0d29 0x2ffe31d869497fb 0x25e25b0c6b516c1 0x15544bcc23f05ba)) (q (w 0x2d9c3d74c018c86 0x5f44104c03916a 0x29ec0368bea980b 0x155c2b8856d10e2) (w 0x301e1aa83510696 0x3026293883f0a49 0x302e2c285810386 0x2502606c43d1101))) (q (q (w 0x98c4104c0f828e 0x22d4609c8391823 0x16041e785cd0d4a 0x160c0e481c3043a) (w 0x1614321854a982b 0xad45f34c178b06 0x20825f3c581055e 0x251c35a83f70192)) (q (w 0xeac50583a70686 0x220430a8be70632 0x1a403581750862 0x21c42b581ab034e) (w 0xb7442b857705f6 0xc1c4ac8c0c97cf 0x2f9c16e8351111e 0x226c40382071172)))) (q (q (q (w 0x15345f7818b182a 0x2de24acc5830b0a 0x106c34e8be784f6 0xd442c18587060e) (w 0x208220dc839040e 0x2df445285670642 0x18cc20783d31102 0x160c2c28b51111e)) (q (w 0x106c5a8888f096e 0x16142c18bef12b2 0x305444d8807040e 0x250a190c64305ba) (w 0x305444d841b840e 0x303645c89599072 0x159c602cc05034d 0xf4c4408b7d114a))) (q (q (w 0x18cc25b8307081e 0x2fbc16e83510812 0x161431d854d0316 0x35c1544b7d8b06) (w 0x30660ad810f01ba 0x9ec0b482691169 0x30643d781550536 0x15ac0d5806501ee)) (q (w 0x2df444782fb10e2 0x18ec2a68bef0316 0x226c60b8321181a 0x16143f38583182a) (w 0x8744038839040e 0x2082190c1c90386 0x20825bec83904c2 0x30640328beb97d6))))))) (q (q (q (q (q (q (w 0x1f9c07b8b7d0f5e 0x155c10e8807040e 0x7240e1856d114a 0x20823f3c3050642) (w 0xeac1d3894714aa 0xc6c18c806900d6 0x226c2188881056a 0x15dc16e87e7086a)) (q (w 0x21c42ab880710ae 0xc842b688a50ae2 0x22941038c048fcf 0x160c3f385550316) (w 0x155c2b686430b0a 0x201a3f3c8070642 0x2f9252ac8a517d6 0x2ee25f2c82104c6))) (q (q (w 0x2dc1ae844506fe 0xfcc20784150632 0x15dc1e982b507ee 0x2f944404beb90ae) (w 0x10c52a806b17d6 0x81c1a882dd060e 0x229443888071072 0x62c6024a55911e)) (q (w 0x223c3198a550aaa 0x16142c186430fce 0x172c2ab8807040e 0x15b445286130ae2) (w 0x250c44d43218642 0x29561ee8b4e8fcf 0x10125a7cc111169 0x98c60149bf937e)))) (q (q (q (w 0x2f962c0858704c2 0xfea5f5c46107e5 0x215c51a4bef846a 0xd0c07486b49807) (w 0x7640ee851c980b 0xec01e812c981b 0x161c31e8ada807b 0x97c3804adb8b06)) (q (w 0x1f419a4c1184a6 0x2e9e0308ba6982b 0x12ac60bc2851379 0x305621b8c149837) (w 0x220460ec2b50fed 0x20846058be5114a 0xc8445688390bee 0x5ec0d64c1f900e))) (q (q (w 0x20e41038be69843 0xd4407b84da97cf 0x307c11f4c2386aa 0x13845f3869d1846) (w 0x201c2b085830b0e 0x22e431f8321115a 0x1a8c2e64c1f92b2 0x16042c183cf1847)) (q (w 0x309460f889a984b 0x70c10e89591172 0x2ecc0384c1f8392 0x173434f8b4e9767) (w 0x160c60f8871079a 0x256445c88390b02 0x25660e481c3043a 0x160c2c38be717f5))))) (q (q (q (q (w 0x172c270835506a2 0x11a4338435192b2 0x172c4ac43558c96 0x20e45ef8b4e97f7) (w 0x18a411c860c983f 0x103c1e883d31102 0x1a4c25585850b0e 0x18e42c185870c7e)) (q (w 0x2b6c4478bfd05ca 0x15cc4388321115a 0xd4444d8bfb12b2 0xfd40738b8a8473) (w 0x1eba5c5c3d31186 0x2e2c440849516fa 0x244452584610956 0x223c0b0843f00fa))) (q (q (w 0x8742ba861315b6 0x229419081c90386 0x226c5fd895915b7 0x272211cc23906a2) (w 0xd462c0858704c6 0x27262138afd021d 0xa4257ec949034d 0x73611c81cd0392)) (q (w 0x20e44e78be51101 0x8fa11cc2391172 0x7364108239039a 0x172c0e685ef06a1) (w 0x73641c89591042 0x25642e583511041 0x7360e685f71072 0x3ea11cc0590335)))) (q (q (q (w 0x7241a8c19b00c6 0x25662188321039a 0x7340c584b71355 0xc84456855f0c62) (w 0x12ac35185fe939f 0x161c29f85e7081e 0x18c40e6818b0b06 0xc8445682e50abe)) (q (w 0x256444789cf1136 0x17844ed45ff90e2 0x62c172853f12b3 0x17fc45c8631039a) (w 0x22b4438855f1072 0x10c41a845ff8642 0xc840e485ff111e 0x21244104351839a))) (q (q (w 0xcbc15782cb114a 0x70c10e83cd0472 0x7241a8819b00c6 0xc844568807039a) (w 0x17fc21c87e68bff 0x17fe1a88839040e 0x110461286a315b5 0xd4419081cd0472)) (q (w 0x8e60e481c3043a 0x1a542e5843d1591 0x18fc11c889b17ce 0x160c2c385ff1172) (w 0x66c03181c3043a 0x72419081cd06a2 0x7262e58c1e8337 0x2d3a10ec2631169)))))) (q (q (q (q (q (w 0x66c0e48be10c4a 0x98c41c419b9072 0x8e63128c0a8393 0x15cc41081c9116a) (w 0x255c403419b8336 0x15640e6818b040e 0xc84456819b114a 0x169c342419b9042)) (q (w 0x11a455c41c98972 0x1ac43ac41cd856a 0xd4629c81a88643 0x17fe0bc820f0359) (w 0x147a34aca3d0761 0x27723f3c17f057a 0x2a424e7c19105da 0x4bc2294a3d84fe))) (q (q (w 0xf2e1e584fa9523 0x2b2632584450ce1 0x247256dc0270d59 0x18fc5f94b4f855e) (w 0x11bc2774b7d9172 0x1604312852c97c3 0xe1418c4be78b0a 0x2fee32088ac97e7)) (q (w 0x1bfa5f9c37f17e5 0x2b0213fc28304fe 0x1eba5fec61107a6 0x2682605c0dd04c2) (w 0x301c03685750c4a 0x1e3c4388807042a 0x174c1d283c9079e 0x16042c186a50b9e)))) (q (q (q (w 0x22d441088390336 0xd41ff49a19136 0x268660989a0980f 0x21c2609c3870685) (w 0x16042c1856b0ea6 0x26842ab889b0336 0x55c3c74753900e 0x1d4c1d283cd09da)) (q (w 0x8245c988469137 0xe9458c49a1841e 0x30962f0853c983f 0x2e4c613c3811231) (w 0x1a2c5e8825f145a 0xa144a1814f1632 0x18cc42b857714e2 0x20843a988b9096a))) (q (q (w 0x30ae036831c9853 0x22d2614cc291071 0x2df2616c2630d3e 0x30a433f84090d3e) (w 0x208410e875309c2 0x7ec29e421d9072 0x2f2c3c74b7d83ea 0x1e3e3a9814502ae)) (q (w 0x161c2fa83d11435 0x10dc55a4a1b8b02 0xad42ec89609853 0x2f9c4528c2f82fa) (w 0x286c614887105ae 0x302c06b86630e3e 0x185c1a581c30186 0x300a0e1c8071102))))) (q (q (q (q (w 0x18c428387bd14c2 0x23d445288ad02fa 0x118c33d85f50c4a 0x1e3c2758b9308c2) (w 0x87444785810b0e 0x220413188b504be 0xd2e410875317ca 0x62c0d3820914d9)) (q (w 0x1fa423782dd0aaa 0x22b42f385d907e6 0xad460e89610a46 0x16142bb858302fa) (w 0x15de3a9861710ae 0x1a2c4d4862f1265 0x1a7c2b688b9115a 0x13ac27382950756))) (q (q (w 0x18945ef867b08c2 0x215c2c085870472 0x2fec2bb42398ea6 0x223c11c88a5183a) (w 0x22d4129825f043a 0x20845f2888104c6 0x70c1a54239900e 0x98c45a821d111e)) (q (w 0x20845f282610f5e 0x3dc11c8871100e 0x70e41c821d111e 0x8e610683a91231) (w 0x24221a5c2b707f5 0xad447645778ae6 0x22e46168ac48b0f 0x1d4c0e184ab097a)))) (q (q (q (w 0x17660ab8b748387 0x191441081c31071 0x226a0e1c21d111e 0x17445a8888f096e) (w 0x15842b588ad10e2 0x16142c08583100e 0x1d4c0e185570336 0x70e06886ac8337)) (q (w 0x6aa0cdc19b1071 0x876178804b00a6 0x2f322c0c26504fd 0x230c207858380a2) (w 0x161600383d30c66 0x34c10e80b709c9 0xd0c39c86d30e5e 0x5fc0d64663800e))) (q (q (w 0xbc0d646d3804e 0x1d4e35089f88e3f 0x252c393827f1769 0x89a3c7c29f0582) (w 0x29d41f942438486 0x1bf42f647af8576 0x16ba0dcc57f0372 0x6744d289dd070e)) (q (w 0x1d843b58a430f7a 0xb0455846fd94b6 0x11242f647e98e52 0x69c0bc89a8900f) (w 0xe1c47b4821934a 0x120241cc4c5081e 0x120242bc70d0e96 0x2b9c2074871867e)))))))) (q (q (q (q (q (q (q (w 0x223e2be81b89103 0x13ac1be84630e71 0x18cc276840f1726 0x1f54277489b87a6) (w 0x73417848a58fda 0xfca456c7330686 0x1fb41a188b58576 0x7b40ca48b98d6a)) (q (w 0x285a476c1a9035a 0x6a2484c4890932 0x12dc3ff4a1b80a6 0x29d63198b5c94b7) (w 0x1a12558c7470901 0x652562c67b0c8e 0x74c0c381ab035e 0x1bd44764b5191da))) (q (q (w 0x17b25f2c34317bf 0x1ba45a84be78caa 0x2fee35586b30dde 0x74e0d481d30355) (w 0x300e0148313120d 0x160655485810535 0x14e43454c0b94e2 0x30b601087a09853)) (q (w 0x24621a0c3410901 0xa8447b8a6f070e 0x30ce17589189863 0x30b2113c6b3044d) (w 0x23b261ac017003a 0x1bdc1c586ef0a76 0x6a40d681ed1232 0x1a2c2248c12986f)))) (q (q (q (w 0x304e359827f122e 0x23dc4de81fb1861 0x11244ed880c9863 0x1cd40918c0a9873) (w 0x1c3848ab1000e 0x30ee35289109563 0x2ac41c382851769 0x2fc52982f09563)) (q (w 0xd0c39c86b50e5e 0x14447b8649070e 0x30f4558880c987b 0xfd41b080071872) (w 0xaf44618633081e 0x18541e983f7056a 0x2fc35982429563 0x9e2121c5070bda))) (q (q (w 0x69c0ca81b5035e 0x14544768071042a 0x17b438886f50d82 0xbc405f872d0e66) (w 0x144003824316c2 0x217400b8c2c8487 0x57438a8503135e 0x20943cd843f0d42)) (q (w 0x11a440c86af1046 0x143c230844308d6 0xf2419642798336 0xbac40e85158ae2) (w 0x1abc21f8c0505ba 0xd8415780071032 0x230c319840f00a2 0x2ac413c82bd0a1e))))) (q (q (q (q (w 0xf4c30a83f507ee 0x2fc00881b884f3 0x9e42bf857d0bda 0x18541fb8007057a) (w 0xf4c319840f00a2 0x14d42f641b99186 0xcfc2248b5d05e2 0x2d440a8807084f3)) (q (w 0x252c24082eb1816 0x1bac360874904f2 0x1c9c39186ed0e56 0xb0405f87210e52) (w 0x1441b08007120e 0x2d420a8c633081e 0x1c2439c86e10de2 0x164c2b985d68e57))) (q (q (w 0x1c07489068e93 0x2ac637a8b5090bb 0xb7c18982e50e55 0xc4c1728b5096bb) (w 0xd0c37a86eb1296 0xbc1a88bf0985b 0xe1c61682b70052 0x2ac21a8c46911ee)) (q (w 0x2ac60b381650dc2 0x276c2248b5d02a1 0x103c0288361000e 0x230c30a880d0c66) (w 0x9e4619415187a6 0x1bbc37d86f9032a 0x83c55487310dee 0x6a40f6880d14e2)))) (q (q (q (w 0xadc014802f035a 0x1c30a81510006 0x18cc207805106c2 0x1c1a888c307a6) (w 0x18cc207805106c2 0x21720a8c8c307a6 0x1caa13cc05106c2 0x2fc55885ed0892)) (q (w 0xc4c172835197f6 0x2be213cc27905be 0x206c35086f98cae 0x1cae40c8823104a) (w 0x6a429b8bdf02c9 0x225c2b7879e82cb 0x1e7e44a8869113e 0x5460a884610e55))) (q (q (w 0x217623482571231 0x23b437782570ded 0x7b4107885d05d6 0xa401781ad0352) (w 0x1854406827906c2 0x1441b083d30c66 0xadc16f8bb884f3 0x1c13c81509563)) (q (w 0x103c30a83f507ee 0x6e446183d30c66 0x1ad46094151903e 0x13b414b8bb48373) (w 0x82448c837d070e 0x63c48c427994e2 0x2d1c37d429785d6 0x9e61078278968f)))))) (q (q (q (q (q (w 0x141c4108c0d052d 0x118c00386330c2a 0x9ec304823e9043 0x190c2b88bb50aa2) (w 0xa5c5f8881d070e 0x39c2ff81ab0316 0x103c02882dd06c2 0x1dfa2ffca710c66)) (q (w 0xdf42768157150e 0x1944108bf1103a 0x1abc53882790bfe 0xd841578007101a) (w 0x18cc207805105ba 0x143c23188c307a6 0xdf458c4279856a 0x90c12386548bff))) (q (q (w 0x90e2ff80070e6a 0x90a32ac2470bd9 0xad413c880d0c66 0x103c1b08615057a) (w 0x118c46183d30c66 0xd42121c47308e2 0x22f415b82df0626 0x9e6028836107a6)) (q (w 0xeba1a8c0290e3d 0xbc58c81ad042a 0x1c244a587410052 0x1c7e2318361000e) (w 0x15bc19847418bfe 0x1e4c458807d079a 0x2032198c8a910ea 0x185412182790e82)))) (q (q (q (w 0xf4c319840f000e 0xe1c5f842439186 0x54440f824284f3 0xf4c30a83f507ee) (w 0x90e0cc855082a3 0x334235847d1771 0x9c01581ac88fb 0x23b41428c288e83)) (q (w 0x82410786fb0de2 0x9c01587410352 0x1a5418f482180a2 0x15f42f64a8785be) (w 0x51c6054b5d8afe 0xc4c4808b8a976b 0x103c30a83f300ca 0x1bea5c5c3d30c66))) (q (q (w 0xa4c2ef4bdf8416 0xa40178237035a 0x69c0fc86fa9817 0xa14345823504be) (w 0x32435686b31552 0x6e2609c00701a2 0xfdc12f83611816 0x1acc5da41b98c2a)) (q (w 0x1440038821179a 0x207c4068a71016e 0xf4c319840f02a2 0x194414348219186) (w 0x75451686fa850f 0xe1c3278342976b 0x300a605c68b0d12 0x8dc0d685e9181a))))) (q (q (q (q (w 0x302c14486fb02ee 0xfdc1b08287176a 0x1ad4356861507ea 0xf4c319840f00a2) (w 0x29bc5dac0071186 0x1c046054c298c66 0x215a616c2090526 0x245c345864f070e)) (q (w 0xb940ca81aa9867 0x1c9c37882c10626 0x30cc141827f0df6 0x30b65388261185a) (w 0x30a646180e91851 0x20c461ccb5f1065 0x30a400182bd0372 0x18541fa83f708c2))) (q (q (w 0xf4c2078051000e 0x30a63198a6f1186 0x30f624d817d1871 0x30fe29181dd04ed) (w 0xfc41438c3d1872 0x1c4c31986650c2a 0x3106067879d0936 0x23b41728c3b1055)) (q (w 0x126c6208b8b187a 0x103c028879d125a 0x33c31988c307a6 0x31065388c12987b) (w 0x1bbc3568a6f187a 0x103c02880c90d56 0x34446183d30c66 0x2e1261ec0071852)))) (q (q (q (w 0xad41588ab11792 0x20c25c2c0c907a6 0x29bc6148c3d1882 0x18cc20780511042) (w 0x2fea614c8c307a6 0xcb25fdc02d056a 0x30f621f83c90ae6 0x1f2c620c1dd0b21)) (q (w 0x311642c83f29887 0x311e18982e511d9 0x2ed2470c2b511c1 0x5f415e82370446) (w 0x312630a83d307ee 0x103c0288c2d1075 0xfd41fb83611186 0x18543198a6f07a6))) (q (q (w 0x11a412d8c30985b 0x5ec0be8177185a 0xfdc1b0840f000e 0x18cc1e9861507ea) (w 0x11a41368c30985b 0x88c11081b91076 0x1c5378c2d046e 0x230c319840f00a2)) (q (w 0x18541fa83f706c2 0x23dc4594c2d87a6 0x11ac13b4c318af6 0x23b429c829711ee) (w 0x1bec35886f10e1e 0x6b411081ed03aa 0x5ec01482370352 0x230c319840f00a2))))))) (q (q (q (q (q (q (w 0x18541fa83f706c2 0x11a42294c4b87a6 0x2b0409c83870e72 0x20ec32489bd11ee) (w 0x30c430a82871826 0x14406880c90d5a 0xf4c2078c2d000e 0x30a441086331186)) (q (w 0xa5c37888ec9827 0x13b2614c1a90df6 0x30b6605837d0266 0x30c645f88bd1295) (w 0x6ac13f81f90d15 0x1c641898a2d04ee 0x1fb45f887351232 0x11c4237846314de))) (q (q (w 0x1e3c0db4c4d850e 0xa1c626838705be 0x1c0bd81771862 0x257c461840f00a2) (w 0x3124237846307ee 0x29bc1e983f508e2 0x2ed20dbc6330c2a 0x8dc11181b91896)) (q (w 0x29bc00383f5036e 0x18cc30a840f00a2 0x1fb20dbc8c307a6 0x6e6537846f185a) (w 0x1e3e099835b1815 0x6e41f984eb09ce 0x29bc00381b7000a 0x18cc30a840f00a2)))) (q (q (q (w 0x304c41088c307a6 0x22844e68678836f 0x20860cd88a90fb6 0xabc41085931319) (w 0x16c428586809043 0x8bc2f648a18ada 0x2ac40b18449131b 0x5f4359890705ca)) (q (w 0xd8400383d302f6 0x2ecc0d649cd80a2 0x1bbc554820d188e 0x1ab435586b30df6) (w 0x2e725dac051000e 0x30a4363833f0896 0x2aa410a82930532 0xa40d481ad03da))) (q (q (w 0x273411b8221176a 0x1441b0800704be 0x29cc410883a867f 0x241c1728ab108d2) (w 0x1c0ba817b02fa 0x1642363c36108c2 0x241c3e58c0d0cde 0x1aac3b086ef188e)) (q (w 0xfd41fb83610d6a 0xf4c319840f00a2 0x185411b85e91186 0x11ac23482769043) (w 0x7b43588c290e1e 0xa40d481ad03aa 0x1b1c11b82211042 0xfdc1b08007067e))))) (q (q (q (q (w 0x103c028861507ea 0x11ae46183d30c66 0x1c2439282df0581 0xd8424087470e96) (w 0x1c3e39a81628d8f 0x59a3a3c2df05ca 0xb044a5872105d6 0x1b1c33585ed0e8e)) (q (w 0x1cd45f346c786c2 0x11aa410c2df0e8e 0x22ca235c8c301d2 0x20dc35186f904c6) (w 0x226445b87cb1146 0xfd4230846b0af2 0x6dc1e9861502a2 0x225461d886a88d7))) (q (q (w 0x273644a87ab02ba 0x2864481815d0e29 0x1be432c889f0f66 0x2442481c9cd15f2) (w 0x112439f49cd82ba 0xd025f3c5ed04a6 0x1efc1474341867a 0x11a439c4c138336)) (q (w 0x8445ef4c2d88f6 0x225424d87aa97bf 0x21a424d87a29877 0x27be4f788309893) (w 0x1e72625c1591739 0x2e2e0d68b8b125a 0x2f7c0f68bb30351 0x313600386ad0df6)))) (q (q (q (w 0x6d41238a530329 0x313e5d988ec94a7 0x314613e82810df5 0x24c0fb8bb30355) (w 0x95408f86fb0282 0x1c3568c51028e 0xb941898bfa98a7 0x20d4480851497f7)) (q (w 0x315615788311056 0x141e9823117cd 0x2f9e0038bc9000e 0x2aa2438c33910e1) (w 0x2aa457e4c5784a6 0xd04359825f04a6 0x8d4003887116c2 0x33c319861517ce))) (q (q (w 0x14406880050e9e 0xd061318007016e 0x29ac131825f0b21 0xfc41a0817d0f6a) (w 0x14400287610c2a 0x8d46234341800e 0x2bf606886ab0dde 0x2ed612f82531769)) (q (w 0x2bf4483833d046a 0x14400380b701a2 0x5f45268bb4867b 0xf4c1a083f3067a) (w 0xcf605b80d10c2a 0xd7418f806d1895 0x92c24081b50492 0xd063a784490e7e)))))) (q (q (q (q (q (w 0x2bf60fa81f70281 0x69c0f881ef0281 0xa2c5ce4bb595fa 0x112c0884b9d976a) (w 0x23b40368159173a 0xd042f682210466 0xb7c1728bc9185a 0x1c6c00283d3081e)) (q (w 0x1ab436e86d70d8a 0x1c06886ab0dde 0xd061f880cf106e 0x7c40f781590281) (w 0x4cc05441f197be 0x6ac5d9809303fa 0x4c40534093800e 0x31340d340a782b2))) (q (q (w 0x502098c0071292 0x28404e8bdf0482 0x59429b8bb3034e 0x112422582310bda) (w 0x2d8441b86ad0902 0x69a38dc00710e2 0x1cfc0ea85ed0a6e 0x2740a04b9d84ee)) (q (w 0x2ecc0d3809d8142 0x9142f681650a6e 0x2e74050c2470482 0x8d438d833b0462) (w 0x1c4c3a7887116c2 0x1c02880b70d5a 0x29e0538afc82cb 0x1ab436e8093033e)))) (q (q (q (w 0x5645334093800e 0x1bec0498bdf03de 0x2042f6864d0222 0x1b5c36181770466) (w 0x1c05b86ad0dba 0x1a8c488882a8127 0x65457e879f028a 0x4445ef81a70316)) (q (w 0x20dc35686d705ba 0x1bbc4768bb3107a 0x18cc20780510d56 0x96c00388c307a6) (w 0xe1c17581630126 0x11ec2348c2d06fa 0x14230834102ca 0x2dc06886b30d5a))) (q (q (w 0xcf441b8051000e 0xf4c3198615081e 0x6aa049c0cf1186 0x194c37d81f1014e) (w 0x8cc04085ed08a2 0xac46238ab102ee 0xf4c189830f1792 0x1ab436e86c3019e)) (q (w 0x14406886ab0dde 0x2e72040c007016e 0x1ab4389813104da 0x8d411880a1000e) (w 0x241c19c833b16c2 0x1404983f30102 0x1c05b805101a2 0x1854207833d106e))))) (w 0x33c46183d30c66 0x103 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,1108004270019068111),(6,10884011393588319059984),(7,9445746396616023679136),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(30,990900230655549573),(31,954875284611965093),(43,999917878961578119),(46,13825794191),(48,9076798002144061571207),(64,20937450551828230317085603551345188885),(69,8117490718327281188997),(78,3468267135974072524809),(81,586853704731496090487578239174),(125,972895731307823239),(138,8080475631340185878675),(152,144297005627689582487645614026992335765508),(168,31435539689726116253474836),(169,436899746758762513),(177,222108194734179),(179,213861857525859),(180,140204712976574),(181,1031445275377049801),(193,10773132750418941878276),(194,10773348923201055662084),(195,10773348927599370608644),(196,11544076420),(201,1324083581899038729),(202,1324114368627269638),(205,235),(208,140204712960220),(216,38387748641262869798314016),(219,4685941420766358315049),(220,67793203943233542471120168365641449495),(221,1806001728584532012),(225,119989023840511190087385094),(228,4686022498754864357455),(230,4612208491515607687241),(233,722988418703555085364703068164),(240,1153052362061512877),(241,11074117764),(242,1071984268623061157),(243,8744747577974843482260),(258,1144052860663316666),(262,4362461201),(265,144294679032498808326202026140991415001134),(270,807168341448865030987638505513),(275,19949416080169151068422148),(284,17614238560735380151424584671998345233),(285,981901280825409620),(289,9076843046387410583687),(295,9445881518899099820187),(316,2251609940124593074095894045409286),(319,14905541226988472623148),(323,69826907979835),(327,1148546560659128482),(331,144296839210555928168030771995941166981159),(334,80273342496835),(338,125908377215123),(339,887298196832829572),(340,896305396087570564),(341,950348591616016516),(342,124804368744580),(351,11953868503918762827780),(352,11953940561512800755716),(353,11953940565911115702276),(363,954875284611965060),(364,1026932878649892996),(365,1026937276964839556),(375,140754468741325),(376,12027736546106405347334),(377,12027736550504854511622),(380,65289669037080275546341511),(385,9335065929974743187652),(387,963883583378350214),(388,1035941177416278150),(389,591805464962424588981524570308),(400,1643872141999194156),(402,69823657410009289765077124),(408,628933389016735290321900470288),(414,171519594839424938701577965736615701831701),(415,5926295195464106083618301362759853579052181728090474733010962),(417,15053020595190753755202),(419,923326993851793540),(421,414377899861377029),(422,932334193106534532),(424,468412297619251205),(425,986377388634980484),(426,563013732344225877),(427,119860593524899),(435,15053034108739421585474),(454,38387453479846891496267846),(455,127008023060627),(485,68010268698602296885641361),(493,982960057972650308992139182084),(508,414377900465750036),(509,50583239688212),(511,990910679573102740),(515,77380587570808037050065044),(520,51682885550102),(523,108313439240333),(525,97315302678593),(529,999917878962077846),(532,1013428127551529110),(544,1031448024021803144),(550,522469789684899860),(556,74357940935342691024781490),(565,31435613508228710209495060),(574,2150165700526935801809428260470790),(599,122408425186410819356295234),(626,47834460635158),(644,1148541614803321039),(646,15436906723),(649,309520677154868823049275588645),(650,8523409190730717511876),(656,1071984270167023791),(660,1062977070777794724),(663,1071984270166614182),(674,1076488417469587590),(679,1071984270166769830),(681,572025879535558743),(699,1031448573777617060),(704,1000293939048362536085582250013),(705,21460868502579972841578500),(706,28412966877247168575610884),(707,35062686146501874832449572),(711,1639370194458083372),(712,1639378441399271468),(721,633901471222454571343560704204),(725,1648386740300070990),(726,1648378493358686254),(727,1648386740299874350),(735,1144045712428351662),(748,436884902143926289),(751,69825297104947),(757,4280059002999135305748),(767,436896997912928321),(780,68726255427661),(790,1144037465621381325),(810,4353954072833802330162),(816,9076897086833690337467),(817,649855940684398061813355949069501236170217301732237680644),(822,572017632124526614),(828,140754468831452),(830,9408812373322977894598),(832,9408911461862038323398),(833,122060287959253),(837,69826371108926),(838,626471413061316077540284399778),(842,262472305868950137102397882384),(844,1153061708313116862),(845,9408852905719019782279),(851,1751936540138848260),(852,436900846605959197),(853,1769950938648330244),(854,1787965337157812228),(855,1026930671908069428),(856,1751958533056086060),(857,1823994134176776196),(858,1842008532686258180),(859,3984965149814021595204),(862,3252489),(863,8781713156154913759408),(864,3350793),(867,723424706477507413392299113044679720851556571098286096388),(868,3350799),(870,3252501),(872,3318037),(873,3837377657284981858309),(874,3252503),(876,1139529467276009619),(877,3318043),(879,3350817),(881,3219749),(882,3252517),(883,3285285),(885,3350821),(886,3186983),(888,3252519),(890,3350823),(891,1769972931565568044),(892,1153061709319807196),(893,1783483730447679532),(894,67793183675685566520407210787240026153),(895,1819512527466643500),(896,1842030525603495980),(897,32038895664264827462058000),(899,3350833),(900,14352044320389790793794),(901,14499618272979467206722),(902,14794766178158820032578),(903,262474119626695511910847709250),(904,3219773),(906,9445746396616225054880),(908,3350845),(911,1182081069604079708228341035570928116667260969),(913,3252549),(914,3285317),(915,3318085),(917,8117134914161683988532),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,8302025743298712903840),(924,14610298737421724516418),(925,125909182521477),(926,36538923740107435077656454036465512214335140085810),(927,15053110685878018850874),(928,468400752277233669),(930,3318097),(931,2150183035919168982243682177048642),(932,9445872502353056833712),(934,3318109),(936,80273342496875),(937,9408979023552627589310),(938,80273342496808),(939,1026900988382969956),(941,900800198816596040),(946,1783486482179801134),(947,954843394345042004),(950,80273342496832),(951,1134987379439861884),(952,1143994578694602878),(953,963850593599782998),(954,1035908187637710950),(955,1008886589873487968),(957,1031442526463713481),(961,9224471042172615540923),(967,555361926702991462843680771187019614527511),(970,9445872496856035664072),(976,80273342496820),(983,35062686146509021792321613),(986,3984965149812410720297),(988,9408879931166014644374),(990,59380540940324),(992,1108004270019068102),(993,8634107674520226177159),(995,139646433304677),(996,1103499020117516429),(997,3984965149811403989012),(998,8117134914161683890240),(999,10134519872),(1000,563007134804648013),(1002,468429892288651341),(1004,68725181653069),(1006,1148555359436914878),(1008,382851052867067933),(1009,126459138875433),(1011,35062686146509021791985669),(1012,4549522180959663712017986005454338909389996036),(1014,123314344747336099095494722),(1019,3837386693623106936873),(1027,35667591764660558150385714),(1032,138548934615093),(1040,772470551192227011810342365178310671014258771675786461234),(1044,125357748199465),(1052,4686036009552672604239),(1055,13221855397),(1056,8449581680390435315848),(1058,15436677225),(1059,17614238560735380151456110419145769004),(1060,463926291520200745),(1062,108312768209028),(1064,9445804950009323200717),(1065,1139534415481462938),(1066,9408893443614701092999),(1067,2515281263158786803703400460992540),(1068,633901768509583008069457453097),(1069,15302557813),(1070,20771337599839837449968851085332693036),(1071,1035937871297044532),(1072,77380661434355422365843618),(1073,14942340133497879494722),(1080,12839492374438441771036),(1088,6612357715470792687868834457649158),(1095,120896935915540699075215378),(1101,980480551227332701892322541600),(1104,140203236565190),(1106,67792777977970753722514664202713972768),(1110,4549522180959663716974581976554782967875518470),(1114,4280099539246220197965),(1116,1293587518021821683488597008741448552680570884),(1118,463922444504809545),(1119,463924093772251215),(1120,572025880072405054),(1121,51682885672982),(1122,9335097462319832735908),(1123,4353900032388126875727),(1124,69825297276990),(1125,463922444504735766),(1126,1153061708313116883),(1127,9371972920119111884869),(1128,9445881522748330311893),(1129,50583374045204),(1130,9408839395470833500310),(1131,130300450209844),(1132,1067469668241670228),(1133,9445872512251077689564),(1134,4353927054535982620742),(1135,119302649348148),(1136,633901768398830479986183807017),(1137,274854729019115366590001463342),(1138,9445746397716005191881),(1139,1153061709319930076),(1140,119303454752840),(1141,119303454769224),(1142,88859885123832280323784710),(1143,9335151507164830122180),(1144,544758907139085352214967066772),(1145,119302649348160),(1146,1040449725517078678),(1147,572025880072536158),(1148,292185285143143893822542757924),(1149,7933005284632488460420),(1150,1044961021792911492),(1151,1139528917520589001),(1152,119303454654528),(1153,5192923322693152948844808465088540),(1154,1153061709319930092),(1155,247610980104290664207699984388),(1156,1013431426018943040),(1157,1148557009576796380),(1158,69827377872958),(1159,8117540287063462060180),(1160,1153045214430568608),(1161,140754468774108),(1162,139104663273524),(1163,69827176415294),(1164,262470492037476332793191841836),(1165,9076901584935490994326),(1166,47834460618772),(1167,81919253839900),(1168,9408979023553500029150),(1169,609131789255712075312540549152),(1170,140754468700365),(1171,140754468577437),(1172,9408852906269715611798),(1173,4280113056093489889316),(1174,88521222914112),(1175,140754468700269),(1176,8302007697010540576904),(1177,572022030372397118),(1178,9335052421375286984858),(1179,382843355278901268),(1180,9224371956933029240979),(1181,7969952819276588228756),(1182,7969898751338625532049),(1183,936835043887792261),(1184,69823350833184),(1185,69825498456112),(1186,9445881522749001547998),(1187,262468981064678267941168398340),(1188,2150190453584585897409895756611588),(1189,2150183033198643116711202311913476),(1190,572010484829143110),(1191,76473561146694288360972484),(1192,463926292795432998),(1193,69825498578976),(1194,1148538315999994054),(1195,3837377660034230853670),(1196,69825632854081),(1197,572025879938302044),(1198,53332622876701),(1199,436895898602479645),(1200,3726683695789549985833),(1201,8412616064271777267732),(1202,1148555905367113890),(1203,454914145604223049),(1204,2576168112700570624422407651729452),(1205,4612235521359776161861),(1206,648571678091714612),(1207,4612208495363965493268),(1208,8117288054694178070661),(1209,887272903971323924),(1210,12876304794493026664514),(1211,4280081520999218651204),(1212,74356280566222827522080855),(1213,122602056810528),(1214,9445881522749001547966),(1215,3726571094801937383432),(1216,7674624745369370738828),(1217,1144031959606616104),(1218,7674566190327676371077),(1219,1139529467276443805),(1220,53332622934045),(1221,51682885648454),(1222,36876591452319023630819365),(1223,85770296098869),(1224,69827377684545),(1225,1026937276695650388),(1226,9445881510651621875888),(1227,562996688168853533),(1228,8302003217603390636168),(1229,9076811514592278274246),(1230,118761685827731),(1231,73752924596188818204934349),(1232,1182071540700742918530658710458490007455080480),(1233,454910297112084500),(1234,4353927054535982620710),(1235,8117346605888185802900),(1236,314470321470415540720478142508),(1237,35667149065321336745304102),(1238,9408852909568585629841),(1239,77380587521266241387438240),(1240,68913051754518865299013652),(1241,9445746397715736682656),(1242,9445746394417134690464),(1243,68725987065885),(1244,1076430138118160478),(1245,9445872504002324045969),(1246,69827377741886),(1247,40545916528978668292919869428718125092),(1248,9076843046387409870919),(1249,562997787881611284),(1250,126457259827241),(1251,140754468946149),(1252,40878426359450087458638502489129926804),(1253,463918595878494230),(1254,1153045214430568605),(1255,463926292795170823),(1256,8781690634858913120422),(1257,9445872500154570481824),(1258,9408911461862038323366),(1259,1040457422433992870),(1260,3837283095438514528273),(1261,69827176357953),(1262,56631627399206),(1263,8523409190730717511816),(1264,1139534415213011092),(1265,9076870068535266418886),(1266,73752444949314401467441285),(1267,77380661402821425928437922),(1268,9261364533069014925476),(1269,85770296107060),(1270,10470006849),(1271,1139532208202579996),(1272,1867893),(1273,10134519860),(1274,332152148205239737023341769194789487059014),(1275,4612172464368527310884),(1276,9445881522749001416894),(1277,752191854459879465),(1278,69825498677280),(1279,9261373529272213880982),(1280,53332488708128),(1281,1153060607929000084),(1282,140754468577477),(1283,53332622778385),(1284,53332421550112),(1285,522470889196527684),(1286,572010485097168925),(1287,572010485097603104),(1288,9445881522747390746814),(1289,995412079304810661),(1290,495453140528414790),(1291,119860593524800),(1292,1144034165945630846),(1293,3837242545447534395399),(1294,69826908004411),(1295,140754468700333),(1296,53331616145440),(1297,125357748953229),(1298,68727262240860),(1299,35667149065325183559393312),(1300,572024230804594735),(1301,68725986992195),(1302,572022030170726447),(1303,752705931634138946563052240912),(1304,633896634412110201894426558526),(1305,17614238548355979832402798062946484240),(1306,37480722203628425615786028),(1307,37480722203630075017445425),(1308,906210496653208160525018054702),(1309,35062833733974056664997893),(1310,572022031244599355),(1311,262470492148165809933201719312),(1312,1040453574143418569),(1313,1639378441399271473),(1314,25390246441303524251942918),(1315,9076798001594171465878),(1316,1148557009711120606),(1317,1153045214564909201),(1318,522476387627212836),(1319,1148557008100319422),(1320,4501537042519412064315),(1321,5963320612385437834840111860473862),(1322,1139534415213011140),(1323,35667370430758769427931209),(1324,14942227534160608165904),(1325,123151678365736),(1326,4280131071041889673252),(1327,35667370430758769629257801),(1328,35667149065323536439697440),(1329,9445881511203122577584),(1330,4280131071041889673284),(1332,980480551227314684194674253890),(1333,4280113054993441464356),(1334,37480722140567033904218156),(1335,69826908086366),(1336,69825297129531),(1337,141295700901952),(1338,69826371084375),(1339,9076870067985376272585),(1340,1148544913740849353),(1341,1026940575633997924),(1342,436900846203305999),(1343,108312969494662),(1344,37783211976012155150958628),(1345,1153061707440644241),(1346,54432000286740),(1347,1182081068939323718610052077244168261102338056),(1348,609120302061871577360593395720),(1349,860257356004376670),(1350,116558702747783),(1351,9445804952206936744081),(1352,36875705900513246224834593),(1353,8375344284202294607908),(1354,9445881522749001441487),(1355,1153061709319930029),(1356,140204713083100),(1357,1107989973884387367),(1358,579421832775745762476176982148),(1359,9408839397120100843670),(1360,269902968788186869195566759980),(1361,1837529677708247086),(1362,9334845229950213267601),(1363,563003286044188704),(1364,14905446628855839596585),(1365,571992890025566240),(1366,1108013067185963183),(1367,981902380337037398),(1368,144294679154210597108698960016868626284550),(1369,9408947493957323702462),(1370,972895731106521223),(1371,36875705900513246224556053),(1372,522468140417458244),(1373,563003286043754525),(1374,70730573144651400432124101),(1375,563009883315355680),(1376,4612235521359306440781),(1377,77078245480477032680317118),(1378,626471413061252976014451916894),(1379,42041825443638678169279933591151755396),(1380,563013732344258651),(1381,8560262142083443769477),(1382,574473094970082798742581878982),(1383,999917878962102407),(1384,123709958054086),(1385,8117490718327281189009),(1386,1153061709319676109),(1387,3837359659931050475552),(1388,15089670863666976956420),(1389,14647012043646870560774),(1390,1067478469435760772),(1391,12027664488512367419431),(1392,32946918275626545650696196),(1393,2353029415178698056204154487504965),(1394,1765480330611507246),(1395,12027736547755672788998),(1396,19949194611137382822494212),(1397,121502545141792),(1398,553999385324347465),(1399,77379554490087314904653984),(1400,563003286044024861),(1401,122604070322238),(1402,9335178535360133865692),(1403,1004367593928802374),(1404,1153060609606852828),(1405,3837377677628094857224),(1406,423364206113587226),(1407,4990042282926429514369593045598345),(1408,9445777926760882086064),(1409,554007631661555734),(1410,1108007568621101266),(1411,680108421227929682),(1412,7785431311700773118084),(1413,1035950523265114246),(1414,139652338819167),(1415,1144031959606591520),(1416,51682885648406),(1417,1035951066376331360),(1418,53332488675408),(1419,86321663098920),(1420,53332153073729),(1421,9003074085041173471396),(1422,685850821877394178768682688578),(1423,572025878461734974),(1424,9076770979996407218326),(1425,1153052362329686097),(1426,37480722203628425615786021),(1427,168799330009764528013187258270646756999234),(1428,35062686146509021792247844),(1429,1153060608667295957),(1430,9445795942809799827632),(1431,454914145604149268),(1432,9445746397715736633504),(1433,9003002018649834406021),(1434,8449631216137508806790),(1435,140202833797318),(1436,9445746397716005183689),(1437,8117540287063193264261),(1438,85771571437601),(1439,9445746397714998100125),(1440,69825498677277),(1441,74357719601440902302261449),(1442,9408884439714182586569),(1443,32040297616812779986280454),(1444,1153061709118496990),(1445,69825498636355),(1446,1148544913942175945),(1447,108307734503444),(1448,48855051566222284086320996748709904388),(1449,69823350833169),(1450,8302034753247350694048),(1451,531478088182808646),(1452,1153061707440578750),(1453,8523409192380991725769),(1454,531488534885449778),(1455,139103590686940),(1456,252563344724350999821138575364),(1457,454907547729051716),(1458,8449581680390569533588),(1459,1139548160517644445),(1460,1022438075987951764),(1461,9335065929974743187604),(1462,9445872513900345000141),(1463,8117540257923182280837),(1464,9076770979996205965462),(1465,53332622934081),(1466,292768063391268881),(1467,999917878962151559),(1468,53330676531248),(1469,9335151507164830122148),(1470,4353900032388126728239),(1471,139102651064477),(1472,70125667499474967975755911),(1473,968378385436033174),(1474,95043462333967462457727414593742225031099345015054342),(1475,1130525566757953671),(1476,4021858626415561875526),(1477,141573417281834129798997023565444356014108),(1478,77380661308244735987212496),(1479,9003002018649833898131),(1480,1013428677844263047),(1481,53332622811168),(1482,20605184100368234344513846969725632540),(1483,1144037465621504206),(1484,3579091739247060246597),(1485,9076798003793396162695),(1487,73753182904657293078077641),(1488,901257829137551587253078556713),(1489,65289927291497307614773383),(1490,1107983376009314367),(1491,609136020754362200886062203080),(1492,4612208489316181753924),(1493,4990047236500344315685013342699654),(1494,8560262140434176311432),(1495,9076798003793396162710),(1496,9003074085041039106244),(1497,21763099804354644795244548),(1498,31435539509557940829028378),(1499,1008926177124515936),(1500,262470492037476332790507159556),(1501,2150158271677700505475193753354244),(1502,3837359664329499680836),(1503,122060287959187),(1504,9445872504003733618864),(1505,4280099517803394310164),(1506,8191327264454791561351),(1507,572004986935435337),(1509,7933005263191206428817),(1510,19949194611138482535448580),(1511,119687567288493311217205314),(1512,572010485097619518),(1513,1648378493358686257),(1514,631424986976139924156146090146),(1515,17614096571487847391846150224063021060),(1516,563003286044188737),(1517,990909029500354708),(1518,120960574890117),(1519,14610298719827592028177),(1520,436895898468458528),(1521,4612208489316181753876),(1522,144297005607451744771218019579545409093638),(1524,9076870067985376362662),(1525,995359295028215876),(1526,9076870068535266394247),(1527,414377899526103077),(1528,2150187984958800258232302042628102),(1529,468426593351049284),(1530,53332488618001),(1531,21104030036379032638833938168294096940),(1532,69825498677328),(1533,1159757182711809136869282310201778059092312070),(1534,563017029469773901),(1535,9445881521099197178046),(1536,589329282504707858800415850583),(1537,247610980067397176060280905734),(1538,2150158273491163044391430826016772),(1539,8117540287059636330629),(1540,9003074085041039229100),(1541,8275537590727082831315641160974398),(1542,522474738158420013),(1543,69823350833181),(1544,1842030526073315374),(1545,140200551743552),(1546,8560257638483816398993),(1547,69827377741889),(1548,534850247008262334054359171206),(1549,122604070346817),(1550,31435871794169839217975337),(1551,114905475375169),(1552,3837161484502867968005),(1553,9408911464061128679632),(1554,4538430527368699109414),(1555,2251609936497483573855380341899308),(1556,79328117625517378872391409611159713054468502150250502),(1557,3837283095438648746001),(1558,119688268305299409180672066),(1559,3726625148993387438100),(1560,1182079708474612026951274028812962803644645380),(1561,172884047579944536523232365190066219761692),(1562,1053962173398220852),(1563,723417223406414272396168302601731627726755276753735843846),(1564,1139534415547629632),(1565,9335079443514820132892),(1566,1031448023216472260),(1567,52507021139528554698899735327627575324),(1568,200119438647372),(1569,901257829137542566309928443924),(1570,42540427601980556717682442660882063401),(1572,9335047906772287815708),(1573,3211674829497327034981408836939529200324444166),(1574,144297004998900219733260746104014727331844),(1575,400189345531952899826192584628656995876868),(1576,1783483730917580844),(1577,9683608114025689758213178160007292831768263049220),(1578,7305370073132364767296),(1579,14905446628855504052265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506578,get4 s2506578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c0da82411895 0x29ac2408c3f00da 0xad44b38c2d11da 0x1c1e982df05ca) (w 0x5f438986dd0d8a 0x2d8433788708127 0x33c1f887b50fee 0x286002874f01a2)) (q (w 0x23b45d98bdf1715 0x20dc04980a102fa 0x1d3c35586ef067a 0x33c06886ad000a) (w 0x103c02881b70102 0x1c23588c3016e 0x29e30a83d30c66 0x1ef409881d71715))) (q (q (w 0x20dc04980a102fa 0x1d3c35586ef067a 0x33c06886ad000a 0x103c02881b70102) (w 0x1c23588c3016e 0x29c30a83d30c66 0x6a404e8bb28143 0x294c120824512ae)) (q (w 0x5f404980a10442 0x1bbc19e88370102 0x1435686ab0e9e 0x6dc00380cf01a2) (w 0x103c028846b016e 0x230c1e986330c2a 0x8541ae800c8103 0xac3a0831f11da)))) (q (q (q (w 0x207c23e8585004e 0xb7c1728bfb07e6 0x3600383d30c2a 0x1acc62982551551) (w 0x444478265000e 0x14405b80070b0a 0xf4c3198615081e 0x58449e40939186)) (q (w 0x2064409877f087e 0x340498741042a 0x11ac05b80e70186 0xf4c319840f00a2) (w 0x2032006c0811186 0x2ada006c00d0102 0x20623f83d30c96 0x22ca049c30f1631))) (q (q (w 0x27645b88a30342 0x24c1fb80050fda 0x1c1e9861508c2 0xfca049c2df00a2) (w 0x185404980a19732 0x1954410409387a6 0xf4c3a38ab10446 0x1fb400283f7014f)) (q (w 0xb7c1e9846308de 0x185404988370142 0x18cc2078051000e 0x282049c3d31186) (w 0x103c30a809308e2 0x1cf2049c3d30c66 0x1c94129829502ce 0xe1c16084ed0e42))))) (q (q (q (q (w 0xc11188bf06fa 0x103c30a833f0e3e 0x118c46183d30c66 0x24c04e83f108de) (w 0x300c61040a188c2 0x30c40b14165920e 0x9dc1238b5d0bda 0x1ca439381770e32)) (q (w 0xc11182c1046e 0x7b441b8c2882cf 0x75411b81a90442 0x241c601816502f6) (w 0x18541f880a102ce 0x103c028895f000e 0x24c46183d30c66 0x226a050c46f08c6))) (q (q (w 0x2dc06886ad029e 0x18cc2078051000e 0x1184461809d07a6 0x18541e980a107ee) (w 0x69c5da8194813b 0x59611082330222 0x1cfc12582490281 0x1cf20b2c1650bda)) (q (w 0x6b40ca8233036a 0x4cc0a68bb30356 0x1ab436b801102ca 0x1c05b86ab0dde) (w 0x22fc1c3838902c6 0x103c02880b70d66 0x313a008c0070c66 0x1ab4110823317be)))) (q (q (q (w 0x59600386ab0dde 0x6d40a0814d042d 0x1cfc12582490366 0x1ab438281650bda) (w 0x1c05b86b302c6 0x1fb445f83890022 0x344002809d106e 0x185423180a107ee)) (q (w 0x103c028895f000e 0x24c46183d30c66 0x241c1ad84e68023 0xfd41f980b701a2) (w 0x14400386150022 0x230c1e98633081e 0x460db800d0126 0x141be835b0fd1))) (q (q (w 0xfcc51284e701a2 0x24c008847107ea 0x1854461840f00a2 0x6dc00383d30c66) (w 0x6844114011801a 0x6dc049c8251036 0x44006847108c2 0x5241ad84e8813b)) (q (w 0x2dc0038bfb120e 0xb42c28051005a 0x185446183f3081e 0x54400683d30c66) (w 0x160a008c09d0022 0x230c1f9840f005a 0x1c1e986330c2a 0x1ad43b08c42813b)))))) (q (q (q (q (q (w 0x11c4050c2bd0446 0xfd41fb823708de 0x59630a817d000e 0x11bc1f88c410f69) (w 0x59400380050ec2 0x18cc20788c300a2 0x1bf4476416787a6 0x7745d041b3835a)) (q (w 0x5342748ae70f7a 0x1ccc0be81b31766 0x14435586ef0ec2 0x1c00281b7000e) (w 0x1440b280d10192 0x259c319840f1186 0x340b383f30576 0x59e008861507a6))) (q (q (w 0x1634573825b0261 0x11c44fb896709ce 0x14064873302ce 0x103c028816501a2) (w 0x18540be88c3149a 0x3400383d30c66 0x1bb40ca41658022 0x7b40288a430eb2)) (q (w 0x1f9c51d81a90a0e 0x1614013802b0da6 0x3430a846f08e6 0x230c0b281510022) (w 0x59e1e98633081e 0xfcc15e895d0b09 0x44006861502ce 0x59e1e9816502a2)))) (q (q (q (w 0x139c15e80811775 0x186451283f3013a 0x103c028816708e2 0x18cc30a88c3016e) (w 0x44006800707a6 0x1202006c16502a2 0x46386874b04c2 0x11840d088a3098e)) (q (w 0x21cc1d28c2a8103 0x26b448884ff0f22 0x574408409d8d46 0x1034040889d013a) (w 0x20623084ab000e 0x11840d088a30021 0x21cc17380a68023 0x22cc44e88a7187a))) (q (q (w 0x105416e83850022 0x113400386330102 0xfdc15783f506c2 0x4625b861507a6) (w 0x22a45af84b7113d 0xfd423080111176 0x19e2008c3d30c2a 0x57449084ff0b86)) (q (w 0x22543d58c3b0c7e 0xb9c55840818d3e 0x195c4e3409d8562 0x12ac34f8081014f) (w 0x120a8c4b7019e 0x2741a1841501d6 0x59606483d30562 0x5920b3c43f1661))))) (q (q (q (q (w 0x27620b2c4c70982 0x26b427f8791074a 0x21cc0b283f308c2 0xf4c351815d02ce) (w 0x33c3d888b30956 0x6cc25b889c8367 0x18cc30a8151036f 0x5460068011000e)) (q (w 0x2bd41dc86591431 0x1a940ae8b3f09fe 0x2c3444f41f18936 0x1ecc312859303e2) (w 0x33c0a888bb1152 0x3425584090022 0x12cc3a688708023 0x164451a82610ebe))) (q (q (w 0x1f2c226825f14d6 0x5460be83d307ea 0x286a0f8c49b1399 0x85e07584150096) (w 0x131c2608343000a 0x311415d823387a6 0x293400383d30d3e 0x6dc319861502fa)) (q (w 0x340a88633036f 0x233a122c615000e 0x143c3528c4503e2 0x12b410b88b8848f) (w 0x1ecc123889f0966 0x34406482451176 0x5f45268151019e 0xf4c31986150022)))) (q (q (q (w 0x32008c00d000e 0x22d2008c0110992 0x20ca0a8c34314d6 0x1184539883b1226) (w 0x240a122c3d307ea 0x5944a5835913de 0x34400384c70982 0x2272123c0cf106e)) (q (w 0x91c45d81b38366 0x202123ca73000e 0x11840d980818df2 0x1c1e9824707e6) (w 0x29cc067883d0956 0x20c20d9c245096e 0x13240d942458d4a 0x8dc53580a08367))) (q (q (w 0x2860be83f507ee 0x85c05081b71079 0x3400881b302fa 0x18541e980070c66) (w 0x12fc2628150836f 0x85c0508005036e 0x440d9817d149a 0x1c1e986330c2a)) (q (w 0xe40f14011801a 0x54607584148143 0x1ad20d9c98d034d 0x8dc15e83670446) (w 0x5f41fa83f70f96 0x6de00383d3098e 0xd0a0f1c5b117fd 0x1ad441b8247898e))))))) (q (q (q (q (q (q (w 0x7f2124c0070446 0x30120cfc1a3033e 0x2d743638415098e 0x11c44cb86330492) (w 0x11341fa847b04c6 0x18541e9800707ee 0x6ac10583b08347 0x1a43a1818d063a)) (q (w 0x252c385891905ce 0x18cc117821683fb 0xb0439381628417 0x11c027831d0a82) (w 0x17b420a837f0716 0x96c33586c703fa 0x85c0bb820b16ba 0x11c44cb86330346))) (q (q (w 0xfdc22683f508f6 0x68e30a83d3000e 0x7b441b8c29186d 0x6b42f4822104da) (w 0x5ec01482370352 0x11ec13181a30002 0x18541fa83f7089a 0x68e1e980070c66)) (q (w 0x7f623d80070465 0x592105c2310345 0x8861e98b5d000e 0x18ec28585b117d1) (w 0x7dc09a80a8845f 0xbc40d38071082a 0x1bfc0988c4d11da 0x18cc11a825b04da)))) (q (q (q (w 0x1bbc35386b90d66 0xd6c1b280070d56 0x1ccc11082c10672 0x34400380050e52) (w 0xf4c1058b5d0192 0x2a60d186150c66 0xf4c0548235042d 0x3400881a30c66)) (q (w 0x1c00282468153 0xb9c034831a8263 0xfcc11a81fc83ef 0x68c1058b5d0152) (w 0x4400686330c2a 0x8cc0db40a987a6 0x5f43e88a4d042e 0xf4c31986150152))) (q (q (w 0x46008800d000e 0x2d42054c4c71859 0x68e20a89cb0626 0x6de16086b5017e) (w 0x20620fec011103d 0xb9c0a8420b8d4a 0xb0439386e882a3 0x11c027831d03a6)) (q (w 0x41c2837f082a 0x74c02784148443 0x252c37482e700d2 0x88600082210e6a) (w 0x1dba040c69f0101 0x2a5461a423381e6 0x1a843958487092e 0x18fc0cd8819104a))))) (q (q (q (q (w 0x8845dc4247904a 0x68a124c4c1098e 0x252c05b86e90de6 0xb412488630442) (w 0x208a0d1c4c1098e 0x31c23e4247848e 0x3426482468497 0x91e00684b70022)) (q (w 0x62214ac56d0a49 0x142c14a42df8b42 0x207446b8625052b 0x66c0e742e79036) (w 0xc4e0cd85a2839f 0x5a147c19b051d 0x66c00e40178336 0x860cd8020803b))) (q (q (w 0x2af219cc19b10a9 0x66c54e433d8336 0xd060cd87c2867f 0x1a321b2c19b10c1) (w 0x66c5ea43678336 0x1b3c37381868337 0xe2e30a8ba88713 0x74a1d8c4b70019)) (q (w 0x74e20a804f008e 0x47e08f81210279 0x1c24373838503a5 0x34c40f86cb0d9e) (w 0x48600380090002 0x234a0e9c0111019 0x5c3d0440d88e2 0x11ae13481d288a3)))) (q (q (q (w 0x11f600380eb1799 0x1b045a8820d00e1 0x1ccc37186f70dea 0x34a178c2f10e5a) (w 0xe2600482170712 0x217c40c8c3d1035 0xb741c482f10a62 0xac4133847d082a)) (q (w 0x4400686330346 0x95c23583b1000e 0x74c1f9802d055e 0x34263861507a6) (w 0x69c29b81628347 0x19ac55481870bda 0x1cd4372825704ce 0x2ec20a8385185a))) (q (q (w 0x18541e98ae9179a 0x74c00380110c66 0x58e23d800d088a 0x82410784c710b9) (w 0x4840b18741030f 0xf4c0d1844508f6 0x1c008800d0c66 0x4440f846b03a6)) (q (w 0x6dc36384148243 0x1ba437980e90e46 0x218c12487390686 0x18cc0038221098e) (w 0x3422683f70022 0xfd423d89c3081a 0x58e1e986150242 0xbc01481870359)))))) (q (q (q (q (q (w 0x4841fa847b07ee 0x1c00681d30c2a 0x4440f816307a6 0x11c20a402f848e) (w 0x7bc10e41218356 0x273c075811f082a 0x246439786ad012a 0x17b204ac6330e72)) (q (w 0x14642888217044e 0x25208fc44f1592 0x1ce4356821702f2 0x47c263863304ba) (w 0x31c00680070022 0xbc4b387d1019a 0x18cc12e83d307e6 0x303413840cd8c2a))) (q (q (w 0x58e14b88f8823f 0x141c2f6864d023d 0x34c00480bb17e2 0x11f43668719082a) (w 0x61e00387390686 0x85c2f680bb15d1 0x113c56485190a22 0x131c0c341a3800e)) (q (w 0x33400680110346 0xfcc15e89670fa2 0xbc30a83d30c66 0x25c09e40cd91a6) (w 0x29409e409782b2 0x276403681ab013e 0x6d41208a53012e 0x1bd438c86df04e2)))) (q (q (q (w 0xe144568bf10d92 0x2405b80b9082a 0x1114003863307a6 0x141c2f4847b001a) (w 0x19bc29181790a36 0x334238847f07e2 0x25e01786150022 0x34c36584c70e11)) (q (w 0x18543378a3b012e 0x11ec0068445000e 0x334008802f08fe 0x7e40fa890c812f) (w 0x1f9c28388ec813f 0x34c00080270056 0x8940b186fe814b 0x1474333858d0bda))) (q (q (w 0x6d408f40b98a0e 0x1934528411f8a0e 0x2e40bc811f1232 0x1c6420a8bf10a0e) (w 0x1c1a1873501d2 0x18cc2638009088a 0xfdc15a847b001a 0x33423f83d3012e)) (q (w 0x47e01786150022 0x105416e82b518a9 0x1ce435689cf01d6 0xaf4003863307a6) (w 0x111408f84c7005e 0x25c1fb847b001a 0x1854066847107a6 0x1c204bc011103e))))) (q (q (q (q (w 0x26940d581fb0bb2 0x198c3808009031e 0x1b34554826701a6 0x259c12b82bd0d7a) (w 0x10345e783430e6a 0x12cc25684710716 0x44006863307a6 0x33601787d1000e)) (q (w 0x2aa410680710355 0x1ce439a89190d7a 0xe14038cbf1052e 0x1c00480b7082a) (w 0xe140c68120823f 0x1b4438486b11552 0x1c0698ae90d96 0xaf413381a3023e))) (q (q (w 0x234c4b383f304ae 0x34319861507a6 0x47e01787d10022 0x5e412b800700e1) (w 0x3a420a8bf10172 0x2422280070e6a 0x18cc30a83d3098e 0x25c08f87d1001a)) (q (w 0x1c601782b5057a 0x105410e82571551 0x1cbc35680eb139e 0x131c31987390e6a) (w 0xf4c15e82b500e2 0x111401787d1000e 0x1c60068097023e 0x141c05c85130a35)))) (q (q (q (w 0x2a1c2d5819e8173 0xa04106829b026e 0x5e412b89191552 0x1da405c8bf11502) (w 0x2ec20a83850e6a 0x11143198009016e 0x1b3437880a48173 0x1c41fb80b90152)) (q (w 0x1c008861507a6 0x47c066802f0fa2 0x34264800d012e 0x4440f809704d2) (w 0x1c4008882280e3 0x99412a8094812f 0x14040ae879b018e 0x131c260843f0792))) (q (q (w 0x206441288130d42 0x12ac0038011012e 0x259c1fa83b1001a 0x74c1f982bb057a) (w 0x1324017861507a6 0x16c440e4095801a 0x25e30a87af0a0e 0x26c2052c43f11c9)) (q (w 0x204c35781f70496 0x248404b8857014a 0x2094350863f098e 0x18541e988191046) (w 0x143c25580070022 0x11841d88071005e 0x13240068095088a 0x843b7400d801a)))))))) (q (q (q (q (q (q (q (w 0x8400e87748023 0x7f4006402f802e 0x8400e8450801b 0x5c010875480e3) (w 0x17bc2e18920812b 0x13fc32b86770cf2 0x29600687f2812f 0x4600b801d0021)) (q (w 0x2a6129825f0dfd 0x1fc205cc2690f31 0x2ee00680a504c6 0x1fc2063c00d1012) (w 0x5743cc40cd801a 0x48606787ff023f 0x249c33c848f176d 0x1ea414785b70b36))) (q (q (w 0x4c209bc69f0fae 0x20415d88dd05da 0x16c40b3886d1892 0x48409b84c102ca) (w 0x3341fa83f3019e 0x1a7c4a289f90b4a 0x34319861507a6 0x31c25b80070c7e)) (q (w 0x31e006880b0956 0x2062090c6a309f9 0x1a8404b4131896e 0x35c06e8776812f) (w 0x3423887fe827b 0x2d245894159818e 0x195c040869f0f5e 0x215c230861507a6)))) (q (q (q (w 0x1c22284ab098e 0x12dc0ac889d018e 0x20413088308103 0x1e72040c4b7019a) (w 0x3408f415982ba 0x2ec04b8808823f 0x47c23084ab001a 0x20aa04bc0c70102)) (q (w 0x2ee270890111ca 0x189405d830d12c5 0x20ec32b86a10cee 0x33c23084ab07a6) (w 0x31c04b847f019a 0x25c06682610102 0x204006880a8103 0x25f41cf84da8103))) (q (q (w 0x123c50b409793f2 0x31e34f8a1e8177 0x5c010801d0045 0x11c40068808823f) (w 0x58e04080a516e6 0x73c4d282291535 0x5a42d285b91006 0x31c400828f06ca)) (q (w 0x18fc3db869f0df2 0x18cc0b2c0e7018f 0x345b984611186 0x58e0b18081014a) (w 0x114a0c3c1e11825 0x343ff418d8c96 0x10fc49e416382c6 0x1e643fc877d02ba))))) (q (q (q (q (w 0x5740b08778833f 0x1e6424d80c68347 0x2a2063c6331012 0x3406341b5841a) (w 0x230c067826301ce 0x3340b180a50102 0x58e1308798818f 0x59204ac01d0129)) (q (w 0x185406383f508c2 0x18cc131800d1012 0x29404088c307a6 0x11cc3d94081819a) (w 0x34040880a814b 0x2f5a063c4c90103 0xd7418f4165856e 0x74e28387ae836f))) (q (q (w 0x6da0f7c6a51075 0x6e2037cc0b00de 0x32406880510d6a 0x1c46183f7081e) (w 0x204319861507a6 0x30ca0dbc0c7019a 0xa7c0dcc261050a 0x18cc207808106c2)) (q (w 0x2c6406680c707a6 0xf4c319840f061e 0x26a434541f7818e 0x1cd412f827f03fb) (w 0x276a10ec361053e 0xbac10e42218c9e 0x8742ff8bf0843b 0x118c1b0829f14e2)))) (q (q (q (w 0x4e4229421d80a2 0x2e140b28c0b0bca 0x3241f982b1178e 0x18cc2078051000a) (w 0x4e61e9861507ea 0x1ba112c6b30369 0x1aac14281b50d76 0x32406880050d66)) (q (w 0x185413181f707ee 0x1443fa80cd0102 0x230c1e98633081e 0x343f980c7001a) (w 0x344112819e80df 0xfdc3f080c30192 0x7de07387f50c2a 0x98c0fb83610371))) (q (q (w 0x1443fa80cd0102 0x230c1e98633081e 0x3403784e1018e 0x1fca037c00d0fe6) (w 0x1acc09c819f036a 0x30c06480cf01a2 0x20430a806f07ea 0x14407387f5019a)) (q (w 0x230c1e98633081e 0x612037c0c7001a 0x88c375823703b2 0xadc15a809d0fda) (w 0x118c30a83d3178e 0x8743f9409d87e2 0x1fd404081b7013a 0x31c4618633081e)))))) (q (q (q (q (q (w 0x3341e9806f0ffe 0x143c7409d801a 0xfcc1fa84eb09ce 0x185403787ff013a) (w 0x1443fa80cd0102 0x230c1e98633081e 0xc62037c0c7001a 0x2014037408186ba)) (q (w 0x2eac2a8400d801a 0xefc164832e80df 0x31e25b8b72813b 0x2be2066c3cf0a05) (w 0x186c5f141398d4a 0x122424c8020830b 0x16541638528833f 0x121c24b8070836b))) (q (q (w 0x6e61ce832e836f 0x7de23d84691231 0x139a10ec3210b1d 0xf0c28142259102) (w 0x91e06787b2844f 0x276205dc4a30175 0x5f428e4249875a 0x59212ec5070497)) (q (w 0x24bc3e54165853e 0x9fe31c8a5684e3 0xa5e0b4859b051d 0x189429282df0a55) (w 0x8940028732856f 0x185431983d307ea 0x1ffc2b38894844b 0x1f6c3128b7a857b)))) (q (q (q (w 0x5b40b987b70ace 0x1f1c45442c98aae 0x206c2b387f085bf 0xbc61e4874885db) (w 0x8400b801d0eb5 0x19642d98a168643 0x77c50289c70b9e 0x142c2938c090a4a)) (q (w 0x20cc41a86250b26 0xd762ab85670ac2 0xe262438497142d 0xe2e006835d0fe5) (w 0x1fca1d8c2c7129d 0x2b1220ac00d0ace 0x1184237805104f2 0xfcc505894d1186))) (q (q (w 0x20d42858525055e 0x209c1e9856b0ac2 0x155c30a8633106e 0x20cc2c98625001a) (w 0x29cc12284b5082a 0x9e63f986650716 0x2ab21c5c59b039d 0x190c33d83670c02)) (q (w 0x17c408b845e882b 0x16cc5a141178bea 0x113e1da8070889b 0x149a229c55d14b9) (w 0x19ea22fcc0903be 0x2c6a235c659091e 0x118433b44818ada 0x131e32386768983))))) (q (q (q (q (w 0x1482274c5a10cf1 0x3744b845118b7a 0x146622e811a8a27 0x2d6a29bc0690355) (w 0x135c54f45838866 0x16863208a768b0b 0x6d22d1c4310d05 0x1a8454a41b58ae6)) (q (w 0x16f63518a828b57 0x256a2e1c62f11ed 0x1a940f845cf8c22 0xbc635282f083e3) (w 0x251a226c5710899 0x75c536464d8546 0x194e0038ae883af 0x66a32ac63914bd))) (q (q (w 0x15a460e419b8c7e 0xb9e33282e68ad3 0x722331c2a11805 0x187c0e641c98c6a) (w 0x199e30d8ac0839b 0x26aa2f5c6230bd5 0xa7c4a5466b8c72 0x1a361508bf08d07)) (q (w 0x972355c55d1741 0x29bc4b4425d8aba 0x156e2ad86548abb 0x97232ac04b0cc5) (w 0xad44d1425d8c42 0x19e432d838a8cc7 0xdbc33946b98cee 0x17e4302823e8d77)))) (q (q (q (w 0x1b062b988ee8d7b 0x5a361c0770669 0x1a2a362c3bf0766 0x1e408746c79382) (w 0x91e12388248d93 0x1b3640e80cf0f59 0x133c19c802108a1 0x20a43fc433989aa)) (q (w 0x20042ac880288a3 0x158444b46cf8fc6 0x159440046d18ffe 0x22c2369c82908a2) (w 0x19d236bc80b0ac2 0x8f42cd854d0be6 0x1a7c0b485b1051e 0x253233ac6430cae))) (q (q (w 0x1a322ffc3d30bfe 0x144112846f08c6 0x89631983d30826 0x1b762b2856b1001) (w 0x12d44a685ff0449 0x9843d5422587a6 0x228c11282bd03e2 0x11443678531000e)) (q (w 0x9e400682ed0dba 0x1ffc0f881628bff 0x17fc2b38805044a 0x155c176867505be) (w 0x14c400382c904f2 0x3436e84510d9e 0x11ac123891c88a3 0x21d422683b11432))))))) (q (q (q (q (q (q (w 0x1494157880b0ad6 0x164c285800d0aae 0x191c4ed45ff8c4a 0xfcc230867b0dbb) (w 0xf4c32186750bfe 0xabc16482790c2a 0x164c312850b0a4a 0x17fe006855708a2)) (q (w 0x19d632b869f138d 0x2d3c18546df88a2 0x10fc0f885cd0d9a 0x89436886a50792) (w 0x155c204881d1156 0x34422830d000e 0xa14345422584f2 0x12d44a685330d9b))) (q (q (w 0x1b9600686e387a6 0x1e6418580cf169d 0xf2421f81f10b9a 0x1fc437287ff0d4a) (w 0x1b7c36b82250ac2 0x164c13c85570812 0x342ff884508a2 0x9e64dd878a844b)) (q (w 0xa1426486c7081d 0x8fc13d868a8617 0x15442a786090b4a 0x253420982dd01ce) (w 0x31a228c4b50c86 0x14cc20745ff88c2 0x1fbc2d889d48a67 0x2d5a363c16f02e6)))) (q (q (q (w 0x94c0eb46df85ba 0x19dc25087a28dcb 0x1ba602481948dcf 0x252373c2610dcd) (w 0x239a375c48b093a 0x82455546ed8c4e 0x1bf634f889e8df3 0x38c09647058d4a)) (q (w 0x125c11d40838106 0xe4c05940e3890e 0x276c2648b028167 0x1c4e10081ce8e1b) (w 0x16942a7852f12f1 0x178c464868504f6 0x114632184b508a2 0x14be249849b0f49))) (q (q (w 0x95612a82650dfd 0x99612c826b0dfd 0x19da310c6211785 0xb7418d471b8942) (w 0x191c4dc8c008e3f 0x2a2c31b86010c0a 0x6b2302c6470c6e 0x841534721842a)) (q (w 0xb541688357003a 0x84155840485a3 0xd5c00e8017067a 0x5bc0cb86b8867b) (w 0xa84151898a8e4b 0xf6c1c387648e57 0x19b631b84110cda 0x1cf6245849d00e1))))) (q (q (q (q (w 0xb6401d8035015d 0x1a9c36580d4806b 0x3ac1ed40d5800e 0x283453440eb8d5a) (w 0x1c32353cb9309da 0x9843d4470d81ce 0x30c2b282708e7f 0xcf453d80950642)) (q (w 0x140c38a87950786 0x10ec24986271222 0x1b7433b433d8d4a 0x1d1e13087b28e87) (w 0x2d7c19e815d0e86 0xcf635284930c4e 0xd7413880c31405 0x124c5af87f31066))) (q (q (w 0xc0a19ec33d0d4a 0x841ab82ab054e 0x1e541e1801d002e 0x124c48885030e2a) (w 0x2252181c6a50876 0xd762c485930496 0x276c32385e10cf6 0x23a42b586170c4e)) (q (w 0x1cfa3a1c7ff044a 0x1d0e3a187498942 0xdcc03981c10121 0x43c1ef87770236) (w 0x2dbc096812907fe 0x1ea406f89870db2 0x1c343a1874904c2 0x1c363808aa28123)))) (q (q (q (w 0x23242078a2d070e 0xa1426489410d16 0x2440a2825304be 0x227c41888990a62) (w 0x1fc2048c633067a 0x5843bf8c0f042a 0x2034181815d0f36 0x24604888251032)) (q (w 0x16240be89590a39 0x244c33c887b1326 0x894130852f1222 0x21e43fd86a50c2e) (w 0x8940488885102a 0x14be3128480867b 0x894048833d1059 0x1d0e13087a4867b))) (q (q (w 0x205419e882d02ba 0xcf6112809110f2 0xb2c2b98bb116c9 0xc1a3a5c6270b26) (w 0x15542b8874d8732 0x6c0b781730d8e 0xf442f389be8e9f 0x25c24586768ecb)) (q (w 0x1c0a04bc6570c4e 0x196457c477583da 0x1e7e15787b48f1f 0x19e43018589080a) (w 0x189c13880c30cee 0x1f0e30183fc8f5f 0x1f5c31f828f012d 0x1f462678b488f8f)))))) (q (q (q (q (q (w 0x1f1e3138a970f8d 0x1f86245849d176d 0x1f9e45e85e704fd 0xaaa1d9c3b309f1) (w 0x303451a47e986ae 0x5f442487bd0566 0xa3a159c5070aca 0x162448247f783c2)) (q (w 0x20cc410c17d0f7a 0x2a5c14748558fe6 0x20d442ec16910af 0x215631387bf10aa) (w 0x16941d281e106c9 0x1ffc3fc855b1632 0x9e2430c8210f6e 0x2c64503828f074a))) (q (q (w 0x22542048097096e 0x2184435863f0fb6 0x215431385310aea 0x19dc25087ac812f) (w 0x9e632b862704c2 0x189c482859b06c9 0x18ec5a485b10e9e 0x195c33f840904f2)) (q (w 0x203404bc855012e 0x53c26084ea84f3 0x130632b8627096e 0x25e13c80971032) (w 0x156c1ec85a70565 0x20ac13cc617117a 0x1fcc41e872b0cca 0x3aa3a7c409161a)))) (q (q (q (w 0x118413880c50196 0x3160a484eb0d4e 0x16240748a3b01a9 0x1d9433982171622) (w 0x1c9406f82710c0a 0x20d4062879d0942 0x2c343958627044a 0x159c0be8a4d0812)) (q (w 0x20ac3198617107a 0xaca062c74f0fe6 0xdec44b8279097e 0x1ebc3f0889f067a) (w 0x212c3ff82bd10d2 0x185c04b8665018a 0x307c2e640c59066 0x156c3de85a50b12))) (q (q (w 0x32e405887502fa 0x1fe445e85e313b5 0x24cc5308a3684f3 0xa140a78b191286) (w 0x156413c817d0f7a 0x18cc5a584b50a0e 0x199429885750196 0xc3c54985548197)) (q (w 0x2c342078b1905ba 0x1d9435c85b50812 0x1ecc06f84a10e4a 0x21d40be82610c86) (w 0x202c3f782df1162 0x32c31986170c4e 0x1c9430286768567 0x12d431381630942))))) (q (q (q (q (w 0x24cc4d045599006 0xa140a78b191286 0x1b9a2dac4b514de 0x189c4ed85b50c8e) (w 0x18cc5a584b514e2 0x1a9e5e3855c8c0b 0x32c15986050ab1 0x1eba065c0c5012e)) (q (w 0x32c3ff82bd0e92 0x29c42da40cb818a 0x200445482b3896a 0x32c44a884f10d6) (w 0x31604b8633018a 0x11dc27740cb901a 0x1cd42c044778756 0xacc4124559941a))) (q (q (w 0x32c31987f1101e 0x3144098097018a 0x32e0368720812f 0x25e06280971031) (w 0x100408783e11611 0x13ac5228858818b 0x61a159c2251726 0x20d42b881690b62)) (q (w 0x1bb423084e7074a 0xaca0c3c6271042 0x1d945888217016e 0x13ac23082710186) (w 0x18cc30985670c4e 0x61c41e40b782fa 0x25c3f9880d096e 0x10f45ee80c4830f)))) (q (q (q (w 0x3145ee87ce818b 0x5243ce84a101be 0x2dc3df81450c4e 0x1fcc40684b5061a) (w 0x20c44198097030e 0xace260880a830f 0x12dc05bc14f016d 0x61c04b830d0566)) (q (w 0x160621e86c28567 0x61c15984c11049 0x276c25084c68567 0xc3405b862702c6) (w 0x18cc0d840b7896a 0x13061108b948363 0x13ac5c981b10ab2 0x2d2c112866509da))) (q (q (w 0x1fc425a8a7114de 0xacc0a78633016e 0x61a04bc187012e 0x1c6c3d540b784c2) (w 0x195c04b8627016e 0x130205bc0971036 0x13b45c981b104c2 0x228c112866509d6)) (q (w 0x206c25a814f109e 0x61c04b80b71152 0x2de20487c6812f 0xaf43ff87af1031) (w 0x2062159c097112a 0xacc25087a904c2 0x262204bc097030e 0x19943e6418788c2))))))))) (q (q (q (q (q (q (q (q (w 0x2bac159c50f044a 0x164c3138904857b 0x131c0a487b2898f 0xace15e82b30942) (w 0x128415ec1490f39 0x12d4489846109d6 0x244a159c0970566 0xace04b82b30bfe)) (q (w 0x8640e740b7816e 0x227c36e89c6898f 0x25c1598831016e 0x2de0a4879a812f) (w 0x103a159c43d07f9 0x2c1a150c2a10546 0xb2c15942a387a2 0x189c3e186768567))) (q (q (w 0x17fe21e8b648b6b 0x1fc20ddc1bb0e39 0x1302302c7f304c2 0x130627584ed0362) (w 0x1fd411286651726 0x1a7c4c1880b100a 0x53c20484e1012e 0x3aa361c6050fe6)) (q (w 0x28e2075c3db01d2 0x77460687bd0bc2 0x310c13981af02f2 0x1d7c3b48287024a) (w 0x13b40d887350e2e 0x209c5068b9309d6 0x199453984b5106e 0x20cc36185670c26)))) (q (q (q (w 0x52431984e1012e 0x9d40c088ec824b 0x1dac38886f70dea 0x22f418a85ad0ec6) (w 0x104c4a680510ace 0x60625a8633050e 0x180c2c085c916cd 0x1b644c3876d035f)) (q (w 0x60441588f317ba 0x29d44a681fb05ba 0x6c45ca83d917a2 0x2e4c27584ed074a) (w 0x12d441b8827044a 0x20cc361866514e6 0x25c092879d0942 0x25d4241418189c2))) (q (q (w 0x9d60998bd084e7 0x2f921edca6b04e5 0xf6c27383ab062a 0x20ac45e8bc704ea) (w 0x253420980e7018a 0x20340be8765042e 0x128406f8181028a 0x189c11281250f3a)) (q (w 0x12d441b87bf104e 0x159c309866514e6 0x138404b88330d86 0xa8c06241258c66) (w 0x13b2062c43d0802 0x98441241818362 0x29c40c085588363 0x5545c98a6f042f))))) (q (q (q (q (w 0x1a7c0d842758c66 0x1c13a84e1012e 0x31a0d8c6c3024a 0x494112866504e6) (w 0x75a13ac1b1000e 0x25fc0d6825315fa 0x112c412817d0f6a 0xc3c18a814f018e)) (q (w 0xaaa0ebcb190cca 0x2f7436c8987035e 0xe940eb8875087a 0x1ecc3f784a11632) (w 0x103c16e869f0ace 0x9d4110863307b2 0x1b0c09284e1012e 0x29bc45b41af8362))) (q (q (w 0x8860a78b9283af 0x1a7c0eb8125035e 0x6be31984e1012e 0x21d43c9815b0189) (w 0x37c58c83a70752 0x189c3d987ef0942 0x3140a78180818b 0x6c427080970d3e)) (q (w 0x12dc0928633035e 0x55425a8216818b 0x228c09286c3035f 0x25c34f88a9109e) (w 0x13020d8c0c509c2 0x228c09282250cca 0x1a7c45484b5109e 0x3140d884e1012e)))) (q (q (q (w 0x6020d8c125029e 0x8840d84217896a 0x25c34f88a9096a 0x316062812509c2) (w 0x496335818f04c9 0x117c56285a50ba1 0x6c62c9856d0a16 0x15cc5ee88fd07f9)) (q (w 0x49441588f30596 0x89440681b1106a 0x20dc06286330c4e 0x25c3328a73096a) (w 0x1fcc506873509c2 0x11840c08837104e 0x12d427683a509d6 0x138404b866514e6))) (q (q (w 0x20ac479874a8443 0x79410c836684cb 0x20d42b684810ba2 0x9941d688bd0f02) (w 0x37c1ec8a750b4a 0x894110879d172a 0x209c06285930c4e 0x11840c088370f7e)) (q (w 0x12d427683a509d6 0x138404b866514e6 0x1a140fd85ac8303 0x8862f188c90433) (w 0x103c20980510d19 0x99606f83fe80a3 0x6060c084b71725 0x164c4158b9f1069)))))) (q (q (q (q (q (w 0x9d62b0856b0c4e 0x3143f981810aae 0xa8e09184e68303 0x1da411081251019) (w 0xa8c1d583a70e6a 0x20dc003863307b2 0x62c228412594e6 0x5d415183150352)) (q (w 0x22f441a856d0902 0x29cc31981251316 0xb94205866c824b 0x7ec18f89f500d6) (w 0xabc46485e30d0a 0x232a151c3d1080a 0x1cd43b482210266 0xabc5de82a30756))) (q (q (w 0xf441ec88c9080a 0x152a110c0070c66 0x29cc32181b10b8e 0x20d4285856d0cca) (w 0x8844c588bd05ba 0x4943ce84a101be 0x189c3328a730b26 0x31427080970c66)) (q (w 0x12dc41b87f30302 0x1e740918988824b 0x20ac479874b01be 0x8943328a73096a) (w 0x60406284e1012e 0x12841324123824a 0x21d43d982cb087a 0x155c13a87f2824b)))) (q (q (q (w 0x16ba091c0c50246 0x19ac2f3853b031e 0x1a2a0c0c8bd05ca 0x9e41428c0f17a6) (w 0x5d424042219016 0x60403588b111da 0x3ac0008221035e 0x1cd439c86f30ed2)) (q (w 0xe9c0d081d70b26 0x31c58c846108ce 0x11dc0038633096e 0x60609180c50c4e) (w 0x2e4c0d7869f10e9 0x6043fc84b710de 0x48c00384e1012e 0xacc2b988fc8303))) (q (q (w 0xb2c275846117ba 0x604110c4b7035f 0x25a0c0c0c50c4e 0x105213ac4e10d3e) (w 0x56c2b6812d010e 0x1fbc3c988b101be 0x164c31389db0f66 0x2e541ec8449117a)) (q (w 0x89433283ad074e 0x2e4c0c08007018a 0x13ac230863303ae 0x6ca13cc4ed0246) (w 0x21b414985390a6a 0x103c40981b10c2e 0xf642248bd114ea 0x1fe40928217172a))))) (q (q (q (q (w 0x75c23083a504f2 0x199427584ed1726 0x3143198627044a 0x48c13a8181000e) (w 0x3143138221096e 0x6c61658bda8303 0x606091814f0301 0x48c0b1c1630fe1)) (q (w 0x15ac13088128367 0x31431381ae8443 0x6bc11087a2835f 0x6040d9856b0246) (w 0x1eb45cf87a2835f 0x15842b581af02aa 0x155c09186270366 0x6be06285930302))) (q (q (w 0x202c2c986dd16cd 0x138404b869f0246 0x15720d9c0c5035e 0x30245b381d10c8e) (w 0x48c3198627042e 0x142c29885930aae 0x128406f81b1108a 0x6040d9856b024a)) (q (w 0x47427080970d3e 0x48c0a780c5035e 0xa2434540c5896e 0x22dc0b488aa8247) (w 0x15ec2ad88aa824b 0x1c2c0fc8ae48303 0x6060c0855b12a2 0xc7418c80290585)))) (q (q (q (w 0x6c633a8824835f 0x6ce1b683690a49 0x88640e855f1025 0x9d630086270cf5) (w 0x1a1a132c43d04c9 0x191c35882830b52 0x1ea43558b670eb2 0xd74130825304be)) (q (w 0x31444c86650a0e 0x2bb213cc6330c2e 0x21a4151c9db0992 0x31404b82450e0a) (w 0x14943a482748587 0x164c16182cb0ae6 0x189c40c8279112a 0x25c12287050ffe))) (q (q (w 0x31444b86d1018a 0x164c081840684eb 0x166407082d884f3 0x124c5958a030b6a) (w 0xc0c13c843b0d4a 0x9d435284930876 0x1a940818a0284f3 0x9e424986a5001e)) (q (w 0x58427d427584ea 0xb0e07088fc84f3 0xf2a187c059047d 0x189c485431582be) (w 0x1bf404b435d8926 0x19fc19e4097818a 0xd7413a80c5012e 0x24613a80c50122))))))) (q (q (q (q (q (q (w 0x207a04bc0f711e9 0x20dc09288b304c6 0x49611e822e818b 0x1684402856b10dd) (w 0x92c451423d8b62 0x15f42bc80c5024a 0x2932062c8b71156 0x2012092c8a302fa)) (q (w 0x207c30b80c5818a 0x22dc45588a3047a 0x184c062423d911a 0x159c40240c5847a) (w 0x31440f423d847a 0x158429d40c5847a 0x92e2b08a14847b 0x215a12ec25d1145))) (q (q (w 0x1f942158a4f0bea 0x97213ac69f0c8a 0x53c275846115f2 0x195c34f82750956) (w 0x2cdc44c82631166 0x1584318853b05ba 0x15e4402881f106e 0x31407b857d0af6)) (q (w 0x20da062c88d116e 0x1a1a12ec81f04c6 0x15fc3178837050a 0x16cc4f142758af6) (w 0xda62fa842086bb 0x792062c2750189 0x6f41a283c10b7e 0x30b423680d4837b)))) (q (q (q (w 0x35600386ad0e72 0x9d61ff82c307f9 0x21ca161c0f7047d 0x227444188a70882) (w 0xf2e1b1858e86db 0x231c1bf85e7081d 0x10161e4879487b7 0x2e9a203c48711c9)) (q (w 0x2eba205c6770bde 0xf8c205864101ee 0x101c2438659069e 0x1e9c1308816880f) (w 0x13f40ae8407105e 0x2052203c225090e 0x10143d2882d04c2 0x121c27c84fd02ba))) (q (q (w 0x5cc3064405880e 0x89440b440782e2 0x8943b3440b902a 0xbd421044138122) (w 0xece26883b2882b 0x1a1a220c2b514c9 0x18bc4494449984a 0x134421984148897)) (q (w 0x10cc2688aee882b 0xa9c19f851488a3 0x740108017005e 0x19143e044678866) (w 0x2abc112823a88db 0x11de30384208477 0xc22241c63d1241 0x1c2260c391003a))))) (q (q (q (q (w 0x17bc46d45358786 0x156626684048a73 0x27fa1b4c5ef06d1 0x246c339455d8bf2) (w 0x13722aec55d0a72 0x116e211842708b6 0x15f62dd83010d01 0x1a8c450874d0d31)) (q (w 0x18f426987528aff 0x1dfc03e88128b03 0x2284031822e8b43 0x191c579842480c7) (w 0x3022d6c5f90c06 0x16ce1f2822b01f2 0x16942d886870ee1 0x16ee006882e8b6b))) (q (q (w 0x12fe1ec84bf1179 0x16fe112809110f1 0xbec0b781730aa1 0x1c22a8c7d30c82) (w 0x102a2e4c4d909ae 0x1d9a205c8170122 0x17842558b290b46 0x1b1c31785b50d16)) (q (w 0x9ec156854d0b4a 0x5c40b786430586 0x184e24483568b6b 0x19b60b9816f13a1) (w 0x16d2297c5930a5d 0x5400f861702fa 0x1d5416487bb0036 0x104c3b9852f0eae)))) (q (q (q (w 0x6c00a801f02da 0xf7431384068593 0x1fac164875a880f 0xb2600d801f002a) (w 0x5c42dac27b0585 0x1a360b786410ce7 0x1b1a309c4990c25 0x19042a685a5121a)) (q (w 0xb24346816f02e6 0x6c03742c98fbe 0xb24321817302de 0x98c3dd406f8fbe) (w 0xf64222898a8593 0x2061b080808d57 0x1f1439a8aa90f6d 0xb243f546c38fca))) (q (q (w 0x7c00d84130da3 0x5400f876d002a 0x1b763e986d98036 0x1d9c4de84ab0b45) (w 0x1b9e00d801f002a 0x1fac20380f70b59 0x543b384310dce 0x101a373c01b003e)) (q (w 0x1b9c3b886d10cae 0x7c00a87670eda 0x5bc0b885b50036 0x16d60b78672880f) (w 0x19ce36e868d0fbd 0x5c433f82910585 0x19040e581c502de 0x120a346c6dd0fbe)))))) (q (q (q (q (q (w 0x135c1ab448389a6 0x195c34f8b49124e 0x482368c66d0602 0x10d4090c15d0c26) (w 0x1fac5ec87d709a6 0x184e33683010da2 0x1fac24186a90fad 0x184c011814704d2)) (q (w 0x184e00d8015003e 0x1b0a368c6411491 0x95c14d84ef0fb2 0x11c40a784b10976) (w 0x9a409087968d87 0x1fac36187d7086a 0x1dc430984ab0da2 0xc0420386730d1a))) (q (q (w 0x1db436e86410cda 0x7c00d80150fbe 0x2b4425586cc8243 0x1f5c25e868a880f) (w 0x1bc2a287ef080e 0x7c3b681210b4a 0x150c2da801b002a 0x16c4090806f0fbe)) (q (w 0x1fba037c7df0242 0x104c3f585b11322 0x1db4090806f0fa6 0x1f7c00d8015003e) (w 0x7c164876c80df 0x1542090c01b002a 0x1fac20984078ae2 0x6c00a801f0242)))) (q (q (q (w 0x109a037c06f0fbe 0xc62090c5a31616 0x2b1a2a1c8c705c2 0x6c00a801f05ea) (w 0x2dfc13080228a8b 0x1d9c3b682c90fd6 0x6c00f80150ee6 0x167c29642c98f76)) (q (w 0x18940b9816d058e 0x15141f183568aa3 0x15162a8862505ea 0xd5c2cfc4d90521) (w 0x1514213842307c6 0x15160e581c50aa2 0x71417a859f0845 0x82437245518396))) (q (q (w 0x5f40a7829b0f7a 0x1a842fa8b6c8b3f 0x167c3eb8929092e 0xd643f5827b0cae) (w 0x1d540e581c50522 0x98c3f585450eae 0x3dc21b806f0eda 0x5c40b786450586)) (q (w 0x6c00f80150ee6 0x2ebc26b82908a8b 0x10dc2a8854506ae 0x191416181cb038a) (w 0x1dcc07b817102de 0x151600d801f002a 0xa4413186750fd5 0x543b681cb038a))))) (q (q (q (q (w 0x1914161801f0036 0x15a43ed817102de 0xb2403785450eb6 0x6c00a87730eaa) (w 0x98c3b64015803e 0x1be1c289188037 0x1eea0b7c0c90385 0x1ab200ac6d9002a)) (q (w 0xf5c1fa417185d2 0x5cc0b685768387 0x5ce25d84e682db 0x71629e8adf0a75) (w 0x72e238861112dd 0x14b2148c49507fd 0x103a161c1e7134e 0xa42164c3d91592))) (q (q (w 0x133403042918876 0x1016350840480c3 0x1dca29dc0e10805 0xfca2a2c0ef01e6) (w 0x13ba2a8c61f0b0e 0xd722bbc3ab08ea 0xe5c056435d8602 0xe7c21140ad816a)) (q (w 0x123400b43978736 0x1244113439f893e 0x13ac1bf83ae8b0f 0x10e427d43af89de) (w 0x16d62668bae8b3f 0x14ea28ac2fb0a29 0x1234200453b859a 0xa4606f82908c27)))) (q (q (q (w 0x2dd22cfc4950b3d 0x1a8c531414b8296 0x11c43ec84ee8cdb 0xde424881308ce7) (w 0x14b429285c50142 0x14142ca86291316 0x156c13f881b0bce 0x217c2ba82d10b4a)) (q (w 0x20741a483451026 0x155c00688150b62 0xffc09389ec8263 0x10e4162800f06f2) (w 0x208c098880d0922 0x1024006840b102a 0xf0c2e985d70aae 0x4c60788426824f))) (q (q (w 0xcfe19f82f5002d 0x11541c9836b00e1 0x11e448f84008693 0x108a296c3e908c2) (w 0x1c5427c80ff0722 0x1264045455b89a2 0x171606e810e8117 0x1e82066c1610199)) (q (w 0x24fa0b0c0f501e2 0x6e603d83b70372 0x1c2346c49d07f9 0x15644da81b7044e) (w 0x14d61dc8534844f 0x3ea09ac1351379 0x270420746c3860a 0x1b4626486330b86)))))))) (q (q (q (q (q (q (w 0x3021e0c3c11601 0x15ac3f8422d845a 0x19041ae46d99026 0x1b762ca829486bb) (w 0x290417d83490659 0x1b9e2b087f08dcb 0x5ac37286ed903a 0x1b962ab86d90596)) (q (w 0xbb2379cbdd02c1 0x109a372c4310dca 0x19043d0830502c2 0x1bf62e488d48deb) (w 0x13ac296867b1045 0xfa4200891f0292 0x25545cd83088e23 0x205c00688148e2b))) (q (q (w 0x1c6e21a843b0e2f 0x89a38ec62905b1 0x102c27a84f309ee 0x20340a784ee89eb) (w 0x2064390c461074a 0x191458244f589ea 0xf340a9877e8e4b 0x1cae21b872482a7)) (q (w 0x206423080c71019 0xd2436c872b102e 0x13d41b584a508ae 0x22840318306894b) (w 0x1b641e484a489eb 0x1d262428534894b 0xe940a9474b894a 0x1b643a5881908c2)))) (q (q (q (w 0x113c252848d0f36 0x20620a9c36b0db2 0x169411e444f962a 0x1dfc5fa8818894b) (w 0x1d2e1d283cd0792 0x13cc29a84570e49 0xd2639088190692 0x113a22bc8cd0cf9)) (q (w 0x205423083a50e92 0x54c1a48817001a 0xe541c8845682a7 0xe562cb82948693) (w 0x1e6a227c723035d 0x1c74200426584ca 0x25c40e44f387fe 0x295440c467d8c62))) (q (q (w 0xd6c15d84e7102a 0xabc411840b06c2 0x1e6c1038c0e8577 0x4e40a9849b0ba6) (w 0x245c34586470b4a 0x208c2c9880d050a 0x1a7c4a9882486b7 0x1d262e48b488e43)) (q (w 0x54c1da878f00e1 0x164c2ab83c10bae 0x55c39043c185da 0x20341d283cd0efe) (w 0xf0417682f11032 0x175e25e86cc82af 0x209440682f11032 0x17442d283c10d3e))))) (q (q (q (q (w 0x155c176859302ae 0x1584285881c82af 0xf062ab87f108be 0x206410584330ab1) (w 0x25040d846cd8816 0x164c1e081568363 0x6da0abc2ed0c4a 0xf0620581390852)) (q (w 0x16840aa8c190f35 0x9ec2ec829b0efe 0x206429f818b1706 0x109c1e082dd05fa) (w 0x10dc0ab830d0f76 0x6c21e0c40b0cfa 0x58439d8819029e 0xf0620587f10782))) (q (q (w 0x102c0b5877b0e79 0x142c1e0881c82d7 0x180430486070a0a 0x164c312845f0bf6) (w 0xf0640682070ae6 0x206222fc9fb0a4d 0x18261e082f1029e 0x28b410983810bad)) (q (w 0x203c5388b9309da 0x283c0d8830d103e 0x182433a88250c5e 0x20541e082f11032) (w 0xb4341416b82d6 0x18262d281c48363 0x19d441284bd02d5 0x20341e082f11032)))) (q (q (q (w 0xfcc0d883f482d7 0xf06230897a85e3 0x19f617d84370845 0xf7421788ff0df9) (w 0xdc435d46838816 0xdc62fa841d065e 0x13aa20ec07b1611 0x18b205bc4a3016e)) (q (w 0x18f4524462d868a 0x10cc0db84f88d77 0x102c40c820b0792 0x1d3660689a88e43) (w 0x110c46e82871726 0x203c270814d09ba 0xbd416e89f102ae 0xbec40e85070c62))) (q (q (w 0x12ac3bf816b1036 0xcfa3a7c67f0816 0x82c36681b7124a 0x1eec3a787539032) (w 0x1e6a3a7c40b05ea 0x20540a686a9124e 0x134c2e486831032 0x107c3a788250d3e)) (q (w 0x107e3bf840b0956 0xa1c5c989330e99 0x1aec41284bd050a 0x55c40788dd0b4a) (w 0x141c31882dd13e2 0x5ac40d82fb103a 0xbd420f8721029a 0x107e406877f0816)))))) (q (q (q (q (w 0x162428e819d1285 0x1aec41285070a7e 0x1c844f888dd0b4a 0xb740b5881b05ea) (w 0xbec40e81570c62 0x1a0e40687f10816 0x1aa620583e30e55 0x5142778a0f147d)) (q (w 0x20541bc80b508c2 0xcfc1ac88ff010a 0xc8c5df87a10d52 0x1a0c2e883290656) (w 0x1eec40f880f0836 0xf3404d82fd061a 0x1aec41285a7083e 0xbd439088dd0b4a))) (q (q (w 0x18c416e816b1036 0x102c17d881d02ae 0x1a7c1b24085901a 0x8f42d2841b104a) (w 0xb743dd821b101a 0xbec40e85070c62 0x107c0b5881b0816 0x84c4a943238fe2)) (q (w 0x110c0a789431726 0x1eec40f880f067e 0x2142558a71061a 0x203411e85a70b52) (w 0x206c28382dd0fe2 0xbec40e863102d6 0x18b434f88250816 0x84e27080850d3e)))) (q (q (w 0x5e422182871351 0x299428e833f0576 0x16942e985890b32 0x55c3dd880f11ba) (w 0x141c31882dd13e2 0x199420582fb103a 0x107c1e6816b1036 0xc8c3f880850956)) (q (w 0x12942e941798426 0x5e441285c90b32 0x18c416e83230426 0x206c17d881d0a0e) (w 0x21420f83cd02d6 0xbd43a987f10816 0x42c40b0f76 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,1108004270019068111),(6,6980034645),(7,9445746396616023679136),(8,1135026966690889852),(10,163),(11,119860593524869),(13,657599221734547509),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(23,1035947774888738918),(26,564563529583925776382690467982),(30,990900230655549573),(31,954875284611965093),(40,19608263125813677294180403933310713928),(43,999917878961578119),(46,13825794191),(48,74357239927539943622721671),(49,140203236565127),(55,2150170653798176453410861072367660),(56,119860593524788),(64,468425493705203782),(65,8117526747124300128389),(66,139101711425588),(69,8301958159064376705157),(72,16980287575),(73,990861195576377396),(74,119860593524776),(75,127008023134409),(78,68010047270111171421732997),(79,69827377356839),(80,1351821),(81,586853704731496090487578239174),(82,9371648620262064889941),(83,140754603188453),(84,1819512527936462894),(86,7637744768020833730696),(89,67405252188283597323616392),(91,76472712474797131155865652),(92,85770296107048),(93,1139532215585316928),(98,876630),(99,53332488675393),(101,3837251565841264443409),(102,1153045214430691473),(106,2535563671855190644012429787316228),(113,9335065932723455115348),(117,119990241451739539671891972),(125,972895731307823239),(138,8080475631340185878675),(139,9039904516195933970589),(143,981897982155915292),(144,4990042280206309517741330728665222),(145,69826371108911),(146,8412237773999182356521),(147,633902377842991758777059565620),(152,9076770979996205891731),(154,572025876313808919),(155,77078356129417375983075356),(156,1139548160047980764),(158,1008892638194090080),(165,35738288988177),(168,531472590289051655),(169,14832771124),(171,139101710655540),(172,123705863176220),(176,118207634505780),(177,10469515304),(178,262470492295739760873408970758),(179,1153045214564786336),(180,140204712976574),(181,139103590490164),(182,125908377215139),(183,14647097636781151133702),(184,119989687954832939647385604),(185,53332488618063),(192,38217860717472568246997265673957744706),(193,10773132750418941878276),(194,563003285440184340),(195,121502545199133),(196,11544076420),(198,4612109407376003186714),(201,1324083581899038729),(202,1324114368627269638),(205,9408965508355497230498),(207,1013431426018943123),(208,140204712960220),(209,123705862881296),(215,802216581217963559589350285382),(216,262473514794756239832910438421),(217,9003056068993060839629),(218,125907840344228),(219,1139534415615606836),(220,65289632116567778966773893),(221,1436706559140151340),(222,76775349870719781553152165),(225,522468140014272531),(226,6612357717889013334045957464637512),(228,572024229798355023),(229,563009333559468052),(230,563005484866117705),(231,102266259734690),(233,35062686155517870314504269),(235,139645896450142),(240,1153052362061512877),(241,1153061709118496958),(242,1071984268623061157),(243,8744747577974843482260),(247,141302344679488),(248,139103322054813),(251,2535563671855448907461402672087084),(254,2576121063724932449364843182899244),(258,1144052860663316666),(261,141304223498292),(262,4362461201),(267,572010484829118496),(268,906210496653208160525018054719),(270,32947139744644019507281964),(272,126457259827252),(274,16979255381),(275,77380587521266242058190900),(278,7748474768760792842387),(279,140203236565158),(281,1134990129024237692),(284,17614238560735380151424584671998345233),(285,9335034403677772824780),(289,9076843046387410583687),(290,141304223498304),(291,1144000075715485717),(292,3837359656632179826705),(293,495452590436827177),(295,9445881518899099820187),(298,1819512527936405533),(302,1024107),(306,8117526769666904981532),(312,633901772789241148365995319316),(313,2515281262251981731506388558430236),(314,73753035317187856333185220),(316,8302034753247350751377),(319,4058752127208774099017),(323,69826907979835),(327,140200551743650),(328,123709353918621),(330,1099008066954502340),(331,1148557009107083426),(334,80273342496835),(336,64877494984771),(337,572013783363952705),(338,125908377215123),(339,887298196832829572),(340,896305396087570564),(341,950348591616016516),(342,124804368744580),(345,9003042553245503996105),(347,9335097462319832662148),(350,85768417050657),(351,11953868503918762827780),(352,11953940561512800755716),(353,4949474988141426546028659145416852),(356,37783285817035493674246214),(360,1031444175731146949),(363,954875284611965060),(364,1026932878649892996),(365,1026937276964839556),(367,139653278580841),(371,1139518464710180916),(374,15301681204),(375,140754468741325),(376,19275956121915083705894116554802036808),(377,12027736550504854511622),(380,65289669037080275546341511),(385,139103322153120),(387,963883583378350214),(388,1035941177416278150),(389,4990047236500343923826758267846721),(391,9076653866060902113415),(393,77380550686333686760734924),(394,68010268698602296885616785),(400,981897982156275784),(402,69823657410009289765077124),(408,628933389016735290321900470288),(412,1148541615004549172),(414,1144053409075953751),(415,8043748802220925706402),(416,1031448024156020871),(417,15053020595190753755202),(419,923326993851793540),(420,77380661294731738014687439),(421,414377899861377029),(422,932334193106534532),(424,468412297619251205),(425,986377388634980484),(426,563013732344225877),(427,119860593524899),(429,77379702077501769624830004),(430,1044962122512654543),(435,76473561164703735578198178),(436,1103503968993730758),(438,76167344708611022822998088),(440,348491185633562272011342376013384730091656),(452,1139534415615606848),(453,1139541010336301218),(454,38387453479846891496267846),(455,127008023060627),(458,1099005318040944813),(459,1076479072627450006),(463,995412629462950021),(471,101553347930352102320373776),(472,76473561146694288360972489),(473,77379554481080116186833097),(480,122610378350624),(485,1639370194458026028),(493,35667149065317488052002886),(508,414377900465750036),(509,50583239688212),(511,990910679573102740),(514,9408979012007554146520),(515,127007083225174),(517,16980295732),(518,563003285574426644),(520,51682885550102),(521,1139490979067232343),(522,9076811512392852299977),(523,108313439240333),(526,950370033166598281),(529,999917878962077846),(532,1013428127551529110),(544,35062833733975160203681865),(548,38387748699819012279222310),(549,139652338999382),(550,1108012517094449353),(551,982955826953629079724622422086),(552,9445746393866841956512),(553,4280131070491999150116),(555,633902377916765230322947842246),(556,74357940935342691024781490),(557,628947897159993720095716720790),(559,4949492321115697447272464794386473),(563,557138912068617926376649146470),(565,1139544861982810269),(566,118761685926086),(571,9076820523440800456902),(574,3209967671400791711748),(576,1099008066954502308),(577,1148557009174143191),(599,122408425186410819356295234),(607,572013783632502857),(608,8486484173537817460935),(611,837766849014022289),(626,47834460635158),(628,1153060608197492909),(633,544758907139085354416674603140),(634,9408879935014238273736),(644,1148541614803321039),(646,15436906723),(648,1148545463832322223),(649,990879889489010821),(650,8523409190731657060548),(652,122608030015634),(656,1071984270167023791),(660,1062977070777794724),(662,604180029024783564174210605108),(663,139103724937380),(665,35667407328750516205969490),(666,123709689569332),(667,3837251556495415623687),(668,1153060609405583580),(669,9002984002601856082053),(673,35667149065323535231688772),(674,117657878691926),(679,1071984270166769830),(680,31435797966661147733557284),(681,572025879535558743),(684,9445872500154771898583),(685,9445746396616225120463),(686,633901773380059439514267467926),(692,3800484189480675614761),(699,563003284903239712),(702,9408884439714182652111),(703,5172603778213791504075572200849542),(704,1148557008301646014),(705,1040455223679312073),(706,1148538315932745878),(707,9445746394417000456352),(711,1639370194458083372),(712,1639378441399271468),(719,68010268667072701447536797),(720,75321378766864),(721,14899929301),(725,1148557009711014095),(726,9261238420729274294334),(727,1648386740299874350),(729,118207835963539),(730,9076811514592278274198),(733,117654724190272),(734,140202833797265),(735,139103254085719),(737,69827377872990),(738,7969714102104635801733),(740,1148540514956050484),(743,69827377856604),(747,69826371133505),(748,436884902143926289),(751,69825297104947),(757,414377898519330836),(767,1031441426750709908),(770,327709),(772,6612657301796372035301741402112072),(777,73752555643291296035217556),(780,68726255427661),(784,454892702778335252),(790,139653010940109),(806,32039670540121858879045636),(809,1918587496001439842308),(810,3689691127350883926025),(816,9076897086833690337467),(817,454910297112125460),(819,563017029335531597),(821,3837386689776091471910),(822,9408884439714115485872),(825,563003285440143392),(826,17114833125),(828,140754468831452),(830,1040453574143320214),(832,9408911461862038323398),(837,69826371108926),(838,76473561074627897156280516),(842,262472305868950137102397882384),(844,1153061708313116862),(845,9408852905719019782279),(851,21103969179241865334269320676608843820),(853,51133398310982),(854,1787965337157812228),(855,1026930671908069428),(856,1751958533056086060),(857,1823994134176776196),(858,1842008532686258180),(859,3984965149814021595204),(860,9445872510600199127202),(861,1148557009174118615),(862,138001461330070),(863,8781713156154913759408),(864,9335151505515361149124),(865,1040450275608535175),(866,1013429776953188485),(867,127558852305022),(868,7969714098256210960517),(870,1139531115737645108),(871,15436906601),(872,609136625549358389139478339666),(873,15302459497),(874,3252503),(875,139653412798569),(876,13422633012),(877,3318043),(878,1099005318041018564),(879,896281203543040082),(881,38387269052944049075036225),(882,118211795034164),(883,7047274548),(884,1324114368627269641),(885,1139532216055480360),(886,15435898932),(888,3252519),(889,8117535783463565844532),(890,69823436044574055770128436),(891,1769972931565568044),(892,571992889958408224),(893,1783483730447679532),(894,77076990962261834710827060),(895,1819512527466643500),(896,1842030525603495980),(897,32038895664264827462058000),(898,141304223744096),(899,3350833),(900,14352044320389790793794),(901,14499618272979467206722),(902,33551602663459632861003820),(903,262474119626695511910847709250),(904,41543324360596109468558530138457489460),(905,860289795288826018),(906,5172623584951930333818784113606856),(907,117661972103220),(908,3350845),(909,123709621600308),(910,9039863975001919627396),(911,896273505350877192),(912,9335052413677496696884),(913,3252549),(914,122060287959250),(915,3318085),(917,122060220809417),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,8302025743298712903840),(924,14610298737421724516418),(925,125909182521477),(926,1139532216055480372),(927,1008892084880941109),(928,468400752277233669),(929,954848888547188789),(930,3318097),(931,1144000075715321909),(932,77380661420840773918228532),(933,114912454737972),(936,80273342496875),(938,80273342496808),(939,1026900988382969956),(941,900800198816596040),(947,954843394345042004),(950,80273342496832),(951,1134987379439861884),(952,1143994578694602878),(953,963850593599782998),(954,32038895664264827327799312),(955,1008886589873487968),(961,9224471042172615540923),(975,7268503610982702424105),(976,80273342496820),(986,3984965149812410720297),(988,9408879931166014644374),(990,59380540940324),(996,1103499020117516429),(997,3984965149811403989012),(999,10134519872),(1000,9445881521098727366875),(1002,468429892288651341),(1004,68725181653069),(1006,1148555359436914878),(1009,126459138875433),(1011,4058752127208505663561),(1012,65894242622850078675615876),(1014,123314344747336099095494722),(1019,77380661366798127675728034),(1027,35667591764660558150385714),(1032,138548934615093),(1044,125357748199465),(1052,4686036009552672604239),(1055,13221855397),(1056,8449581680390435315848),(1058,15436677225),(1059,17614238560735380151456110419145769004),(1060,463926291520200745),(1062,108312768209028),(1064,9445804950009323200717),(1065,1139534415481462938),(1069,15302557813),(1070,9445881522748867272866),(1071,1035937871297044532),(1104,140203236565190),(1106,67792777977970753722514664202713972768),(1118,463922444504809545),(1119,463924093772251215),(1120,572025880072405054),(1121,51682885672982),(1122,9335097462319832735908),(1123,4353900032388126875727),(1126,1153061708313116883),(1128,9445881522748330311893),(1130,9408839395470833500310),(1132,1067469668241670228),(1134,4353927054535982620742),(1135,119302649348148),(1136,633901768398830479986183807017),(1137,274854729019115366590001463342),(1141,119303454769224),(1144,544758907139085352214967066772),(1145,119302649348160),(1146,1040449725517078678),(1147,572025880072536158),(1149,7933005284632488460420),(1151,1139528917520589001),(1156,1013431426018943040),(1158,69827377872958),(1159,8117540287063462060180),(1162,139104663273524),(1164,262470492037476332793191841836),(1166,47834460618772),(1167,81919253839900),(1169,609131789255712075312540549152),(1170,140754468700365),(1171,140754468577437),(1172,9408852906269715611798),(1173,4280113056093489889316),(1174,88521222914112),(1175,140754468700269),(1176,8302007697010540576904),(1177,572022030372397118),(1178,9335052421375286984858),(1179,382843355278901268),(1180,9224371956933029240979),(1181,7969952819276588228756),(1183,936835043887792261),(1184,69823350833184),(1185,69825498456112),(1186,9445881522749001547998),(1188,2150190453584585897409895756611588),(1190,572010484829143110),(1192,463926292795432998),(1194,1148538315999994054),(1195,3837377660034230853670),(1198,53332622876701),(1200,3726683695789549985833),(1202,1148555905367113890),(1203,454914145604223049),(1205,4612235521359776161861),(1206,648571678091714612),(1209,887272903971323924),(1211,4280081520999218651204),(1216,7674624745369370738828),(1218,7674566190327676371077),(1219,1139529467276443805),(1223,85770296098869),(1224,69827377684545),(1226,9445881510651621875888),(1228,8302003217603390636168),(1229,9076811514592278274246),(1230,118761685827731),(1231,73752924596188818204934349),(1236,314470321470415540720478142508),(1239,77380587521266241387438240),(1241,9445746397715736682656),(1242,9445746394417134690464),(1243,68725987065885),(1246,69827377741886),(1250,126457259827241),(1251,140754468946149),(1252,40878426359450087458638502489129926804),(1253,463918595878494230),(1257,9445872500154570481824),(1259,1040457422433992870),(1262,56631627399206),(1263,8523409190730717511816),(1264,1139534415213011092),(1266,73752444949314401467441285),(1267,77380661402821425928437922),(1268,9261364533069014925476),(1269,85770296107060),(1270,10470006849),(1271,1139532208202579996),(1272,1867893),(1273,10134519860),(1274,332152148205239737023341769194789487059014),(1275,4612172464368527310884),(1276,9445881522749001416894),(1278,69825498677280),(1280,53332488708128),(1283,53332622778385),(1284,53332421550112),(1285,522470889196527684),(1286,572010485097168925),(1287,572010485097603104),(1288,9445881522747390746814),(1289,995412079304810661),(1291,119860593524800),(1292,1144034165945630846),(1294,69826908004411),(1295,140754468700333),(1296,53331616145440),(1297,125357748953229),(1298,68727262240860),(1299,35667149065325183559393312),(1300,572024230804594735),(1301,68725986992195),(1302,572022030170726447),(1303,752705931634138946563052240912),(1304,633896634412110201894426558526),(1305,17614238548355979832402798062946484240),(1306,37480722203628425615786028),(1310,572022031244599355),(1311,262470492148165809933201719312),(1315,9076798001594171465878),(1317,1153045214564909201),(1319,1148557008100319422),(1322,1139534415213011140),(1324,14942227534160608165904),(1325,123151678365736),(1328,35667149065323536439697440),(1330,4280131071041889673284),(1336,69825297129531),(1337,141295700901952),(1340,1148544913740849353),(1341,1026940575633997924),(1342,436900846203305999),(1343,108312969494662),(1344,37783211976012155150958628),(1346,54432000286740),(1348,609120302061871577360593395720),(1350,116558702747783),(1351,9445804952206936744081),(1352,36875705900513246224834593),(1356,140204713083100),(1360,269902968788186869195566759980),(1362,9334845229950213267601),(1363,563003286044188704),(1364,14905446628855839596585),(1367,981902380337037398),(1369,9408947493957323702462),(1370,972895731106521223),(1372,522468140417458244),(1373,563003286043754525),(1375,563009883315355680),(1377,77078245480477032680317118),(1381,8560262142083443769477),(1382,574473094970082798742581878982),(1383,999917878962102407),(1384,123709958054086),(1385,8117490718327281189009),(1386,1153061709319676109),(1387,3837359659931050475552),(1388,15089670863666976956420),(1389,14647012043646870560774),(1390,1067478469435760772),(1392,32946918275626545650696196),(1393,2353029415178698056204154487504965),(1400,563003286044024861),(1403,1004367593928802374),(1404,1153060609606852828),(1405,3837377677628094857224),(1407,4990042282926429514369593045598345),(1414,139652338819167),(1415,1144031959606591520),(1418,53332488675408),(1419,86321663098920),(1420,53332153073729),(1422,685850821877394178768682688578),(1423,572025878461734974),(1424,9076770979996407218326),(1425,1153052362329686097),(1426,37480722203628425615786021),(1427,168799330009764528013187258270646756999234),(1428,35062686146509021792247844),(1430,9445795942809799827632),(1431,454914145604149268),(1433,9003002018649834406021),(1434,8449631216137508806790),(1436,9445746397716005183689),(1437,8117540287063193264261),(1438,85771571437601),(1440,69825498677277),(1442,9408884439714182586569),(1443,32040297616812779986280454),(1444,1153061709118496990),(1446,1148544913942175945),(1449,69823350833169),(1450,8302034753247350694048),(1452,1153061707440578750),(1454,531488534885449778),(1455,139103590686940),(1457,454907547729051716),(1460,1022438075987951764),(1461,9335065929974743187604),(1463,8117540257923182280837),(1464,9076770979996205965462),(1465,53332622934081),(1467,999917878962151559),(1468,53330676531248),(1470,4353900032388126728239),(1471,139102651064477),(1472,70125667499474967975755911),(1473,968378385436033174),(1475,1130525566757953671),(1476,4021858626415561875526),(1478,77380661308244735987212496),(1479,9003002018649833898131),(1480,1013428677844263047),(1481,53332622811168),(1483,1144037465621504206),(1485,9076798003793396162695),(1489,65289927291497307614773383),(1490,1107983376009314367),(1492,4612208489316181753924),(1494,8560262140434176311432),(1495,9076798003793396162710),(1499,1008926177124515936),(1503,122060287959187),(1504,9445872504003733618864),(1506,8191327264454791561351),(1509,7933005263191206428817),(1516,563003286044188737),(1518,120960574890117),(1520,436895898468458528),(1525,995359295028215876),(1526,9076870068535266394247),(1527,414377899526103077),(1529,468426593351049284),(1530,53332488618001),(1531,21104030036379032638833938168294096940),(1532,69825498677328),(1534,563017029469773901),(1539,8117540287059636330629),(1542,522474738158420013),(1543,69823350833181),(1544,1842030526073315374),(1545,140200551743552),(1546,8560257638483816398993),(1547,69827377741889),(1548,534850247008262334054359171206),(1549,122604070346817),(1553,9408911464061128679632),(1554,4538430527368699109414),(1555,2251609936497483573855380341899308),(1559,3726625148993387438100),(1564,1139534415547629632),(1566,1031448023216472260),(1576,1783483730917580844),(1579,14905446628855504052265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e640c820b05dd 0x81c39886090ba5 0x84e3178c0f04aa 0xe8c15780ab1331) (w 0x16242e0877f14ca 0x1be414282130296 0x1fc440e8507101a 0x126c566879b0ae2)) (q (w 0xdec26883b30926 0x102440f817900e2 0x27c440d8157061a 0xf24366808502d6) (w 0x10cc1058227028a 0x1c82055c40b1032 0x209431e85ab09a6 0x2ae20588190156))) (q (q (w 0xf941b7841d065d 0x1eec4aa842100e2 0x54c205863d010a 0xda20bcc40b086e) (w 0x2140bc8677086e 0x209434f86570816 0x19e408b838a82f3 0x249c038848f0d72)) (q (w 0x118433c41178f76 0x2ac2cc869f09d6 0x12ac2e4880d029e 0x2ac205882502f2) (w 0x11bc3ea8bf882f3 0x191407b845a8427 0x19fc27080850816 0x102c21b81790156)))) (q (q (q (w 0x191421b800a82f3 0x2992005c1790816 0x136435d4227964e 0x282c113423d8b6e) (w 0x10dc20e832f055e 0x205440e850703a6 0x181c1f283dd089a 0xed400585fd07a2)) (q (w 0x214055817906f6 0x55c0b5881b13e2 0x199420587bb101e 0x21653881fc8017) (w 0xd72055c2b112ed 0xa0c38041578ada 0x1a2c3428651101a 0xe9c3b08319070e))) (q (q (w 0x203c51a85910972 0x2c409862f103e 0x146c0ed82130cca 0x204c2b28a0b1652) (w 0x864344416b8016 0xbcc18c84e302f3 0x1cbc3b180d30012 0x1c2439c870b0d96)) (q (w 0x1a141c383188013 0xc6a0e9c4b9074e 0x1cbc000802705e6 0x11cc0e987390012) (w 0x141c05589670cc6 0x282c0b585e10bce 0x102440f880f0d5e 0x206c2b2862f0816))))) (q (q (q (q (w 0x26005881313e2 0x76c51a81491419 0x141c53285430a3e 0xb6437a8359103a) (w 0x2ccc06c891f055e 0x10c439e840107fa 0x2440a891507ba 0x2c4098565101e)) (q (w 0x18bc4f8840b1036 0x2494038416b8cca 0x1c6c0db855903b7 0x15940b588190416) (w 0x102c40d800b1026 0x101429a84f882d7 0x102c38d81b709a6 0x1a7c49241fd8d3e))) (q (q (w 0x1c52109c16b104a 0x84c03887490b92 0x195c205863d0016 0x84e0b588250d3e) (w 0xeac1d38a350d6d 0x744406815509de 0x110c49a824f039e 0x204c31e8565101e)) (q (w 0x1eec33b85f50016 0x195c20586bb0b72 0x76c23986650d3e 0x1aec2dc81170f36) (w 0x17220edc69f0816 0x205435781db124a 0x1a7c20582130862 0x5ac41281fd1032)))) (q (q (q (w 0x206c00588130aca 0x12ac05b85c88427 0x2de23088250816 0x40621581010841) (w 0x1adc2a88a0b1649 0x13ac277837f0756 0x45c3cd880d02aa 0x1abc05b86bb0b72)) (q (w 0x84c230873d102a 0x209434f81fd1032 0x204c2b2880f02d6 0x27c4205881b0016) (w 0x12c17940b78cca 0x139a08bc319063e 0x5ae25c8155874e 0x7f6280815309f9))) (q (q (w 0x84e1e984ad05e1 0x291c060845d067d 0xb143dd86f30262 0x10042fb85ef07fe) (w 0x2ad2098c3dd085e 0x866409842f07ba 0x301a113c0e113c9 0x3f6218816101fa)) (q (w 0x2032127c0e1180d 0x3645b58823182e 0x1c4248824f0f42 0x168c25584d1099a) (w 0x3ea127c43107ba 0x3ee218824f00b6 0x3ec41280f71251 0x2fd207dc43107ba)))))) (q (q (q (q (q (w 0x11843bf8813075a 0x58407e807900f6 0x127c4f5880c81fb 0x168c4ce8455067e) (w 0x1e8441180d90262 0x204c10c800b00f6 0x2032098c4310f76 0x11842d184ab16e6)) (q (w 0xabc38f84268433 0x86420083ff0bde 0x10c41ee87a101b2 0x86609886e500ca) (w 0x15c3bf84ab140d 0x15e098843100e6 0x17bc1d6814d1245 0x86403c82270efe))) (q (q (w 0x10c41ee813100ae 0x3ee07d881880af 0x3f407d405780ae 0x95c406405780ae) (w 0x119433881dd0dee 0x16bc3b1870b0c96 0x514530881f101e 0x3ee3188359021e)) (q (w 0x208c07d89b7123d 0x23744ee81f9016e 0x1b9402b86310a0e 0x2dc41f4867f0dfa) (w 0x235425589291032 0x10c431e842705ba 0x3ee28783dd01ee 0x13ac23c80b71045)))) (q (q (q (w 0x1dfc60c879b0292 0xbec1828813140e 0x1eec28780fb103a 0x18f45b8842700ae) (w 0x235425589291032 0x15e07b83dd0862 0x100c1fe8187123d 0x15c40d862905a2)) (q (w 0x206431e8b7107d2 0x235426b84ab1252 0x15e07b83dd0862 0x27c441182d10d19) (w 0x135c02b860f0c22 0x18f446a86fd16e2 0x15e07b843107ba 0x189c24e899f016d))) (q (q (w 0x124c57c80b681f7 0x24c207ec8190416 0x1c4407e413181be 0x2dc03885930cb2) (w 0xf74313873d01f6 0x209207dc4ab0862 0x3ec411880d1836 0x3dc1ee864516e2)) (q (w 0x15e02b85a30862 0x246207dc1d90a45 0x18c45328a2703ba 0x61e34f8ad481fb) (w 0x2a620afc15f09f5 0x93438941d98c4e 0x57406e808a8433 0xec1b982d6844f))))) (q (q (q (q (w 0x93e1be83da8077 0x95607980ef0ecd 0x602141c6330895 0xa415f41818a62) (w 0x21e40f887a48053 0xc1c1cc8ac28577 0x190c17f8242857f 0xbc61f3845885af)) (q (w 0x90e32183050485 0x8fa183c49d0cf5 0xde2191c5550d22 0x11a40c640a18142) (w 0xb2c1ca418d87aa 0x15c419943298c52 0x14ba153c2a9054e 0xcae2c982951426))) (q (q (w 0x25921aec5710d8d 0x8063368b490402 0x13ac2768465108d 0x264440b43659726) (w 0x2e221b4c40b1046 0xdce04085cf06be 0xde658f81fb11ed 0x1512071c49301c5)) (q (w 0x56c289437d81ee 0xe5631283b08717 0x182159c6290565 0x10cc28a406187c6) (w 0xd2626c83488747 0xc1a098c43b0261 0x186c1aa43078c4e 0xec62b28afa86ab)))) (q (q (q (w 0x156a1d9c61f0881 0x136422b43db886a 0x100e2bd870c87cf 0x93a1abc35708cd) (w 0xad42a8424f8c72 0x3ae15080ea880b 0x15fa13ac62904e9 0x2dc44e442a180c6)) (q (w 0xdc630183708837 0x262185c6370615 0x26605a80af0406 0x4b2101c3c90cd9) (w 0x2840da4417882e 0xc2c41d40a18b2a 0x190c006855707a6 0x6c220fc2250a16))) (q (q (w 0x6c61f983f5144a 0xf4c32186d1083d 0x107e285800d0aae 0x75e26481d700a1) (w 0x11a41aa8ae31571 0xcee30a83d30676 0x7400b82a91141 0xfd2220ca190042)) (q (w 0x16c46114247848e 0x2842308499048e 0x113422082c70b2a 0x155c1e986150c86) (w 0xd7428583c9001a 0x19743e840a1883e 0x8ac08a42478d46 0x22ec131883c822b))))))) (q (q (q (q (q (q (w 0x2841238825044a 0x20e40d840a1883e 0x9a43d641b197fa 0x59e2b0816702ba) (w 0xa6c0a28beb09fd 0x20d42b087f286bb 0x14a4157835d083f 0x165c596820703be)) (q (w 0x1a5c00a827b051e 0x1a8c31f865d099e 0x20220efc3c90aae 0x107a1aec8af0ac2) (w 0xf4c0ef86d71322 0x894050835d0c2a 0x20e40eb41df801a 0x23da0ebc64917fa))) (q (q (w 0xa3c4f3444b8a66 0x34050835c88ab 0x18fc22a435d844a 0x115e00a828e88ab) (w 0xfcc04a84610a11 0x30f436b82af058e 0xf4c207844b05ba 0x10fc1ae81df0142)) (q (w 0x18cc30a800d0ac2 0x57426487b28897 0x11fc27c84fb0d46 0x10fc1ae83c908c2) (w 0x9a423e44598956 0x107c16e826309ca 0xfcc157802d187a 0x1854225845907ea)))) (q (q (q (w 0x341ae80a107a6 0x1b5c32481b0805b 0x12ac22c81670d46 0xb440183d3001a) (w 0xc34287833b0142 0x59e319861506ba 0xbc23d837b00a1 0x30f415782c707e6)) (q (w 0xcec0b3840f05ba 0xc341e986150c66 0x22ac1ae81df0a1e 0xb441a80a1005a) (w 0x145c55c402d8142 0x3423483550676 0x1b3c006402f8c2a 0xbc0eb40a1805a))) (q (q (w 0x284298830d07a6 0x20220b3c67f0c66 0x13e20d8c8a70ace 0x28c1ba82dd15ee) (w 0x16c435183130b9a 0x10fc0d8816705be 0xf4c11283e90c66 0xb41e4800d0aae)) (q (w 0x7fc2a6402d8142 0x28631d860112ca 0xc84220856514f5 0x91c0f083b90786) (w 0x1a8c33f85570b62 0x1b4a051c845037e 0x115c42285b10542 0x3401680a30812))))) (q (q (q (q (w 0x2d7438785ec8147 0x21cc2b5880882cf 0x173c136858e837f 0x32400280d50ec2) (w 0x2fc0b240d581a2 0xc4423484e502ce 0x1854319891d07ea 0x342b28bfd07a6)) (q (w 0xb4369800c82cf 0x18cc1e9815083bf 0x21d419d81d682a3 0xf4c319815103af) (w 0x143c298802d0146 0xa7c0b3415183be 0xf4c41c8649123a 0x28c40541678c66))) (q (q (w 0x1b620ffc00d0ad6 0x14c4402816701aa 0x342b580070a1e 0x19245fe83d31072) (w 0x77c0a881ff0c66 0xf4c31981d7005a 0x143c298802d0146 0xb40df40a383be)) (q (w 0x28e11280a3001a 0x28c006802d1089 0x160c1638356805b 0x28e29883a302ae) (w 0x35615482ab08d9 0x22240a8c22510f5 0x6fe1d58be082cf 0x20ba0ebc36b0259)))) (q (q (q (w 0x100a0efc82d005a 0x139c4d481fb0702 0x2e3a0ffc9bd0b86 0xb4c14a40db81b6) (w 0x894048887c853f 0xeec26884fa8543 0xa86150888a85a7 0x2e1c21083bf0611)) (q (w 0x180c2fc834509f2 0xe141c385c285bf 0xe041bf85c28623 0x202404887fa8627) (w 0xcee1a485008643 0x17121a4c3c30021 0x125459d435780f6 0x6c4285830a86bb))) (q (q (w 0x342ab83d30c86 0x1b8c44e430b9176 0xc2c457800d005a 0x2282185c83b1176) (w 0x158445783758dbe 0x3418588090362 0xb444e83d30c66 0x1e4039876e8363)) (q (w 0xf541eb81648617 0x229a1c0c3fb07ea 0xf9449443878ada 0x52a1d1c43501e2) (w 0x27cc40682151512 0x19420085ef0bee 0xa9417687f10b42 0x1dc3d083e101b2)))))) (q (q (q (q (q (w 0x205446f881300f6 0x12540638818887f 0x2c411880d13d6 0x204c40a8057102e) (w 0xde221fc43f08c2 0x11e448f4379896a 0x2032220c4e713ea 0x1cd43b485af0546)) (q (w 0x7e4220824f0756 0x19ac2f383d904fe 0x2054407881f117a 0x7f213fc63905ca) (w 0xce635185870672 0x102c220c9ed1045 0x2064406815d09a6 0x14d40f082008897))) (q (q (w 0x1eec2d882470d32 0x155c37682018d46 0x574005844088b3 0x1a8c38d84d303fa) (w 0x110624b844088cf 0x1860308b7700e1 0x11a603883091335 0xd3c2d584a90a11)) (q (w 0x15c31e806108d2 0x18635181fd02ba 0x13ea234c0571029 0x86c263446d82ba) (w 0x11f625d891888f3 0x3062252c14f13f9 0xd52256c2fd00fa 0xd563b083430b1e)))) (q (q (q (w 0x2462263c0871301 0x134456844c9947a 0x2d7c05b44e58602 0x6de20584e5036e) (w 0x1c9419285f5053d 0x203214fc59501ee 0x20943dd829f1836 0x10d42da84e500e2)) (q (w 0x6dc411864301ee 0x2644412429f9032 0x205c40681b71046 0x203214fc819053e) (w 0x205c41285139322 0xa444f6451580ae 0x6dc28a88228a2f 0xc4c34a45159032))) (q (q (w 0xec45b181cd00da 0xbec1ac88130d5e 0x16d4211807105ba 0x3dc272880d1836) (w 0x1c6c28a88150e2e 0x208c14f881b05da 0x203c40f8819036e 0x12920dbc8250c86)) (q (w 0x6dc412881508e2 0x74447184c8853f 0x14bc157883f15ae 0x1be40df8a0f05ce) (w 0x18bc298880f103e 0x143c0058813102a 0x2c00486d9029e 0x260db8825102a))))) (q (q (q (q (w 0x2034004829f1045 0x102c28988228013 0x20940048057102e 0x14b43a540098fe2) (w 0xcd42f986071032 0x102c411868113be 0x1c5c21e85710b62 0x205c006830d087e)) (q (w 0xf2458c8818836f 0x117434e429f874a 0xf8406c865d0182 0x27cc3d080710456) (w 0xa7c19b82cd058a 0x10fc0db82f705fe 0x190c1868571087a 0x242d8800d0e2e))) (q (q (w 0x30640b87f10ace 0x180c1e88af70d39 0xce42258698836f 0xa7e40c871b0d46) (w 0x3ac0bf82b91501 0x2e4c23283a70e72 0x12dc0a780c71632 0x204c2b386110c66)) (q (w 0x205c407881f0182 0x16c414f840b1046 0x243f885670e2e 0x214403840c1901a) (w 0xa7e2d882470d46 0xca40e789650f05 0x15bc288850b0c52 0x84c3238bfc8573)))) (q (q (q (w 0x103c25584b30d3a 0xae440a83d308e2 0xa7c16e8819036e 0x15bc5a285b11142) (w 0x190c40f87bb061a 0x184440b86330012 0x206c285840b1046 0x79429341b78182)) (q (w 0xafc1c889650b2e 0x15b445084f5032e 0x142c321822f00c6 0x1c5c31480090f76) (w 0x30440d81b70db2 0x25a031c0090b62 0x24060ca790c0e 0xdbc0f28040836f))) (q (q (w 0x1c4046812d03ae 0x42c086810712ca 0x10ac0cb85470602 0x180c3dd86bd11aa) (w 0x1a7403189ed0cba 0x208c40686430b62 0x18c07b800902d2 0x20645ec880c8083)) (q (w 0x208c02084ab09a6 0x2402b881502d2 0x2f6440c404180c6 0x25b2046c4ab09a6) (w 0x53c0a984ef0132 0x1c44f6808f025a 0x42c086810712ca 0x65c0cc84710602)))))))) (q (q (q (q (q (q (q (w 0x197435e88190856 0x1a6434e86a30c06 0x204c406808d064a 0x16c40b481b71046) (w 0x58400486430f76 0x18c23480630082 0x1dfc38d8a4a8083 0x1a8c10085570296)) (q (w 0x86c0a5877e80c7 0x1354038859d024e 0x205c12386a300c6 0x504074811080c7) (w 0x1b6c51f83830286 0x2e4c37f836508ca 0x95c2758b1915e2 0x12dc14d82150412))) (q (q (w 0x208c0318819029e 0x205402b88170816 0x1fc40e8880f103e 0x19cc23e8bd880c7) (w 0x1c60a78a0904ae 0x166c33c81530ba5 0x16c403888230d3e 0x207c14d82070412)) (q (w 0x1fc40a781d1101e 0x9ec22b880d00c6 0x205a046c0090082 0x2034031802d0b7a) (w 0x24020827b08ae 0x52c3bf808d1032 0x10413d880d0fe2 0x18422084f88013)))) (q (q (q (w 0x7f4233853502ba 0x3dc21a84590b6a 0x10632280090d46 0x99c12b86671351) (w 0x203c48689bd0986 0x2440e8649050a 0x10941e88041104a 0x10632280f7086a)) (q (w 0x11841f989c70d5d 0x208c005820b09f2 0x14d430183d10082 0x3dc21a85b5084a) (w 0x10627086450c2a 0x208c105835b016d 0x134425584e11836 0x10602084d3104a))) (q (q (w 0x20640058bd91045 0x83403840618082 0x13bc1ac8a3f04ce 0x12c42118baf067e) (w 0x10dc03084ab0976 0x203c40f87bb01ee 0x11c4186814f0c8a 0x10440c800b1046)) (q (w 0x250c0ea80848017 0x68405b4061850a 0x203c0308825047a 0x2f6441181bf1412) (w 0x204c0a784eb08c2 0x2064004881d0016 0xad40ed40618082 0x11c44118093047a))))) (q (q (q (q (w 0x19c2031c82508c2 0x163c0f681f3184a 0x24641408a270536 0x1d7c318825704ce) (w 0x271c05b40718e6a 0x208c32b823d0d3e 0x12f4412806300e2 0x6fc51080610956)) (q (w 0x2c40982211412 0x207c0208819029e 0x1854004881d101e 0x206423880c68017) (w 0x205c205802d0362 0x374364400b8016 0x205402b83688083 0x18a440d40618016))) (q (q (w 0xe9c271818104fe 0x11d42308817101e 0x15c205882308ca 0x157c0638b19102a) (w 0x18e40a8057102e 0x206c157825701f9 0x93c48f82b307fe 0x2bc45c9846108ca)) (q (w 0x203c40f80c71632 0x12dc20588230c22 0x53c40a8057102e 0x18c40988df0dce) (w 0x1840058009103a 0x216127834280c7 0x2062038c61100e1 0x7cc2a0406380c6)))) (q (q (q (w 0x5744f6408d83da 0x209441188150672 0x102c031843b00c2 0x15e005881500ae) (w 0x2f741668153065d 0x18e09889ea80c3 0x217c20e806113e6 0xf8400487bb05ba)) (q (w 0xf742058823102e 0x2c40a80570876 0x1eec20e806280c3 0xf74205882307c2) (w 0x23e005881500ae 0xf7420580631045 0xc6c157851680c7 0x23c409806300ca))) (q (q (w 0x2440e87f10ac2 0x15c1ee840b1046 0x186030800b102a 0x272c409835d13d9) (w 0x10ec03080e713e6 0x205c1e88009103a 0x15c1ee840b1046 0x22f2030c00b102a)) (q (w 0xf44004881d096e 0x205402b83dd102e 0x18e03088190016 0x31c578846104c9) (w 0x206a047c815096e 0x119415782cb01fa 0x95c063808f1726 0x158445f814f096e)))))) (q (q (q (q (q (w 0x206403188130fe2 0x102c411861100c2 0x15c1e883dd102e 0x203c40f800b102a) (w 0x19c2004c009103a 0x2e23a84e706be 0x2c52004c0091019 0x16542e8405788ea)) (q (w 0x18e24a815e80c3 0x309a047cb0d1181 0xa1c5c984ed03aa 0xa6c2eb8a2d1266) (w 0x26ca049c285029e 0x5a444540b789aa 0x121c24b8aae81d3 0x42e1b0896a81fb))) (q (q (w 0x142086c09102a1 0x220a028c4b51072 0xfea093c8910362 0xd8c57041438796) (w 0x19bc3cf83fe82a3 0x135c5d7415388c2 0x1244487415f8c7a 0x606269845482c3)) (q (w 0x6de31986311115 0x75e449802d1109 0x3e44ce85b5067d 0x58207cc6450866) (w 0xb443e41618872 0x4bc0c641db9116 0xa1c275800b03fe 0x77432484bd137a)))) (q (q (q (w 0x11c431786150b9e 0x7fe5c9827283fb 0x2222100c5bf110d 0xd8c014410d821a) (w 0x2a2014c7bd1256 0x126c33c420b8df2 0x88613387008427 0x9963d282250f4d)) (q (w 0x54e0be815313ed 0x9fe24c8489002d 0xa7e112840d0361 0x43c02080730555) (w 0x56448484fc8573 0xf7c30942bf8f3a 0x1fe415a87fa858b 0xbb63628aca85cf))) (q (q (w 0x202217fc0170fd1 0x20ba05cc7f30172 0xbfa194c82d044a 0x57425442ff803a) (w 0xd3c1a284f90a02 0x36e24a80da8673 0x2521adc3d31751 0x140c27e83bf099a)) (q (w 0xff21aec4510866 0x8f404a435f85a2 0x24ea1b0c4a3091e 0x63448c436981be) (w 0x774144812f0626 0x230427584e70016 0xa1c23886490b9e 0x4be31784bd0c2a))))) (q (q (q (q (w 0xbb20c6c2f51745 0x1d8c0bc42ed8b06 0xbd61d384e30e16 0x24e31784bd0125) (w 0x9d621e82cb04e9 0x22101c5710405 0xe463f9836f84c6 0x2521dfc02d0ff9)) (q (w 0x1c521f0c9b513a6 0x27a21a7c34f09ae 0x10d41a743fd8be2 0xc4c188831c869f) (w 0x4d609981348817 0x10b41ee862906bd 0x10362ed8c2486bf 0x582110c2570441))) (q (q (w 0x7e00f80f901b2 0x2f7407cc01501a9 0x7c21983dd156a 0x5863248bf6803f) (w 0x10561ee86450829 0x47c212c26f0011 0x124424a84150022 0x4600f8493090a)) (q (w 0x7e43d885b1255 0x18f432e84d70d25 0x6c611281b0823f 0xcea051c0a31065) (w 0x15cc292433b89a6 0xd1a20ac2c70b2a 0x2242215c0dd01ae 0x98413187a70426)))) (q (q (q (w 0x10e606f85fe8427 0x5b420e843d1081 0xed417f441d854a 0xa941ef841d06d6) (w 0xbfc2b9827485ff 0xbe61db82f884eb 0xcdc19680770551 0xbfe59e84ee8553)) (q (w 0xbfc1b6826f0f51 0x143c03b801d0916 0x118421c83e9061a 0xf24159836b074a) (w 0x15cc15483b5079a 0x5b415286290a76 0xb2c21e82750012 0xab415b84a685ff))) (q (q (w 0xdac1e482ff06a6 0xacc29d85730552 0xa9421e82750872 0x5b6165862902da) (w 0x20f213ac5fb1565 0xbe2047c27b011e 0x6c4190407580ea 0xaa61e4859e854b)) (q (w 0x1e62156c2610fe5 0x57447842b38c0a 0x441ee80df092a 0xa92159c42d0566) (w 0xacc3fe82a58722 0xade3518b588567 0x170a165c04b0d69 0x1ac4257893303f6))))))) (q (q (q (q (q (q (w 0x5ac3ac875f1542 0x7ee317866f0b1e 0x1fca17cc49f15a5 0x201404942ff8126) (w 0x8f437543218fea 0xc843ff41d983b2 0x76440542b38566 0x202415287fd0566)) (q (w 0x1ffa0ecc7f30722 0x305c404832116be 0x7740fd42a58fe6 0x11c42e7800b0482) (w 0x7ee30a86491182 0x202c0d08bd91011 0x7643fd82a50fe6 0xf0c21a84f88483))) (q (q (w 0x142404a42b389a6 0x2ce431e8435069e 0x1a8c15984d30a62 0x1ffc152880b0567) (w 0x9043ff83bf0482 0x252120c1d90ff6 0x16c412386a310a2 0xb43fe81570ada)) (q (w 0x2022190c1d90ff6 0x2f643fd432d96be 0x1fcc40487ff03b2 0xa9440581a10642) (w 0x2022120c2411006 0xc863f982a586de 0x202a1b5c4bd0481 0x90419084bd0342)))) (q (q (q (w 0x148433081ce8643 0x165404a86410a16 0x152c18087b70b2e 0x2efa1b6c6410a16) (w 0x14942938a7f086a 0x1ffc12084ab06da 0x19042858bed0642 0xed621a872486db)) (q (w 0xc843ff82410956 0x13f21b6c36d0bea 0x10d40ae84fb0b8e 0x904255826f0f32) (w 0xcb41b683210ffe 0x15b400483210ffe 0x9e621a82788643 0x1a1c40486470271))) (q (q (w 0x16a431a8289121a 0x1ffa196c3211006 0xc62196c32d06d6 0x13021b6c2b10756) (w 0x180c21084f905be 0x4e429c8659086a 0x164c1b587ff0d4a 0xc8418682410956)) (q (w 0xc7c1748ada85bf 0xfcc3ec837307ae 0x173c1e5858f07f6 0xc721b5c55f0c2a) (w 0xe141bf85410326 0x11ec22281f71352 0x1bec3b086ef06d6 0x95c13382210dee))))) (q (q (q (q (w 0x20243f9855f0c6a 0x1fd4402832d05be 0x90428781d90ff6 0x11b20c9c3211006) (w 0x11c43ff84ab0792 0x7643fd847f0f32 0x90423887ff0866 0x7643fd81930ff2)) (q (w 0x130c265834283ef 0x1df41038b5285bf 0xf242d283150ba2 0xa143ff890d0866) (w 0x2e43f984ab097a 0x7dc2e785890ae6 0x64c3fc82410cca 0x28a40f6840c8173))) (q (q (w 0x1a9459c41f78c6a 0x2e440484bd0ffe 0x64c3fc82410956 0xcdc0d9833e8173) (w 0x17d429580330666 0x15cc16783e30c0e 0x2b3c15540338f6e 0x12ac3db83e50066)) (q (w 0x90425587250482 0x98c4044033886e 0x12c40a780708327 0x1fcc23887f5100a) (w 0x1c60ec87fb1012 0xf5c17480270ca5 0xdb4134831f07f6 0x186c15880ab0756)))) (q (q (q (w 0x157c0c9807108e2 0xc8440182411012 0x1fec01987f90fe6 0x2e440581a103b2) (w 0x1ffa019c2410976 0x2e440580330566 0x296a019c3211006 0xcc3fe8241005a)) (q (w 0x1e62019c1d90ff6 0x3fc19d4071884a 0x10d424186a1072e 0x180c1cd81008157) (w 0x271c2c985d30bf2 0x51427b8941040e 0x125c243809509a2 0x1fec01687fd0066))) (q (q (w 0xcc24383e103b2 0x1fec01687fd086a 0x2ac352880b03b2 0x125c24380950fe6) (w 0xb43fe80711012 0x1c601981d90ff6 0x1c4019849b0549 0xd843cc40718fe6)) (q (w 0x20240198009055a 0x1fec1c881b10ffa 0x5bc1c0403383b2 0x201417f40ab8c46) (w 0x1c405cc7ff0fea 0x22019c0331016 0x3dc214407184c2 0x3fe24c8489012a)))))) (q (q (q (q (q (w 0x22c04a84cd16a9 0x1cdc21b80f10eaa 0x22e58b815d01fe 0x20241428c0d02c1) (w 0x1b3c14386a50fe6 0x12ac266809506b2 0x187c3fa832709f6 0x1cdc21b81d90ff6)) (q (w 0xcc400850706ba 0x202c4ce88030c6a 0x43c3aa838f0746 0x10dc58b808b06ae) (w 0x2022045c0ff02ba 0x12ac35287f3182e 0x3d434d84231016 0x3fc1ae808b05fa))) (q (q (w 0xd5a045c43702ba 0x2e207fc43701ee 0x24e43aa40b98116 0x40631e84d71736) (w 0x3fc08089270129 0x202434f8657047a 0x202c3f9800904c6 0x182205cc4370172)) (q (w 0x202438586bb0e5a 0x13b4238846f0956 0x10243fa880509de 0x141c0ec87fb14c2) (w 0x3fe31880331002 0x1d8c080c5af0389 0x1f540b0c70b0e5a 0x8345048a6101fe)))) (q (q (q (w 0x200c36785070c62 0x1df4049880b0182 0x2e40a2815b0fe6 0x7643fd87f5100a) (w 0xc3420480331002 0x58205cc08b0ffe 0x1f541d4820d1412 0x1b3c283863109de)) (q (w 0x24c40580c11006 0x7643fd87f5100a 0xc3420480331002 0x1f544638a3281ff) (w 0x2014367863109de 0x141c0ec87fb0fea 0x58601988011006 0x24c0b080c11015))) (q (q (w 0x1fd4402814f01fe 0x2e423087f3061a 0xf9a045c08b0ffe 0x115a05cc33f0b6e) (w 0x135c33c8a110b36 0x8f44938095091e 0x2fcc0aa40958d3e 0xac0c186e10e12)) (q (w 0x18641fd840504ce 0x254404847104c6 0x20143f986d31416 0x2004173861f0fea) (w 0x1fec04587f90066 0x8d456c409583b2 0x282c1fd83430056 0x1b4c2c5858d080a))))) (q (q (q (q (w 0x202423885cf02d6 0xb9c30f87f5100a 0x1fec3fc80331002 0x77407d402b83b2) (w 0x3fe5f7840481f7 0x147c51a85e103a5 0x28d428d41558a46 0xfdc2f185e703a6)) (q (w 0x3fc2378155046a 0x282c33280fb0012 0xbd408b41558c3e 0xecc28d872d0bc2) (w 0x11bc30f8a350e16 0x16440b7875c822f 0x178418c851b05c6 0x187c08b81d3074e))) (q (q (w 0x18bc0aa411788de 0x200417387f50da6 0x7643fd87f90066 0x22c04a880b0056) (w 0x10d42ac83e08057 0xdbc40486a502ba 0xae3f9802b0ffe 0xce0ec87fb077e)) (q (w 0x1ffc23880c70fe5 0xac3fe81b10066 0x1fcc0b181d90ff6 0xce1e282788057) (w 0x1572045c56b0a6d 0x14c1d840958612 0x1a5422741558092 0x13141c641618e72)))) (q (q (q (w 0x4ba0b1c3130b4e 0xf340f2412f800e 0x9c165416b8ae2 0x194a0c1c31f0632) (w 0xc7c18c80270096 0x22141128892804f 0x6ce3da802a8327 0xa1451882071281)) (q (w 0x191c3d383b9028e 0x2d7c4e3849b01fa 0x29c2c988930506 0x1e9a053c82f0d4a) (w 0x51e0f880fd84c2 0xc0c004815d01f9 0x84c2c481b2838b 0xad42b286a50012))) (q (q (w 0x222443381c510ee 0x51c00441b3814e 0x15cc16d41478366 0x27120d9c18d066a) (w 0xa9a0e2c82913ae 0xd6c0d841d3880e 0x79625b887883b3 0x72106c5970ba5)) (q (w 0x74a109c49d0916 0x74e21b8409071e 0x18ec53c82fb08ed 0x30bc1f680fe844b) (w 0x159c07fc8e1056a 0x1ba40d642418056 0x952133c17d12ae 0x3cc011884d0522))))))))) (q (q (q (q (q (q (q (q (w 0xdf4016802381de 0x95635282ee81e7 0x1d6a13cc3fd0cf5 0x104c3b984370482) (w 0x104c3b980d50eae 0xa1e21880d48483 0x104c3b982410ece 0xa9631286c08483)) (q (w 0x2e92153c6a31719 0xa1c3b942ab8c8a 0xa1e3b780150122 0xa743a880930ed9) (w 0x1dbc33a829d8ee2 0x90434f829c855b 0x90615680150ede 0x9043bb843501a9))) (q (q (w 0x1dbc1a982870476 0x35600a834d068e 0x632020c15b0081 0x2a9c0d8418d886e) (w 0xa1e312832a8483 0x60214ec63706f1 0x18f41a741818d46 0x8762bc821c855b)) (q (w 0x238a017c02f0361 0x10dc25642b38af6 0x7de0f981f68597 0xae2167c41906e1) (w 0xbac0b142b982b6 0x23e609808e82c7 0x22028c63700a1 0x119450040d581aa)))) (q (q (q (w 0x2400d80d485b7 0x20ac0b6882c8037 0x2c7401340d59066 0x5fc05e826901a6) (w 0x10140e68b2f12ce 0x9e30c8471056a 0x11c42028235165d 0x17a4337851c817b)) (q (w 0x1dd2069c61d046e 0x5fe0d681a903aa 0x17aa0e1c6150385 0x5f442483eb07de) (w 0x9a634f8926839b 0x15605a80550161 0x6a01cc0390311 0x65c0cc81cf0226))) (q (q (w 0x2d604888648163 0x4a2171c39f1675 0x20c2173c263125a 0xc8c21142e984c6) (w 0x25c17d860b0c0e 0x8b2175c0f70c7a 0xba444e41138226 0xba638e83fe845b)) (q (w 0x2eb20dec1bd0311 0x482163c2c70ae6 0x159c4ab412187ba 0x22741b7883085df) (w 0x2df403742f58402 0x26a434388dd11ee 0x1be32486350a0e 0x4da152c50b0549))))) (q (q (q (q (w 0x135c08f8a1104c2 0x9a43d441378402 0x2409b8bb704c2 0x2274100823d1062) (w 0xc240788584826f 0x10dc07888d48403 0x14c41f284d70402 0x33c23985ea81e3)) (q (w 0x3c441a420182fa 0x8f432b84d71692 0x804134879c81e3 0x285c0c38009105a) (w 0x8f4419802b01e2 0x1612078c01b0cea 0xf8c39580f70612 0x1fca17fc23d09ae))) (q (q (w 0x20b4181c79d0402 0x5c13481871066 0xc0a17fc23d05fe 0x61c416800904d2) (w 0x47c00e83039066 0x2342184c23d0b62 0x2ec33c42138426 0x84c41682010f3a)) (q (w 0xac0be87bd0b12 0x8f44198309106a 0x8400d40bb8cea 0x121c00bc017003a) (w 0x287c22a4021892e 0x84e1e18a168403 0xd22184c4e9107d 0x10d415682a70a12)))) (q (q (q (w 0xa9c28482128627 0xce2109c435055a 0xd0400d42a78772 0x10ec06642ad8e76) (w 0xc562b68850819b 0x19b4050c1e10141 0x8342ba41e18b62 0x8361dc85b70baa)) (q (w 0xc7e24284cf09fd 0x20b2190c0870159 0xfc40c143238b76 0x97445941838192) (w 0xc9e13487a284bb 0x5ca195c447100d 0x1a7c09b4173874e 0x6ec145432d913a))) (q (q (w 0xa2e0a381268377 0x8f42cd80210cf1 0x93442943338d46 0xccc2dc8017039e) (w 0x1604241823d04aa 0xcde24c80168667 0x19d405d82ff01e1 0x2ee33f883b14e6)) (q (w 0x5c26b848f0401 0x3c634f823d04d2 0x82100c8af0f5a 0x1dac0804269847a) (w 0x29840548c110e62 0x49a080c507144e 0xbfe44482630cea 0x6c409386751111)))))) (q (q (q (q (q (w 0x2e400b433984c6 0x10cc00a84990912 0x2e626986a31672 0x7c0ee83631469) (w 0x20ea00fc8430f7a 0x7764158833017a 0x217219dc2870341 0x47c50b43478d3e)) (q (w 0x20ec539823d0606 0x5a181c5b10cfe 0x7842be83498786 0x1a8c2698b490c02) (w 0x315c14d41e1848e 0xd3e14080a8869b 0x2b4a0e1c0c90385 0x66404c435382b6))) (q (q (w 0x22421b807d05d6 0x6663ce882b0f02 0x70c356825b0df5 0x15bc1ca42eb800e) (w 0x1d041a5435b8a16 0x6fc51087348697 0x3c443941bf9412 0x1884160435d8f46)) (q (w 0xc1eb80bf07ee 0x13c5c980ed02de 0x1c8c36a80070276 0x188423782c0809f) (w 0xf5c0e1822307ee 0xe30a80030192 0x2fe5278225115d 0x2524026813f0956)))) (q (q (q (w 0xd4449b404d8d66 0x132111c17b01a2 0x1c0df827b009e 0x22ba026c1b1018a) (w 0x293c11285af0a82 0x11409f84ab0976 0x1340d580470096 0x5433f835d086e)) (q (w 0x444380876b04f6 0x1acc36d82611412 0x53c0df80030446 0x1c13e82810dfe) (w 0x31462887230c2a 0x99a022c02b0362 0x6fc02283390202 0x1c33f832d029e))) (q (q (w 0x1bc413e82810dfe 0xac0d880c518a2 0x1340008194808b 0x1bc40d880c50dfe) (w 0x6d447a87e28097 0xdec1fb801707a2 0x1fb41608175046a 0x57c2758b93034a)) (q (w 0x1854073813b008e 0x10dc01585670ad6 0xe0c09f80ed0002 0x12ac27584ed0fda) (w 0x44421b804b017e 0x9840018a0906ba 0x1c13d8015029e 0x314439186d50e02))))) (q (q (q (q (w 0x9f414086ff0db6 0x158430a81b1018a 0x225a000c02b0ad6 0xbfa023c89d02d2) (w 0x15842b380470002 0xac0d8827b008a 0x2e4c16083f68003 0x69c255817b046a)) (q (w 0x10dc02580bf05de 0x9ec30a801506ba 0x1c0df80030222 0x9845048c510e46) (w 0x1bfc36d802b029e 0x6c4062827d0502 0x12e0748126808b 0x15ac4e2816910e5))) (q (q (w 0x5a4453404d8056 0x13e01585670fc6 0x25740278b4d0401 0x13421b80bf0956) (w 0x18c4023804b008a 0x9ec00a80010bba 0x22000c0090362 0x20ba000c00104be)) (q (w 0x5a4022c1b10176 0x19fc53981371076 0x2413d8001008f 0x5a026c2630003) (w 0x134004404f882a 0x5cc0458164809b 0x6141fd815107aa 0x69c0bd82350396)))) (q (q (q (w 0x9b412d81bb03ea 0x6ea05dc4710386 0x255c12d81f504da 0x2d3441540bb8176) (w 0x159c41a80bf9066 0x2ec073c5610ad6 0x1024062802b0cfe 0x6000804d0012)) (q (w 0x12dc46181330481 0x20c40268001105e 0x50c0e54001809a 0x5441fd404d88e2) (w 0xed205dc4710396 0x18f426986970c06 0x4074c27b0d46 0xdbc000802d0516))) (q (q (w 0x80c2b880a081db 0xf2435185b103c6 0xb4074882e8143 0x13a000c00101da) (w 0x27142f886010cba 0x134c0f086970fc6 0x1a8c01580150c7a 0x219a027c557056e)) (q (w 0x15ac02781db0142 0x13e01580150ac2 0xcb2050c147105d 0x41b780e996f2) (w 0x11e023800881db 0x179c08586550a7d 0x8d41fa83fb0bc6 0x252417781a70356))))))) (q (q (q (q (q (q (w 0x11c40e1822304b6 0xac00486150c62 0x42e413800d018a 0x15b4117858908bd) (w 0x185401581dd0ce2 0x29e400484710cca 0x1f7413a85f10c8e 0x20c408588350b62)) (q (w 0x2ea085c0ed008e 0x6ac11a83fb062e 0x96c4a482ef034e 0x2ee23881c30446) (w 0x8bc35a818b0115 0xd2c0b981dd06aa 0x20d40cc830d017a 0x5140a683a50176))) (q (q (w 0x9bc0e184eb09ce 0x20c441384710012 0x199400680c50056 0xd6425580ed008e) (w 0x42c26b84d9002e 0x1c05d8834808f 0x407440bb8056 0x24181804481d3)) (q (w 0x4dc022c83b0cea 0x3a633f80e914e6 0x20cc0ba859703d1 0xbbc0d380870436) (w 0x96c0a689490f02 0x20d405d84ef0446 0x1e7423881c31456 0xe0205dc02b04de)))) (q (q (q (w 0x62c0d3808b046a 0x20ac0ee8173045e 0xa3c07b80bb0f72 0x340628615002a) (w 0x2ee01584710cca 0x22085c06902c9 0x2a3c3c040bb8176 0x1a3c147814d0b3a)) (q (w 0x135c26c80170d22 0x5427384eb074a 0x20c423880bb0956 0x11e02380e906de) (w 0x11c4178b79110d 0x20ba023c00d0002 0x24136800d008a 0x11e02380ed1062))) (q (q (w 0xccc0a585bd0f21 0xac0238001002a 0xdbc023800d0516 0x2d2459c82128003) (w 0x134c351865704d2 0xafa074c83b0177 0x134c3518435054e 0x24074826f0176)) (q (w 0x3400080bb905e 0xcec4394001808e 0x17cc1a34047969a 0x11c41488a714f2) (w 0xac2b3856b002a 0x39e073802a826f 0x159c41883751065 0x20bc1e986330056))))) (q (q (q (q (w 0x3b4073c41f01ce 0x2efc15640ed8002 0x271409dc4d30866 0xac2b081db0fc6) (w 0x1fda09fc0ed0002 0x16c40f088670792 0x15ac2ab8015027e 0xb402786a30056)) (q (w 0x682000c0ed0002 0x13e0a78a4f0782 0x314076c1bf0699 0x4fe0158007001a) (w 0xf3407b82cb1829 0x4fc0a1c8730ae6 0x13c3d88791029e 0x5419682610526))) (q (q (w 0x13e0158001042a 0x3b6003814f01d9 0x19d43d881430f21 0x13c130827b01da) (w 0x31400a8263065a 0xac0008215001a 0x12ec53e8140809f 0x13e02780088283)) (q (w 0x13bc1d783a706a9 0x1c043a282990ce6 0x28ac23882570dfe 0x116022832c8287) (w 0x20d44a480670351 0x134068823502de 0x1bec35887030eb2 0x40ea81c3000e)))) (q (q (q (w 0x136238802b04b6 0xfcc11a86550351 0x2342f381850cce 0x1854318853d081a) (w 0x7cc0f684710386 0x314000804d106a 0x24026c02b001a 0x20c402780450a1e)) (q (w 0x3c43d5404f809e 0x229439a4067914e 0x1b6c50481110282 0x53c001c13f0006) (w 0x94c149800704c2 0x82460887290152 0x3406280010056 0x2400a826100ce))) (q (q (w 0xeba027c04f065a 0x9c5548745029e 0x50c12b82630c32 0x3406284711456) (w 0x9e1078209042a 0x17b2027c36f009d 0x20d43188507039a 0x27dc2f586690462)) (q (w 0x1854015804d02fa 0x114418800908e2 0xa64080404d809e 0x19d40b380090ad2) (w 0x20bc000867f024e 0x6dc1b7802b001a 0x134417888b110e 0x2f02026c00d018a)))))) (q (q (q (q (q (w 0x50c457404f8d3e 0x83c3c683cd009e 0x225c45582150412 0x159c3f189c5083e) (w 0xac02685570ac2 0x3b2026c001040e 0x402380090526 0xac00680c5009a)) (q (w 0x13e3128346808f 0x13400a8047024e 0xf1c07f878a808f 0x16644ca85d3064e) (w 0x1a7c11e811f002e 0x16c400082070056 0xa4c0038002811b 0x1c9c60882530532))) (q (q (w 0x98404688a70152 0x314023804d042a 0x40158209001a 0x5ac43340038012) (w 0x1c413280ff154a 0x1e1c444828f0d3e 0xc02581270012 0xac00a8215008e)) (q (w 0x16c42988001040e 0x20ba001c00d009a 0xcb2022c00d008a 0x5a001c0450006) (w 0x1162f8865d0dba 0x139c00b83a500c1 0x1afa023c4ab09ae 0x259402280170b2e)))) (q (q (q (w 0x5428887dd0cba 0x11c42b68157008e 0x4103804d0b62 0xc64258810a808b) (w 0x5cc1d284e7063a 0xa3c05f85970ba2 0x81c00a81c3008a 0x20bc06284710b62)) (q (w 0xac0008003004e 0xb742b6850f001a 0x116004804d1142 0x20cc05e80c11055) (w 0xc013882f009a 0x114006802b0002 0xdbc00140278012 0x2222001c0271062))) (q (q (w 0x5409b8127009e 0x1340d8802b0ace 0xc073836f0006 0x9e0d083128007) (w 0x9a44088489066d 0x1a8c103820d004e 0x5400181810002 0x19a000c0030276)) (q (w 0x2400a800104c2 0x78424183868003 0xc00a80010b62 0x222405381268003) (w 0x6001802d0002 0x22bc05c856910e5 0x2413083330f62 0xc000802b002a))))) (q (q (q (q (w 0x16c446683b48003 0xc35184d30002 0x6001802d0516 0xc01680e9105d) (w 0x2ec00482630002 0x220a000c003005a 0x1d0c004400386de 0x4001801501e2)) (q (w 0xd341278a588007 0x2c643f385d91726 0x7942d2827b029e 0x1a7c004894513f2) (w 0x21dc43e887910fe 0x18fc01580030002 0x1161318882804f 0x9e0048001004e))) (q (q (w 0x9c400f82310655 0x68443d850702fa 0x13ac2768461049e 0x220c34f802b0c62) (w 0x12ac0a786170002 0x2c6423c8b22803f 0xa3c2ec859b0f0a 0x5413d828d0d22)) (q (w 0x7c00440478d3e 0x9c131800110fa 0xc000887910ee 0x3c43d240038012) (w 0x2514023887704c2 0x5434f800902d2 0x7e02285b10c76 0x401588790006)))) (q (q (q (w 0x24bc22940038012 0x38c0d0887b02fa 0x1a8c00088830b56 0x185c31f802b0006) (w 0x24000887d04c6 0xa5c0718678804f 0x11431f86a30b56 0x400a8003004e)) (q (w 0x7c00440038012 0xac001856110fa 0xc5400b401f8002 0x9e2d886a3048e) (w 0xbdc013801f10f1 0x21f4432887b1142 0xc2b0856b0ace 0x441680010056))) (q (q (w 0xa6c14082208003 0x28841a187351552 0xe2bb82db04ae 0xd4a00fc5a30001) (w 0x38400d402781be 0x98c55d879c808b 0x12e0138016808f 0x135c00b81871075)) (q (w 0x136000801f09b2 0x118402582610f61 0x1e44026814f09d6 0x5c0c384ab140e) (w 0x400f84d909ae 0x11c01387808097 0x118427683ad0006 0xac12e84ab09d6)))))))) (q (q (q (q (q (q (w 0x136426b8017030e 0x12c0038001003e 0x127c06f812c804f 0x53c3c0879d0112) (w 0x51400b8a070292 0x136426b80270956 0x9e0048001003e 0x98444e8b7f0f51)) (q (w 0x4004883104c6 0x9e00f84d3004e 0x21ca025c42f06d1 0x1e8a026cb7f06d2) (w 0x20ea027c82b04c2 0x13402788ff1022 0x7c26c84d7002e 0x1360008431004e))) (q (q (w 0x13401382631055 0x1342558046809f 0x5c218804f06d2 0x400f84d909ae) (w 0x136131898e808f 0x20aa027c14f0579 0x11c027804b029e 0x136426b80170002)) (q (w 0x11e0048027003e 0x9c43488ff0459 0x136426b80170002 0x2400f84d3008e) (w 0x9e3a3883c803f 0x1dc2023c0a51109 0x24a025c0d701ba 0x1c2048061818a)))) (q (q (q (w 0x1c6003809280cf 0xaac2ef408d818a 0xf445b840a5843e 0x6fc1a740a787ea) (w 0x102406280ed029e 0x7c0158007107a 0xb0c01c82788173 0x19ec09686010076)) (q (w 0x10ac09640398c4a 0x15b414a82430076 0x542cc86250a16 0x2ee0be84048077) (w 0x31400380930171 0xfc14a40bd8812 0x14bc2c986250076 0x7440c4403b850e))) (q (q (w 0x47413b838b04f2 0x5dc13b403f8c4a 0xfc1578937017f 0x4743f687190306) (w 0x92a01fc47108c2 0x7242d382e10bc2 0xfe2c9803e8183 0x3864d481231231)) (q (w 0x20cc3c0803f1075 0x6440d4403f88e2 0xc5c0d640e380d2 0x38c00281d5126e) (w 0x281c0708177007e 0x118c2b484bd143a 0x31400387ed08de 0x30405e862f0812))))) (q (q (q (q (w 0x38a01fc02b0172 0x1ce407080ab02ee 0x193c54889328157 0x13ac1d580ab07aa) (w 0xfc25e8a1d09ce 0x31401580070182 0xfe05c862f0812 0x28ba055c0bf046d)) (q (w 0x9240d481ab02ee 0x14034831b00a6 0x179432880ab07e2 0x1c1c3b484bd02f2) (w 0x3143f687350e32 0x118c238811d0812 0xec41a405388de 0x3ec08b40ab9076))) (q (q (w 0x118c23882b5185e 0x2ae0558832817f 0xe9c2768145017e 0x185c23880530972) (w 0x1024062802b000e 0xfc05e80b90c5e 0x2fe25e80b880a7 0x7ec27581450155)) (q (w 0xfc02980bb017e 0x3140158007017a 0xfe05c862f0812 0x14e00f807110e9) (w 0x1024062803f1056 0x11cc030879c807f 0x1024003801f008e 0x19c0134047807e)))) (q (q (q (w 0x1e72030c01f007e 0x9c02380611682 0x2e0a013c01f007e 0x56c5e5403f8c16) (w 0x1861358918808f 0x2ae1dd83c5002d 0xd7a059c3a10165 0x5a05cc4cd09a2)) (q (w 0x1bea05dc49f091a 0x5a05ec25b04da 0x2fe21984290b6a 0x2592073c015039d) (w 0x5419f40e9802a 0x3c600a832481db 0x66a07dc01506cd 0x5410c40ff802a))) (q (q (w 0x42e00a84788203 0xae2088c0150595 0x542154117802a 0x48e00a88fa823f) (w 0x8a079c01501e5 0x540584023802a 0x2c617d82ec802b 0xb1c0da807b0379)) (q (w 0x181c22641378ae6 0x10dc07b809708b6 0x45a04bc2fb0c82 0x2e4209dc41b07ca) (w 0x7dc0d5413f886a 0x3a407f4141831e 0x2e4248801681ff 0x109a05cc5a309a2)))))) (q (q (q (q (w 0x158c33541438222 0x11606c8044828b 0x261206cc4a11531 0x10020a3c099073a) (w 0x18a401180db022e 0xd141d08035007a 0x18c1f4815d023a 0x8e06f82910876)) (q (w 0x13aa01ac16d114d 0xd4439403d83fe 0x45e0138884806b 0x1e9a0a4c2a1115d) (w 0x20b20afc7b10122 0x22ea0b3c82f13c2 0x5a620481d70122 0x221444f80271125))) (q (q (w 0x7c448416b8002 0x185c092416f9176 0x28a404f81aa824b 0x20ba04fc6490c5e) (w 0x10020b9c83d003e 0xf7421683ff0f92 0x5c60b8853e82f3 0x189414a80210611)) (q (w 0x1a940ab852f0b26 0xc4409a84108303 0x154c12d83650806 0x4d6003829d096a) (w 0x60e14e825b0dfd 0x96c03681411231 0x5062b5837302c2 0x60c0a0825b00dd)))) (q (q (w 0x12fc0b183730e6a 0x1be172856b001a 0x8740d782c90109 0xb9430b800d0c66) (w 0x15a042c7010e52 0x15ac00380850756 0x1be136806e80af 0x21643381b110c9)) (q (w 0x11220a0c0010325 0x18c42d4818f0512 0x2d443341618ac2 0x63c2068684816b) (w 0x7c43a41638b52 0x7c3d3418390ce 0x28c41a41858f66 0x51c5610ace)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089172),(1,309517049934562005758607958048),(2,15089819494550180372486),(3,67),(4,52),(5,4612235521360111845453),(6,6980034645),(7,9445746396616023679136),(8,123709488275657),(10,8523170473009478852740),(11,14631420108),(13,9798992004),(14,119860593524871),(15,2089175),(16,139103322218702),(17,557139516457749766244853325969),(19,64987585124550677579341877),(20,6571787945108127219751975408402441),(21,40),(22,15100207189),(23,50033618231368),(25,8302034753247283617937),(26,1135024212408041544),(28,5132034006641536011951442320662676),(29,626467483794062340174311063709),(30,20605184110272963805990943480818696220),(31,968389931113431190),(32,972863841242325125),(34,14295408774),(35,7933005261541938987153),(37,1144000627015204990),(38,10470006837),(39,10469777441),(40,21104029996760115457125443911306281032),(41,7933000729901207715905),(42,7674638256168252833927),(43,1393940871747577351132312344979248485190959145),(46,13825794191),(48,2150158270771006118241828038098973),(49,68010268680586249578455185),(51,118206023606337),(55,2576175536713918129830187176992809),(56,69826102698049),(58,7969925795479465107591),(64,468425493705203782),(65,8117526747124300128389),(66,963886881912619080),(69,328789163828887559),(70,69825498628161),(71,64684578780306681199599680),(72,16980287575),(73,572015433302425665),(74,348491185349625869929731716518047055528070),(75,1144041313979261129),(76,62871743399174749788635270),(78,68010047270111171421732997),(79,4686036001853406519304),(80,139103322161238),(81,8302003217597148430377),(82,7932847631705146376243),(83,4990007617582682640506336087547924),(84,1819512527936462894),(85,123709689569425),(86,7637744768020833730696),(88,70126220946839223790018693),(89,8228180198765087563912),(90,1139528366891368520),(91,9445881507353825239200),(92,1031448024357462229),(93,121510330744989),(94,1783494179029426222),(95,9076811512392449597590),(96,4685936918815461417001),(98,876630),(99,53332488675393),(101,3837251565841264443409),(102,1153045214430666897),(105,37782769240639186508480532),(106,54981219123264),(108,1148557009576698013),(109,9003024536647970824339),(112,21103644623547587729727411729937678380),(113,3837386678228132069383),(115,12483674284),(116,140204578291884),(117,14647246270964299276292),(118,981902929958609095),(120,8523395679932774531204),(121,123705192644636),(124,972895726811005060),(125,9335151509363248971948),(126,963856087936147509),(127,1148548761762775212),(128,105015240130715),(133,12483698833),(134,139103523487844),(136,7933005284632152948881),(137,7748474770410060284051),(138,986374640124461203),(139,628938527542097742421432213557),(143,112710479159430),(144,609136020532996767301737037958),(145,968384434159108228),(146,1026879545892315177),(147,138552828133500),(151,572025879267123285),(152,1013427024684040328),(154,2576175536713881281385733082751020),(155,9371981943267326009545),(156,1139548160047980764),(157,40878426359450087089496431791908749457),(158,1008892638194090080),(159,123709488226439),(160,139102583947390),(161,609131789255712103354114162833),(162,3800452665382795550758),(163,515043206305855224667444396165),(164,126458199507046),(165,35738288988177),(168,4021840607618468773892),(169,4381527881580363881775361295818793),(170,454910296507867143),(171,127008962699471),(172,123705863176220),(175,963887428715642908),(176,69825900961833),(177,38387748672796864155082793),(178,262470492295739760873408970758),(179,9335065892582823985216),(180,1144038008866963543),(181,67707668218695688320106549),(182,15369674953),(183,138546921832534),(184,65965332872682342717066262528634535940),(185,8456421440),(188,68010194889106354575933581),(191,262474722761255071392771211272),(192,1139537714687516887),(193,109959619199048),(194,85770363387932),(196,11544076420),(198,968387732828618887),(207,1013431426018943123),(209,123705862881296),(216,8322211925),(217,294039692322463433646375140678487245906052),(220,65289632116567778966773893),(225,50583239565331),(226,7933000780483373375529),(233,8523364146483743998084),(236,522470888928092228),(237,1035951623716372582),(239,123709421158464),(241,1153061709118496958),(243,8744747577974843482260),(247,141302344679488),(248,139103322054813),(254,572025878663045186),(258,1144052860663316666),(261,122106193731489567057715232),(267,572010484829118496),(275,123708816728197),(279,140203236565158),(281,1134990129024237692),(284,17614238560735380151424584671998345233),(285,9335034403677772824780),(289,1044962122311327879),(290,141304223498304),(298,16980385997),(302,2064491),(312,633901772789241148365995319316),(313,2515281262251981731506388558430236),(319,1013431426018943109),(321,17047404663),(328,123709353918621),(334,572025878663061551),(335,53332153114644),(337,572013783363952705),(338,1139537714687320260),(340,8302034749398053027997),(345,33551455035463848864268334),(349,9335007374925397393436),(354,9002997515050206601364),(359,5192923323600253524790751226568840),(360,1031444175731146949),(361,68010194893611054184792209),(363,1044962122311213191),(364,1026932878649892996),(367,15053115179580162408514),(369,7969952819826344042629),(371,66496713050079464272953397),(372,606657118139867958031944941700),(373,2535563671553217339956758638018564),(376,74357940935342691024519315),(377,12027736550504854511622),(378,15034138720),(380,7859236301295347466385),(387,1139548160517644493),(389,1134987380178100348),(391,9076653866060902113415),(399,77380661308244186030014624),(400,62568405198181712555810952),(401,117661972103232),(404,139102583947328),(408,628933389016735290321900470288),(414,1144053409075953751),(416,1031448024156020871),(420,123709689569486),(421,31435465893736024822325253),(425,990904628500660369),(426,8275532635339926829490472726577196),(427,7969898751339095310469),(429,1139537714687353033),(448,287234129043011769866463117318),(452,1139534415615606848),(455,127008023060627),(472,454910296508121096),(493,1153045214430683343),(508,414377900465750036),(509,50583239688212),(517,4686036001855554265096),(520,51682885550102),(523,66498188870676753547427984),(529,999917878962077846),(532,1013428127551529110),(550,1108012517094449353),(557,628947897159993720095716720790),(565,1139544861982810269),(576,1099008066954502308),(611,7674624745370176069774),(626,127008694264015),(633,544758907139085354416674603140),(634,9408879935014238273736),(644,1148541614803321039),(646,15436906723),(652,122608030015634),(663,139103724937380),(679,1071984270166769830),(681,572025879535558743),(684,9445872500154771898583),(707,9445746394417000456352),(712,1639378441399271468),(721,14899929301),(726,9261238420729274294334),(729,118207835963539),(730,9076811514592278274198),(743,69827377856604),(748,436884902143926289),(757,414377898519330836),(790,139653010940109),(806,32039670540121858879045636),(819,563017029335531597),(830,1040453574143320214),(837,69826371108926),(844,1153061708313116862),(851,21103969179241865334269320676608843820),(853,51133398310982),(856,1751958533056086060),(857,1823994134176776196),(858,1842008532686258180),(865,1040450275608535175),(892,571992889958408224),(893,1783483730447679532),(896,1842030525603495980),(898,141304223744096),(913,3252549),(922,14942340130748496445506),(927,1008892084880941109),(997,3984965149811403989012),(999,10134519872),(1006,1148555359436914878),(1009,126459138875433),(1011,4058752127208505663561),(1014,123314344747336099095494722),(1032,138548934615093),(1044,125357748199465),(1060,463926291520200745),(1104,140203236565190),(1118,463922444504809545),(1120,572025880072405054),(1122,9335097462319832735908),(1132,1067469668241670228),(1141,119303454769224),(1145,119302649348160),(1156,1013431426018943040),(1164,262470492037476332793191841836),(1174,88521222914112),(1183,936835043887792261),(1184,69823350833184),(1188,2150190453584585897409895756611588),(1190,572010484829143110),(1192,463926292795432998),(1195,3837377660034230853670),(1198,53332622876701),(1200,3726683695789549985833),(1209,887272903971323924),(1218,7674566190327676371077),(1219,1139529467276443805),(1223,85770296098869),(1224,69827377684545),(1230,118761685827731),(1239,77380587521266241387438240),(1242,9445746394417134690464),(1246,69827377741886),(1250,126457259827241),(1257,9445872500154570481824),(1264,1139534415213011092),(1271,1139532208202579996),(1283,53332622778385),(1284,53332421550112),(1287,572010485097603104),(1294,69826908004411),(1296,53331616145440),(1297,125357748953229),(1322,1139534415213011140),(1343,108312969494662),(1346,54432000286740),(1350,116558702747783),(1370,972895731106521223),(1375,563009883315355680),(1383,999917878962102407),(1384,123709958054086),(1385,8117490718327281189009),(1390,1067478469435760772),(1407,4990042282926429514369593045598345),(1414,139652338819167),(1415,1144031959606591520),(1420,53332153073729),(1423,572025878461734974),(1424,9076770979996407218326),(1434,8449631216137508806790),(1443,32040297616812779986280454),(1449,69823350833169),(1455,139103590686940),(1460,1022438075987951764),(1463,8117540257923182280837),(1464,9076770979996205965462),(1472,70125667499474967975755911),(1473,968378385436033174),(1481,53332622811168),(1483,1144037465621504206),(1495,9076798003793396162710),(1503,122060287959187),(1506,8191327264454791561351),(1509,7933005263191206428817),(1518,120960574890117),(1559,3726625148993387438100),(1564,1139534415547629632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x28617a80a11121 0x3620c3ca230259 0x223403840d98c4e 0x26d41a485028327) (w 0x15640ac89ef032b 0x6520ccc831086a 0x20c20cac7050ab2 0x18ac306419b8e7e)) (q (w 0x16cc09141a18a1a 0x13745cb845d17ba 0x2ad402281a58b46 0xf745b88b21003e) (w 0x37c17482c48357 0x3dc32281aa835f 0x1e745c980608357 0x287422181af009e))) (q (q (w 0x1c31684dd172e 0x58c06084ab0c5e 0x7c09088350026 0xac3178409018a) (w 0x191407b83dd16e2 0x6ac41585a30956 0x263c41d404f80ce 0x10043c086270082)) (q (w 0x18b45cb8a0709e6 0x1b0c022882b0956 0x2dc403381ab009e 0x191400f83dd0b46) (w 0x1411b404f81ee 0x69c0c58191014a 0x20d4070821102ee 0x2e4c1d487ed012e)))) (q (q (q (w 0x53450784ed09d6 0x31407b801f000e 0x18bc50e84bd0812 0x1d2002c02b0c2e) (w 0x116c1e880f912e6 0x50c02080c301ae 0x143c080470222 0x7c25e895d0f3a)) (q (w 0x20b430b80f70c8a 0x20b2002c04f00ce 0x14013c0270126 0x10240628007009e) (w 0x21e44b9818c800b 0x37c09e845b07a2 0x11c08881430186 0xa140cd814b0f12))) (q (q (w 0x185c07b8645003e 0x13e00288310056 0x267408a8301002d 0x1cc07880f90c5a) (w 0x191400f810f0276 0x1060ad80f70082 0x128c1c0837b0039 0x164c235867b08c2)) (q (w 0x30bc44a86250b5a 0x185c0218263113a 0x37c09e88790056 0x52c3c480410186) (w 0x31407b82850336 0x21a4418802b0812 0x60a002c005009e 0x2dc40b781a50006))))) (q (q (q (q (w 0x1c1ee8b21130e 0x31407b86450056 0x7c44f8409029e 0x13b45c982388007) (w 0x3b2020c14f000e 0x108c5d7873506b2 0x282402084ab0976 0xa0413e825f0152)) (q (w 0x11c3c982150536 0x1c0018117110a 0x31407b86450056 0x7c44f8409029e) (w 0x10613081848007 0x6ca001c4090006 0x2b3c22d862d0726 0x37408b812300ee))) (q (q (w 0x191402580df01ae 0xc00f889f01ee 0x140b984090082 0x1c01340038812) (w 0x10c421b816b018a 0x5c2002c0030812 0x70c542817b033a 0x225c01c84610bd6)) (q (w 0x1bec44e803b0b26 0x1c37c894104c6 0x1e240ad862f018a 0x10240b582850296) (w 0x30bc44a825f04a6 0xe2013c02b10f2 0x52c3c4815b0b26 0x225444e8831050a)))) (q (q (q (w 0xe60158879185e 0x1a1c48c81f90115 0x178c1ea837b0c9a 0xfd41a580170562) (w 0x1184251848f07f6 0x98c14c889d0072 0x21e431780070c2e 0x20c412f8253050a)) (q (w 0x23ac06280270056 0x10dc0b580051062 0x9e20480030862 0x225c0aa803b1129) (w 0x227403480e30352 0x82c13186b3046a 0x1e240ad80c5000e 0x10240b582850296))) (q (q (w 0x21e406880c90056 0x59404083f28073 0x130c16f85e305e6 0x1ccc34586870996) (w 0x1a45a386b503f2 0x8d40d381ad1292 0x185c12f82530532 0xac31780c5000e)) (q (w 0xe406880c9050a 0x20c421b816b004e 0x1443c840911d6 0x1ea408380030862) (w 0xc002883104c2 0x12540bc812c8007 0x5a002c15d0022 0x57421a82d306a6)))))) (q (q (q (q (q (w 0xddc2fa80fa8023 0x7421381c1038e 0x4fc5e2805b0a32 0x4a4008807f0032) (w 0x9e24d8b6f025a 0xe610281370341 0x8ac1f2811303e2 0x1dc1ab80f9071e)) (q (w 0x43c2da801f017e 0x3dc002815d086a 0x67a01dc0030c8a 0x4ec185801109ca) (w 0xac142814b0f22 0x3dc08786450b6a 0x9c131815d086a 0x3dc08786450b6a))) (q (q (w 0xc01d815d086a 0x5bc24d8194804f 0x57421a84e104c6 0x9e01380030812) (w 0x2e0a01dc6a513a5 0x86c080811b0452 0x2bc02a812b00ba 0x52c3c880ab0112)) (q (w 0x12640ae802b050a 0x3d432285b5003a 0x7401d813f086a 0x98c32285b5020a) (w 0xc09f815d086a 0x35c06e801b01ea 0x98c0b7403b804e 0x12640ca84090076)))) (q (q (q (w 0xec32285b5003a 0x4fc0ae843509c2 0x37400d80f50006 0x2044013c02701ae) (w 0x15242a388c48077 0x70411f87ab0312 0x46412683b1002e 0x16cc16e84d115fe)) (q (w 0x26745df822b07ca 0x1e403987a30036 0x43c5e587a500ca 0x3dc32285b513c2) (w 0x95405f4043886a 0x2e456e8306808f 0x4fc546801d14aa 0x3dc32285b50026))) (q (q (w 0x2cd43064013886a 0x2efc11583e509a2 0x2b42025c645133a 0x261404c81470742) (w 0x189402580e5006e 0x1143d28c2f0f56 0x16b402387a30026 0x3dc32285b50156)) (q (w 0x1de402180c3086a 0x984142814b0346 0x1de402181050056 0x984142814b0346) (w 0xc013803b0056 0x4e01384090082 0x182c08d824d047d 0x16448484270252))))) (q (q (q (q (w 0x16d400c813f00b6 0x1384496810f0c8a 0x29a00cc0f7086a 0x2dbc13f802788c2) (w 0x13844968617086a 0x3dc32280130006 0x2fc1c78038806f 0x1fc11583e50226)) (q (w 0x19142da801f0036 0xe607b8435021e 0x20d4071809f05d5 0x20ac23084e5046a) (w 0x1ec5b7827f006e 0x24b441b8435004a 0x9b407b800309c2 0x7c009883d00ca))) (q (q (w 0x134448440258056 0x6c01c8bbf0022 0x43c2da8019004a 0x3dc002882d086a) (w 0xc270892d0c8a 0x4b2002c0131076 0x7c403f40258062 0x126c01280190022)) (q (w 0x19142da810f000a 0x1384496843501ee 0xfe2002c0130006 0xf44157817d01a6) (w 0xd0455a832f1066 0xac00983c905fa 0xd52008c003086a 0x1b404f87010816)))) (q (q (q (w 0xfa00cc02b000e 0x1744de842704f6 0x22405784ab00be 0x643c080ab0066) (w 0x96c008882b185e 0x7c41e883704da 0x37c41680c30056 0x741ac8909020a)) (q (w 0x3dc32285b5027e 0x10d400984e1125a 0x37406b801b0006 0x7bc0cc4005800a) (w 0x474002883b09c2 0x134002c0130006 0x2fc12289ae8023 0x10d407b864509c2))) (q (q (w 0x4c008883b0006 0x7bc4da83888033 0x20ec001843516be 0x30bc41980130022) (w 0x6601580191056 0x4441d8167019e 0x143ce84090006 0x13c416740258026)) (q (w 0xc61e48acf156a 0x33c0158c2f1871 0x4fc01080050f3a 0x4c008883b0006) (w 0x20ac03b80308067 0x16d409f801d0066 0x20ec21a80f70c8a 0x7600180130022))))))) (q (q (q (q (q (q (w 0x16445af87cb1065 0x20d40b086b10eb2 0x96421a809d05f6 0x10a4010802b04d6) (w 0x2fc1ac80111076 0x143ce80f70c8a 0x4c41b801f107a 0x4e441940318006)) (q (w 0x13c408c82710cb6 0xc400d8bbf0b66 0x16d401584290042 0x33c21a80f70c8a) (w 0x20ec0b38025003a 0x1e7420480030022 0xf6a018c013000a 0x191421a8617004e))) (q (q (w 0x8404a402781ee 0x7bc0c08593004e 0xc44158c2f1066 0x33c07b802b086a) (w 0x20ec0b38025003a 0x1e7420480030022 0x940848013000a 0x20cc4248834803b)) (q (w 0x295405c86c3055e 0x19142da802b151a 0x20ec001843501ee 0x7400980050022) (w 0x20b406180188007 0x4c00e8003008a 0x712001c01d0206 0xac02d807700b2)))) (q (q (q (w 0x22c44558092800b 0x116c3208011912e 0xbf421183350726 0x15842ab801f000e) (w 0x4e00280f50056 0x1904182815708b5 0xac00989c51052 0x42009c0f5003e)) (q (w 0x6c1c78011800e 0xac2b0801f00f6 0x1ec1c7801a8033 0x7405881d2803b) (w 0xac2b08010803b 0xcd41c9845a8023 0x6400882fb0cfa 0x462ab801f0026))) (q (q (w 0x162ab80051701 0x1400e81370fc5 0xac2ab801f017e 0x191400880f70c8a) (w 0x2b4c01c400581ee 0x5741138499023e 0x2e400b82610f46 0x14c43485b50302)) (q (w 0x15ac06280f70c8a 0x142c12181570812 0x144e285571052 0x60a002c0030056) (w 0x1421b88eb0126 0x15ac2048007018a 0x25a002c02b0006 0x28c2b08835003e))))) (q (q (q (q (w 0xac001856b1056 0x9b409a4003800a 0x16015800700de 0x7e412d826d00ad) (w 0xc0504011828a 0xbd4046882e8027 0x36407e40198006 0x224400c8893105e)) (q (w 0xbd200cc00310ee 0x43200ec00300e2 0x1384009401f82da 0x50200cc0190043) (w 0xc8a012c2f50326 0x50444680070126 0x224400c83e905ea 0x6613180210006))) (q (q (w 0x8616681b905c5 0x660018019105d 0x9e43b81fd1125 0x974018c0711175) (w 0x64048800305ea 0xb7445081488067 0x9cc1ec86ab117a 0x2c6425b83ab074e)) (q (w 0x340018007018e 0x143c01a80330032 0xbd400c809104ba 0x1c8c01440338006) (w 0x7d402486fb168e 0x255c0d6825f04a6 0x3410a85d90196 0x5f400c861704ba)))) (q (q (q (w 0x8411940298056 0x10f403e810f01de 0xbd201bc15b01be 0x1552018c0030062) (w 0x2da42db8149002a 0x21c00b88bd05ba 0x110c1ec86ab05b2 0xf4041812d0252)) (q (w 0x12dc0a78a2108c2 0x37c17c8007018e 0x21cc018863f02b6 0xa43c8800d006e) (w 0x57c17a8033114e 0x64048825d0006 0x1a8c5a981688053 0x12540ae8019001e))) (q (q (w 0x522007c02b042a 0x229c17286290902 0x1b40ba817d0636 0x79c00788730196) (w 0xac0018791082e 0x57400c809101be 0x3e14882af092a 0xc631482c505a1)) (q (w 0x97c2f085e70d4d 0xc445389611092 0x21cc35184ab02d2 0xdc066802300c6) (w 0x10ec157800f079e 0x18cc0148291092a 0x37c00c80910056 0x3e131800302be)))))) (q (q (q (q (q (w 0xe641ce84c701fd 0x8bc45083bd032e 0x5a011c5b109ea 0x1a8c05b8587063e) (w 0x182c1878130802f 0x1004079801b0bfa 0x10ec31482d501b6 0x6e24a829101be)) (q (w 0x3c014c0911075 0x5b441540338032 0x12dc5038780806f 0x1400c40398032) (w 0x3c01c8036800b 0x20f201dc00305ea 0x443f3403d800a 0x20d2008c0190056))) (q (q (w 0x56c001803d0046 0x12dc41b850f0022 0x64019803b006e 0x5b400182f5001e) (w 0x53455f81528023 0x3406a878111e6 0x37c00c84b70056 0xe400c80911076)) (q (w 0x843e74023801e 0x20ac479807d021e 0x64006815b01be 0xce0c789508043) (w 0x3a426d810b0641 0x78c34c865f0cba 0x2b405d40378b62 0xe6043821b025a)))) (q (q (q (w 0x24fc2e580150a9d 0xef41d083990166 0x9443ee845d09b6 0x39c07480370452) (w 0x7ac01988350b62 0x56c25b80eb017a 0xac00c8633011e 0xe400182f51076)) (q (w 0x96c0bf806500d6 0x20cc002817d107a 0x49406f80911076 0x56c04d802b0032) (w 0xbd400880230042 0x3c3ce800f0006 0x5c22e84de800b 0xf241548643089a))) (q (q (w 0x147c17388350a0a 0x354415817d1092 0xac30b800d0006 0x37c0ac843b09c2) (w 0x20ec14882af092a 0x64048800f000a 0x13ec2558b1e8023 0x9ec28483b9107a)) (q (w 0x56421d801b0062 0x20ec24a829101be 0x64048800f000a 0x541868186802b) (w 0x37c14884950022 0x16007800502b2 0x16002800f0f39 0xa400c400f84c2))))) (q (q (q (q (w 0x16002826f001e 0x21fc000801d1109 0x3e00c800d000a 0xc05a82610575) (w 0x64006800509c2 0xcf415181da8023 0x444280030022 0x6400680051106)) (q (w 0x22144c8800f09c2 0x6400680050002 0x640068005105a 0xc00f80b4800b) (w 0xac00285670ad6 0x98c06a400d87d2 0x15ac006803507d2 0x3601580050ace))) (q (q (w 0xbd2007c007004d 0xbc324866700a2 0x21bc43a83d3005a 0x15ac042886710ca) (w 0x401580050ac2 0xca2008c003001a 0xc00684e1004a 0x1964178867a802b)) (q (w 0x113453f823b0456 0x6c446c82a50a5e 0x49c1ad86250ace 0x142c16b8643001a) (w 0x158400181490022 0x4600285570056 0x49c00880150025 0x3c008c00d0006)))) (q (q (q (w 0x3e001800d0002 0xf641598133042d 0x152c16e894d0822 0x190c460800b0b4a) (w 0x12d414e85530a16 0x185c442887d0c92 0x142b08557000e 0x4141802b0022)) (q (w 0x1e0078003001a 0x53420782dd0661 0x5442e78b0d161e 0x76413680d1055e) (w 0x1c1e98471053e 0x159c2b58617001e 0xa0c01580050ac2 0x44001800d0002))) (q (q (w 0x4413181de800f 0xc006800705ea 0xb409782f4800f 0x43444488a9024e) (w 0x4003887b1146 0xc0028567001a 0x90056 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2506578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4026 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),Z2166,(R u121 Z2939 121)⟩,⟨⟨(R Z272 u5 5),Z4119,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u15 Z1561 15),Z2353,Z3226⟩,⟨(R u76 Z598 76),Z1808,Z2486,Z3525⟩,⟨Z901,(R u37 Z1961 37),(R u101 (R u85 Z2736 85) 101),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4045 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z2217,(R u57 Z2955 57)⟩,⟨⟨Z370,Z4141,Z370,Z370⟩,(R u37 (R u1 Z1672 1) 37),Z2374,Z3293⟩,⟨(R u30 Z683 30),Z1846,(R Z2566 u178 178),Z3632⟩,⟨Z995,(R u101 Z1999 101),Z2797,Z3948⟩⟩,⟨⟨⟨Z87,Z4080,Z87,Z87⟩,(R u30 (R u21 Z1449 21) 30),(R Z2270 u124 124),(R u121 Z3039 121)⟩,⟨Z455,Z1735,(R u15 Z2395 15),Z3359⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 Z1885 37),(R Z2619 u179 179),Z3689⟩,⟨(R u85 Z1062 85),(R u120 Z2049 120),(R u120 Z2886 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u30 Z1512 30),Z2329,(R u121 Z3150 121)⟩,⟨(R u76 Z500 76),Z1771,Z2435,Z3488⟩,⟨(R u76 Z821 76),(R u37 Z1910 37),(R u60 Z2656 60),Z3817⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),(R u57 Z2923 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4032 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1187,Z2170,(R u121 Z2943 121)⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,(R u15 Z1573 15),Z2359,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u92 (R u76 Z608 76) 92),Z1814,Z2511,Z3557⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1971 37),Z2753,Z3909⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4066 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2221,(R u121 Z2980 121)⟩,⟨⟨(R Z377 u136 136),Z4147,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u101 (R u65 Z1698 65) 101),Z2380,Z3318⟩,⟨(R Z720 u94 94),Z1852,Z2590,Z3641⟩,⟨(R (R Z1013 u28 28) u148 148),Z2020,Z2824,Z3952⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1462 21),(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨Z469,Z1751,(R u15 Z2401 15),Z3390⟩,⟨(R u15 Z781 15),(R u101 Z1891 101),Z2636,Z3745⟩,⟨(R u85 Z1068 85),(R u120 Z2054 120),(R u120 Z2896 120),Z3993⟩⟩,⟨⟨⟨Z151,Z4105,Z151,Z151⟩,(R u30 Z1516 30),Z2335,(R u30 Z3167 30)⟩,⟨(R u15 Z525 15),Z1775,(R (R Z2457 u44 44) u176 176),Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z2663,Z3824⟩,⟨(R Z1128 u94 94),Z2117,(R u57 Z2927 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4037 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1194,(R (R Z2192 u44 44) u171 171),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1603 u79 79) u96 96),Z2366,Z3257⟩,⟨(R Z643 u5 5),Z1821,Z2547,Z3599⟩,⟨Z946,(R u101 Z1985 101),(R Z2777 u56 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4070 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u30 Z1294 30),(R u76 Z2253 76),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,Z1723,(R u15 Z2386 15),Z3323⟩,⟨(R u15 Z729 15),Z1867,Z2594,Z3649⟩,⟨(R u21 Z1045 21),(R Z2035 u56 56),(R u120 Z2837 120),Z3959⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1496 u94 94),(R u37 Z2296 37),(R u57 Z3118 57)⟩,⟨Z479,Z1755,Z2413,Z3418⟩,⟨Z791,(R u101 Z1896 101),Z2644,Z3756⟩,⟨Z1076,Z2064,(R u120 Z2908 120),Z3997⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4109,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u30 Z1521 30),Z2341,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u76 Z542 76),Z1788,Z2471,Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1937 101),(R u120 Z2679 120),Z3868⟩,⟨(R u21 Z1132 21),Z2135,(R u121 Z2931 121),(R (R Z4017 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4041 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1218 120),Z2197,(R u57 Z2951 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4135,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u30 Z1620 30),Z2370,Z3261⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1839 u44 44) u164 164),Z2560,Z3604⟩,⟨(R u91 Z982 91),(R u101 Z1995 101),(R u120 Z2793 120),(R Z3943 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4074 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 (R u91 Z1368 91) 92),Z2260,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z411 1),Z4161,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1728,Z2390,Z3351⟩,⟨(R u15 Z736 15),(R u37 Z1873 37),Z2613,Z3665⟩,⟨(R u21 Z1057 21),(R u120 Z2045 120),(R u120 Z2841 120),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u30 Z1506 30),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨(R u76 Z489 76),Z1761,Z2425,Z3446⟩,⟨(R Z803 u12 12),Z1905,(R u60 Z2649 60),Z3810⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u57 Z2076 57),(R u57 Z2916 57),Z4001⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4115,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u30 Z1525 30),Z2345,(R Z3208 u94 94)⟩,⟨(R u91 Z554 91),Z1798,Z2482,Z3519⟩,⟨Z896,Z1957,(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨(R u21 Z1142 21),(R Z2142 u170 170),(R u121 Z2935 121),(R Z4022 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4027 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1158 85),Z2167,(R u121 Z2940 121)⟩,⟨⟨Z284,Z4122,Z284,Z284⟩,Z1562,Z2354,Z3231⟩,⟨(R u92 (R u76 Z603 76) 92),Z1809,Z2487,Z3545⟩,⟨Z904,(R u37 Z1962 37),(R u101 (R u85 Z2742 85) 101),Z3904⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4048 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1245 57),Z2218,(R u57 Z2956 57)⟩,⟨⟨Z372,Z4142,Z372,Z372⟩,(R u37 (R u1 Z1677 1) 37),Z2375,(R u120 Z3298 120)⟩,⟨(R u30 Z687 30),Z1847,(R Z2567 u178 178),Z3635⟩,⟨Z1001,Z2009,Z2804,Z3949⟩⟩,⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R u30 (R u21 Z1452 21) 30),Z2276,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z459,Z1737,(R u15 Z2398 15),Z3375⟩,⟨(R (R u15 Z749 15) u143 143),(R u37 (R Z1888 u5 5) 37),Z2625,Z3690⟩,⟨(R u85 Z1064 85),(R u120 Z2051 120),(R u120 Z2888 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4102,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u30 Z1513 30),Z2330,Z3155⟩,⟨Z503,Z1772,Z2437,Z3489⟩,⟨Z830,(R u37 Z1911 37),Z2657,Z3820⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R u57 Z2924 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4033 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1188,Z2185,(R u121 Z2944 121)⟩,⟨⟨Z291,Z4126,Z291,Z291⟩,(R Z1575 u27 27),Z2361,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u92 (R u76 Z610 76) 92),Z1817,(R u121 Z2516 121),Z3559⟩,⟨Z936,(R u37 Z1972 37),Z2770,Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4067 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2222,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z384,Z4148,Z384,Z384⟩,(R u101 (R u65 Z1703 65) 101),Z2382,Z3319⟩,⟨(R Z721 u94 94),Z1854,Z2591,Z3642⟩,⟨(R (R Z1014 u28 28) u148 148),Z2022,(R Z2827 u56 56),Z3953⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4085,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1467 21),(R u37 Z2285 37),(R u57 Z3111 57)⟩,⟨Z476,Z1752,(R u15 Z2402 15),Z3412⟩,⟨(R u15 Z785 15),(R u101 Z1892 101),Z2641,Z3746⟩,⟨(R u85 Z1069 85),Z2055,(R u120 Z2903 120),Z3994⟩⟩,⟨⟨⟨Z157,Z4106,Z157,Z157⟩,(R u30 Z1517 30),Z2336,(R u30 Z3168 30)⟩,⟨(R u15 Z530 15),Z1782,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R u60 Z2667 60),Z3825⟩,⟨Z1129,Z2122,(R u57 Z2928 57),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4038 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1196,(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u15 Z308 15),Z4132,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u30 Z1608 30),Z2367,Z3258⟩,⟨Z650,Z1822,Z2548,Z3601⟩,⟨(R Z957 u27 27),(R u101 Z1986 101),(R u120 Z2790 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4071 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1296,Z2254,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,Z1724,Z2387,Z3325⟩,⟨(R u15 Z730 15),Z1868,Z2600,Z3651⟩,⟨(R u21 Z1046 21),Z2042,(R u120 Z2838 120),Z3960⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4089,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u30 Z1501 30),(R Z2299 u173 173),(R u57 Z3124 57)⟩,⟨(R Z480 u12 12),Z1757,Z2414,Z3420⟩,⟨Z792,(R u101 Z1898 101),Z2645,Z3765⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R u120 Z2909 120),Z3998⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4112,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u30 Z1522 30),Z2342,Z3205⟩,⟨(R u91 (R u76 Z546 76) 91),Z1791,Z2472,Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1938 101),(R u120 Z2685 120),Z3870⟩,⟨(R u21 Z1133 21),(R (R Z2138 u44 44) u170 170),(R u121 Z2932 121),(R (R Z4019 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4042 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 Z1224 120),Z2201,(R u57 Z2952 57)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2371,Z3262⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1842 u44 44) u164 164),(R Z2562 u178 178),Z3609⟩,⟨(R Z985 u84 84),(R u101 Z1996 101),(R u120 Z2794 120),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4077 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u91 Z1369 91) 92),(R u76 Z2262 76),(R u121 Z3036 121)⟩,⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1729,(R u15 Z2391 15),Z3352⟩,⟨(R u15 Z743 15),(R u37 Z1875 37),(R Z2615 u179 179),Z3666⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,Z2849,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u30 Z1507 30),(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨Z492,Z1763,(R Z2430 u79 79),Z3447⟩,⟨(R u76 Z814 76),(R u37 Z1906 37),Z2650,Z3811⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u57 Z2919 57),Z4002⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4116,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1553,Z2346,(R Z3209 u94 94)⟩,⟨(R u91 Z558 91),Z1799,Z2483,Z3521⟩,⟨Z897,Z1958,(R u37 (R u21 Z2716 21) 37),Z3898⟩,⟨(R u21 Z1144 21),(R (R Z2143 u44 44) u170 170),(R u121 Z2936 121),(R Z4023 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4028 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1167 85),Z2168,(R u121 Z2941 121)⟩,⟨⟨Z286,Z4123,Z286,Z286⟩,(R u15 Z1563 15),Z2356,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1811,Z2488,Z3547⟩,⟨Z906,(R u37 Z1969 37),(R u101 (R u85 Z2745 85) 101),Z3907⟩⟩,⟨⟨⟨Z35,(R Z4049 u90 90),Z35,Z35⟩,(R u57 Z1254 57),Z2219,(R u121 Z2977 121)⟩,⟨⟨Z373,Z4143,Z373,Z373⟩,(R u37 (R u1 Z1678 1) 37),Z2376,(R u120 Z3304 120)⟩,⟨(R u30 Z690 30),Z1848,Z2588,Z3637⟩,⟨(R (R Z1010 u28 28) u148 148),Z2011,Z2806,Z3950⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4082,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u30 (R u21 Z1455 21) 30),(R u37 Z2278 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z465,Z1749,Z2399,Z3385⟩,⟨Z777,(R u101 Z1889 101),Z2626,Z3694⟩,⟨(R u85 Z1065 85),Z2052,(R u120 Z2891 120),Z3991⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,(R u30 Z1514 30),Z2332,Z3158⟩,⟨(R Z510 u90 90),Z1773,Z2450,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1912 37),(R u60 Z2661 60),Z3821⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R u57 Z2925 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4035 u90 90) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1190,Z2188,(R u121 Z2945 121)⟩,⟨⟨Z292,Z4127,Z292,Z292⟩,(R u91 Z1592 91),Z2362,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u92 (R u76 Z611 76) 92),Z1818,Z2537,Z3560⟩,⟨Z942,(R u37 Z1974 37),Z2771,Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4068 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2250,Z2999⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,(R u101 (R u65 Z1704 65) 101),Z2383,Z3321⟩,⟨(R Z723 u94 94),Z1865,Z2592,Z3644⟩,⟨(R (R Z1015 u28 28) u148 148),Z2029,(R Z2829 u56 56),Z3954⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1487 85),(R u37 Z2287 37),(R u57 Z3112 57)⟩,⟨Z477,Z1753,Z2409,Z3415⟩,⟨(R u15 Z786 15),(R u101 Z1894 101),Z2642,Z3747⟩,⟨(R u85 Z1073 85),(R u120 Z2056 120),(R u120 Z2906 120),Z3995⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R u30 Z1518 30),Z2339,Z3175⟩,⟨(R (R Z536 u12 12) u27 27),Z1785,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3498⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),(R u120 Z2674 120),Z3854⟩,⟨(R u21 Z1130 21),Z2124,(R (R u57 Z2929 57) u185 185),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4039 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1199,(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u15 Z317 15),Z4133,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u30 Z1609 30),Z2368,Z3259⟩,⟨Z651,Z1825,Z2551,Z3602⟩,⟨(R Z962 u27 27),(R u101 Z1987 101),(R u120 Z2791 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4072 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1305 30),(R u76 Z2256 76),(R u57 Z3010 57)⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,Z1726,Z2388,Z3327⟩,⟨(R u15 Z731 15),Z1869,Z2606,Z3661⟩,⟨(R u21 Z1050 21),(R u120 Z2043 120),(R u120 Z2839 120),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u30 Z1503 30),(R u101 Z2304 101),Z3129⟩,⟨(R Z481 u12 12),Z1758,Z2416,Z3425⟩,⟨Z793,(R u101 Z1901 101),Z2646,Z3773⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u57 Z2070 57),(R u120 Z2910 120),Z3999⟩⟩,⟨⟨⟨Z174,Z4113,Z174,Z174⟩,(R u30 Z1523 30),Z2343,(R Z3206 u94 94)⟩,⟨(R u76 Z547 76),Z1796,Z2475,Z3506⟩,⟨Z883,(R u101 Z1939 101),(R (R Z2697 u84 84) u124 124),Z3871⟩,⟨(R u21 Z1140 21),(R (R Z2140 u44 44) u170 170),(R u121 Z2933 121),(R Z4020 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4043 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1229 u84 84) u96 96),Z2207,(R u57 Z2953 57)⟩,⟨⟨Z359,Z4139,Z359,Z359⟩,Z1659,Z2372,Z3263⟩,⟨Z671,(R (R Z1843 u44 44) u164 164),(R Z2563 u178 178),Z3610⟩,⟨Z990,(R u101 Z1997 101),(R u120 Z2795 120),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4078 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 (R u91 Z1372 91) 92),(R u76 Z2264 76),(R u121 Z3037 121)⟩,⟨(R u1 Z415 1),Z1732,(R u15 Z2392 15),Z3353⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 Z1876 37),(R Z2616 u179 179),Z3668⟩,⟨(R u85 Z1060 85),(R u120 Z2047 120),Z2850,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u30 Z1510 30),(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨(R u76 Z496 76),Z1765,(R Z2432 u79 79),Z3471⟩,⟨(R u76 Z816 76),(R u37 Z1907 37),Z2651,Z3813⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u121 Z2093 121),(R u57 Z2921 57),Z4003⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4117,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u15 Z1556 15),Z2347,(R Z3210 u94 94)⟩,⟨(R u76 Z593 76),Z1800,Z2484,Z3522⟩,⟨Z898,(R u37 Z1959 37),(R u37 (R u21 Z2719 21) 37),(R Z3900 u84 84)⟩,⟨(R Z1154 u151 151),Z2164,(R u121 Z2937 121),(R Z4024 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4029 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1182,Z2169,(R u121 Z2942 121)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R u15 Z1569 15),Z2358,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u92 (R u76 Z607 76) 92),Z1813,(R u57 Z2490 57),Z3551⟩,⟨Z908,(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101),Z3908⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4065 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1256 u27 27),Z2220,(R u121 Z2978 121)⟩,⟨⟨(R Z376 u136 136),Z4146,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u101 (R u65 Z1692 65) 101),Z2379,Z3317⟩,⟨Z708,Z1851,Z2589,Z3639⟩,⟨(R (R Z1011 u28 28) u148 148),Z2016,Z2823,Z3951⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u30 (R u21 Z1456 21) 30),(R u37 Z2281 37),Z3105⟩,⟨Z466,Z1750,(R u15 Z2400 15),Z3388⟩,⟨(R u15 Z780 15),(R u101 Z1890 101),Z2630,Z3742⟩,⟨(R u85 Z1066 85),(R u120 Z2053 120),(R u120 Z2893 120),Z3992⟩⟩,⟨⟨⟨Z147,Z4104,Z147,Z147⟩,(R u30 Z1515 30),Z2333,Z3166⟩,⟨Z512,Z1774,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3493⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u60 Z2662 60),Z3823⟩,⟨(R u85 Z1112 85),(R u121 Z2109 121),(R u57 Z2926 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4036 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1193,(R (R Z2191 u44 44) u171 171),Z2946⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,(R u91 Z1597 91),Z2365,Z3247⟩,⟨(R u76 Z613 76),Z1819,Z2541,Z3598⟩,⟨Z943,(R Z1983 u167 167),(R Z2776 u56 56),Z3913⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4069 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1293 30),Z2251,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,Z1712,Z2385,Z3322⟩,⟨(R u15 Z727 15),Z1866,Z2593,Z3645⟩,⟨(R u21 Z1044 21),(R Z2034 u56 56),(R Z2830 u56 56),Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1493 85),(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨Z478,Z1754,Z2411,Z3417⟩,⟨(R u15 Z787 15),(R u101 Z1895 101),Z2643,Z3749⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2057 120),(R u120 Z2907 120),Z3996⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4108,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u30 Z1519 30),Z2340,(R u30 Z3178 30)⟩,⟨(R u91 (R u76 Z541 76) 91),Z1787,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z2676,Z3866⟩,⟨(R u21 Z1131 21),Z2126,(R u121 Z2930 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1206 u56 56),(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z323 u5 5),Z4134,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1614,Z2369,Z3260⟩,⟨Z654,Z1831,Z2553,Z3603⟩,⟨(R u91 Z980 91),(R u101 Z1988 101),(R u120 Z2792 120),Z3942⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4073 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1312 u28 28) u154 154),(R u76 Z2258 76),(R u57 Z3011 57)⟩,⟨⟨(R u1 Z408 1),Z4160,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1727,(R u15 Z2389 15),Z3328⟩,⟨(R u15 Z733 15),Z1870,Z2610,Z3663⟩,⟨(R u21 Z1053 21),Z2044,(R u120 Z2840 120),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u30 Z1504 30),(R u101 Z2307 101),(R u121 Z3132 121)⟩,⟨(R u76 Z486 76),Z1760,Z2420,Z3445⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z2647,Z3774⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R u120 Z2911 120),Z4000⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4114,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u30 Z1524 30),Z2344,(R Z3207 u94 94)⟩,⟨(R u91 (R u76 Z548 76) 91),Z1797,Z2476,Z3517⟩,⟨Z894,(R u101 Z1941 101),Z2700,Z3872⟩,⟨(R u21 Z1141 21),(R (R Z2141 u44 44) u170 170),(R u121 Z2934 121),(R Z4021 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4044 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,Z2214,(R u57 Z2954 57)⟩,⟨⟨Z363,Z4140,Z363,Z363⟩,(R u37 (R u1 Z1666 1) 37),Z2373,(R u120 Z3292 120)⟩,⟨(R u30 Z677 30),(R (R Z1844 u44 44) u164 164),(R Z2565 u178 178),Z3613⟩,⟨Z992,(R u101 Z1998 101),Z2796,Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z1393 91),(R u76 Z2267 76),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u1 Z420 1),Z1734,Z2394,Z3357⟩,⟨(R (R u15 Z746 15) u143 143),(R u37 Z1879 37),(R Z2618 u179 179),Z3670⟩,⟨(R u85 Z1061 85),Z2048,Z2858,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u30 Z1511 30),Z2325,(R u121 Z3144 121)⟩,⟨(R u76 Z498 76),Z1770,(R Z2434 u79 79),Z3475⟩,⟨Z818,(R u37 Z1908 37),(R u60 Z2655 60),Z3816⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),(R u57 Z2922 57),Z4004⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4118,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1557,Z2348,Z3211⟩,⟨(R u92 (R u76 Z597 76) 92),Z1801,Z2485,Z3524⟩,⟨Z899,(R u37 Z1960 37),(R u37 (R u21 Z2720 21) 37),(R Z3901 u90 90)⟩,⟨(R u85 Z1156 85),Z2165,(R u121 Z2938 121),(R Z4025 u84 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
