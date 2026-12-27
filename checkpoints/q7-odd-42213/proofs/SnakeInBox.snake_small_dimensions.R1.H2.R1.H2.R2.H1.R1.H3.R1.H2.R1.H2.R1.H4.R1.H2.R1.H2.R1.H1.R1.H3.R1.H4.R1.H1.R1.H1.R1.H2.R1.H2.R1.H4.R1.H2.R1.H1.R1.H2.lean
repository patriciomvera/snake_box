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
private def s2724502 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362001443) (lf 286725) (lf 286725)) (lf 11879686309) (lf 7315497029) (lf 2023669)) (node (node (lf 927828394321764486) (lf 15033983072) (lf 927828394321764486) (lf 927828394321764486)) (lf 103916265447589) (lf 1108007568553951430) (lf 9445881521099734106302)) (node (lf 10805829775) (lf 106115557073053) (lf 9371954918371161129118) (lf 3342661)) (node (lf 8412526040113556504708) (lf 7121298999747529801888) (lf 15638257833) (lf 3383707))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 7449862223) (lf 16980549861)) (node (node (lf 1499283) (lf 14362173526) (lf 1499283) (lf 1499283)) (lf 16577388711) (lf 68725987057755) (lf 3227907)) (node (lf 53330676293649) (lf 35738356211743) (lf 1153045214564843680) (lf 3178841)) (node (lf 8486322024707362447522) (lf 1459208065340948484) (lf 68726792429613) (lf 125353990062096))) (node (node (node (lf 1171591) (lf 13087703092) (lf 1171591) (lf 1171591)) (lf 26941055115281) (lf 123709085573265) (lf 8389615675)) (node (node (lf 1319049) (lf 139653412798566) (lf 1319049) (lf 1319049)) (lf 12685107355) (lf 16980353229) (lf 3375401)) (node (lf 123708011454609) (lf 140200686117047) (lf 130307766132933) (lf 3359079)) (node (lf 128104984289447) (lf 13893165191) (lf 17114718439) (lf 126454307012636))) (node (node (node (lf 11342520453) (lf 15772074038) (lf 11342520453) (lf 11342520453)) (lf 7084346957107568115856) (lf 1794259) (lf 141304224653533)) (node (lf 1286173) (lf 68723839311917) (lf 140202833862875) (lf 3408183)) (node (lf 55528088969221) (lf 1441187619047702576) (lf 9076870068535266394310) (lf 3375481)) (node (lf 1433773) (lf 127557309071496) (lf 17248919761) (lf 10604077086)))) (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 15906513101) (lf 2007219)) (node (node (lf 7674638256168252850316) (lf 15436636262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098979476296319140) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 14966579343) (lf 139100905971885) (lf 6510321697) (lf 3195211)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 1908905) (lf 3539327))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 14966972615) (lf 16443547829)) (node (node (lf 1761439) (lf 125359358771296) (lf 1761439) (lf 1761439)) (lf 12416639157) (lf 12839366271999406604316) (lf 3350935)) (node (lf 10805829777) (lf 69823350956063) (lf 15504023779) (lf 3440987)) (node (lf 26940786663461) (lf 1876165) (lf 15906676941) (lf 86871887822876))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 15101206733) (lf 17114833147)) (node (node (lf 12349341832) (lf 17047576702) (lf 12349341832) (lf 12349341832)) (lf 9224227824150620029082) (lf 1826911) (lf 3162411)) (node (lf 319523) (lf 140200551866551) (lf 9003074085041039229092) (lf 3178861)) (node (lf 128105521160357) (lf 127008023109831) (lf 17114718383) (lf 10603487262))) (node (node (node (lf 1384585) (lf 13087801408) (lf 1384585) (lf 1384585)) (lf 3557187603) (lf 16443482309) (lf 9445872513900345131196)) (node (lf 51131384602653) (lf 68723570810909) (lf 123710025162911) (lf 3522871)) (node (lf 99517413531813) (lf 1441187618913386528) (lf 9076870068535266164902) (lf 3473785)) (node (lf 1532079) (lf 1679555) (lf 1153052362330144976) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 876579) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 15906611405) (lf 2023603)) (node (node (lf 5570207763) (lf 1925315) (lf 5570207763) (lf 5570207763)) (lf 1396149973036711974) (lf 16846135515) (lf 17249067233)) (node (lf 35736342749213) (lf 9298023808194401697964) (lf 123710025113761) (lf 3342667)) (node (lf 100617059377319) (lf 581699) (lf 876643) (lf 10939924496))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 14966972559) (lf 17114783927)) (node (node (lf 12282224787) (lf 138553498501216) (lf 12282224787) (lf 12282224787)) (lf 106115288703145) (lf 16980353243) (lf 3383707)) (node (lf 10805813393) (lf 34638307647519) (lf 59930430971941) (lf 3408225)) (node (lf 10920940892388331929608) (lf 125907840311429) (lf 15906480301) (lf 98966515908636))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 11879702673) (lf 1712273) (lf 17114816699)) (node (lf 87421711769747) (lf 68723839311931) (lf 69825498701903) (lf 3326251)) (node (lf 1368227) (lf 140200551768223) (lf 9003074085041038983332) (lf 3244399)) (node (lf 8560118009301034123428) (lf 15637995657) (lf 9372022478413690945710) (lf 100066161770526))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 16376283332) (lf 9445872510601273245884)) (node (lf 846764701413228684) (lf 106115557187741) (lf 140202699612375) (lf 3440961)) (node (lf 125905424130181) (lf 106115691389105) (lf 57731273498665) (lf 3219847)) (node (lf 1053944579064430754) (lf 1794255) (lf 1153052362061512880) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 5436465223) (lf 1859795)) (node (node (lf 29139004465171) (lf 17047249022) (lf 29139004465171) (lf 29139004465171)) (lf 170428463505446) (lf 14698569883) (lf 17249050817)) (node (lf 53330676293663) (lf 35738356244535) (lf 1153045214564942032) (lf 3424599)) (node (lf 127005875314855) (lf 1630403) (lf 1925347) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 15101206735) (lf 3080296)) (node (node (lf 14429708423) (lf 138553766936676) (lf 14429708423) (lf 14429708423)) (lf 864792845495992488) (lf 15101304989) (lf 3277077)) (node (lf 123708011454621) (lf 106115691405471) (lf 107598382910851810972958756) (lf 3391845)) (node (lf 92919941079177) (lf 56630687883271) (lf 69826438291535) (lf 13087506460))) (node (node (node (lf 9731907717) (lf 117659958689846) (lf 9731907717) (lf 9731907717)) (lf 11879686289) (lf 5839151123) (lf 1711436586065690684)) (node (lf 981871590655615122) (lf 35738221977645) (lf 69825364418639) (lf 3424565)) (node (lf 29140078370853) (lf 9371806279240076607646) (lf 13208364209916567371814) (lf 3359091)) (node (lf 8560118009301034107016) (lf 127557309087940) (lf 16040927409) (lf 117658348077086))) (node (node (node (lf 25840603766799) (lf 139650862661696) (lf 25840603766799) (lf 25840603766799)) (lf 1387141674136125476) (lf 5839151175) (lf 1720444884831944766)) (node (lf 990895282853224588) (lf 139100906021021) (lf 122609976598687) (lf 3195205)) (node (lf 6641602578041397330052) (lf 106115557105825) (lf 15638257893) (lf 3441021)) (node (lf 7315267629) (lf 1053962173398220994) (lf 1007667) (lf 548899))))) (node (node (node (node (node (lf 286727) (lf 14362632278) (lf 286727) (lf 286727)) (lf 12685025453) (lf 7315628109) (lf 2056437)) (node (node (lf 927837191354310790) (lf 15301640259) (lf 927837191354310790) (lf 927837191354310790)) (lf 846777897163571364) (lf 794711) (lf 9445881521099733975230)) (node (lf 12819112095) (lf 139101174472877) (lf 9371950412022486253726) (lf 3162439)) (node (lf 1368103) (lf 9445602264933595545776) (lf 1908965) (lf 3408255))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 14027448519) (lf 2072821)) (node (node (lf 1761427) (lf 15772336214) (lf 1761427) (lf 1761427)) (lf 9076653869361651925158) (lf 68725718605853) (lf 3252619)) (node (lf 10805829789) (lf 69823350956087) (lf 1153045214430625952) (lf 3211609)) (node (lf 8486285992611741450374) (lf 1679557) (lf 13429720636300764741676) (lf 15771762704))) (node (node (node (lf 1368199) (lf 117659824472116) (lf 1368199) (lf 1368199)) (lf 35737416605713) (lf 15101206733) (lf 8523833435)) (node (node (lf 1515681) (lf 16912449643) (lf 1515681) (lf 1515681)) (lf 16845873339) (lf 14832738461) (lf 3408169)) (node (lf 8265006124671624773776) (lf 106115691307167) (lf 130307766132901) (lf 3424615)) (node (lf 101716705222821) (lf 15503909063) (lf 16040911055) (lf 15771861020))) (node (node (node (lf 11342585993) (lf 138550679928886) (lf 11342585993) (lf 11342585993)) (lf 1466419) (lf 1728659) (lf 141304224522429)) (node (lf 33537051025429) (lf 68723839311901) (lf 123710025195679) (lf 3424567)) (node (lf 55528894341157) (lf 1441187619047702560) (lf 9076870068535266394278) (lf 3408249)) (node (lf 1417379) (lf 647235) (lf 17248886993) (lf 15771877406)))) (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 14832738501) (lf 2056439)) (node (node (lf 7674638256168252850312) (lf 876611) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319574692) (lf 104576584825608357357961242) (lf 17249067261)) (node (lf 14966841503) (lf 139100905971869) (lf 12986944728738600452128) (lf 3244363)) (node (lf 56627600613383) (lf 9445602263833815416992) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 16040714439) (lf 2007221)) (node (node (lf 1499271) (lf 126458870415456) (lf 1499271) (lf 1499271)) (lf 106115288719529) (lf 15101305051) (lf 3449251)) (node (lf 12953329823) (lf 34638576148511) (lf 8634112179769926238370) (lf 3178845)) (node (lf 57727112241189) (lf 1613957) (lf 15906676909) (lf 10469269532))) (node (node (node (lf 22541129293831) (lf 12080472116) (lf 22541129293831) (lf 22541129293831)) (lf 97318524493969) (lf 123709085556881) (lf 16980599003)) (node (node (lf 17044376608787) (lf 139654889193596) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 69825498701915) (lf 3195179)) (node (lf 417827) (lf 140200551866527) (lf 8707908163813707907236) (lf 3309933)) (node (lf 128104447385737) (lf 8486466157489704943750) (lf 16040714415) (lf 10940039198))) (node (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 3959873587) (lf 134155184259268) (lf 9445872513900345000124)) (node (lf 88521223397517) (lf 68723570745373) (lf 140202833862863) (lf 3178813)) (node (lf 95119098552453) (lf 106115691421873) (lf 9076870067985174806694) (lf 3506553)) (node (lf 1925295) (lf 1794253) (lf 1153052362330144944) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 14832738445) (lf 2056419)) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (lf 1396149973036711974) (lf 14832853147) (lf 17249067201)) (node (lf 53328528793629) (lf 9298023808194401632412) (lf 141302345474257) (lf 3277139)) (node (lf 96218610196615) (lf 680003) (lf 1007723) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 16040714383) (lf 16577781975)) (node (node (lf 14429708435) (lf 139653010145376) (lf 14429708435) (lf 14429708435)) (lf 12953526453) (lf 14832853149) (lf 3178761)) (node (lf 12953329821) (lf 69823216672815) (lf 59930162274341) (lf 3490145)) (node (lf 10920940892388331913224) (lf 15369543813) (lf 139104127590605) (lf 100066027552796))) (node (node (node (lf 11342520455) (lf 105565330604086) (lf 11342520455) (lf 11342520455)) (lf 106114751766697) (lf 15101206673) (lf 2072701)) (node (lf 120407194837147) (lf 33539064504349) (lf 69825498701855) (lf 3178801)) (node (lf 1466531) (lf 7084410014100092207262) (lf 1892455) (lf 3285391)) (node (lf 8560081976655523119240) (lf 15638077637) (lf 16040960233) (lf 105563719991326))) (node (node (node (lf 918828892453732493) (lf 12885778496) (lf 918828892453732493) (lf 918828892453732493)) (lf 12148170899) (lf 134155184259268) (lf 2089087)) (node (lf 990879889489084556) (lf 139101174472891) (lf 122610245099679) (lf 3506497)) (node (lf 99517413499013) (lf 106115691323553) (lf 7047274537) (lf 3375485)) (node (lf 1417261) (lf 1925327) (lf 1153051262549885104) (lf 12215148598)))) (node (node (node (node (lf 873787397950718084) (lf 16912769148) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 7449747535) (lf 1859763)) (node (node (lf 29139004465157) (lf 123159664394326) (lf 29139004465157) (lf 29139004465157)) (lf 12819308727) (lf 16846119067) (lf 141304224555201)) (node (lf 35736342732817) (lf 35738356244511) (lf 1013431976714698912) (lf 3473751)) (node (lf 127004935774343) (lf 1728707) (lf 2056427) (lf 13087408144))) (node (node (node (lf 1122439) (lf 100067638165556) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 1712335) (lf 2056315)) (node (node (lf 14429905055) (lf 139653278580836) (lf 14429905055) (lf 14429905055)) (lf 8254906427) (lf 139103322218701) (lf 3490079)) (node (lf 12953329809) (lf 140200686117051) (lf 13134550210374361710628) (lf 3424613)) (node (lf 128104447402149) (lf 12027664488512300269574) (lf 69826438291503) (lf 117658213859356))) (node (node (node (lf 9731907717) (lf 123157516910646) (lf 9731907717) (lf 9731907717)) (lf 12953460905) (lf 6107586579) (lf 1711436586065559612)) (node (lf 981886983952629915) (lf 35738221977629) (lf 69825364418591) (lf 3473717)) (node (lf 55528357437477) (lf 1581121) (lf 13208337187768711561254) (lf 3391859)) (node (lf 385069) (lf 114362498449544) (lf 17248936145) (lf 123155906297886))) (node (node (node (lf 113810124972175) (lf 14362001475) (lf 113810124972175) (lf 113810124972175)) (lf 1387141674136125460) (lf 1540282755446358086) (lf 1720444884026638398)) (node (lf 1302559) (lf 106115557138605) (lf 140202699579551) (lf 3227973)) (node (lf 8412526040113757855906) (lf 141300197728417) (lf 128108608659625) (lf 3506557)) (node (lf 4094009381) (lf 1679437) (lf 811059) (lf 1597475))))) (node (node (node (node (node (lf 286739) (lf 15033172003) (lf 286739) (lf 286739)) (lf 11879686285) (lf 14027432133) (lf 2007267)) (node (node (lf 7674566190327676371080) (lf 15302418532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424759972) (lf 23086235734) (lf 9445881521099197104318)) (node (lf 14966595743) (lf 139101174472861) (lf 1843297) (lf 3211591)) (node (lf 30239724216359) (lf 9445602264933595545760) (lf 15638241449) (lf 3441023))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 14966989007) (lf 16980549813)) (node (node (lf 1302663) (lf 138552827412566) (lf 1302663) (lf 1302663)) (lf 106115288719541) (lf 68725987057693) (lf 3293443)) (node (lf 106113677910173) (lf 35738356146207) (lf 1859683) (lf 3227993)) (node (lf 8486322024707295297670) (lf 15369609413) (lf 13429788191944845393964) (lf 138548129792016))) (node (node (node (lf 1630343) (lf 123157382692916) (lf 1630343) (lf 1630343)) (lf 35737416572945) (lf 1712333) (lf 8523833403)) (node (node (lf 1515657) (lf 16913358972) (lf 1515657) (lf 1515657)) (lf 12819325083) (lf 16980353181) (lf 3457321)) (node (lf 1335331) (lf 140200686117039) (lf 128108474179749) (lf 3457383)) (node (lf 97318121808009) (lf 14430036103) (lf 16040911023) (lf 138548935098396))) (node (node (node (lf 1187977) (lf 139650191573046) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 14698602707) (lf 139104127525053)) (node (lf 33537319477269) (lf 33538661785629) (lf 123710025162959) (lf 3473719)) (node (lf 55528894275589) (lf 11806208975238779502624) (lf 8781695141208057757862) (lf 3424633)) (node (lf 1532077) (lf 12175328519692063703106) (lf 17248886961) (lf 138549069316126)))) (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 15906480325) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 1925187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098981675520925860) (lf 14967087323) (lf 141304359002337)) (node (lf 1318945) (lf 139100905906333) (lf 141302345490653) (lf 3260747)) (node (lf 56628540203047) (lf 1597507) (lf 893035) (lf 86871082516496))) (node (node (node (lf 13221568645) (lf 123156577386536) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 13893165199) (lf 17114783975)) (node (node (lf 1761415) (lf 15033262176) (lf 1761415) (lf 1761415)) (lf 12953526455) (lf 139103322218715) (lf 3514795)) (node (lf 15100813471) (lf 69823216705591) (lf 1876069) (lf 3318163)) (node (lf 10920940892388331929636) (lf 15369543813) (lf 16980484301) (lf 10940022812))) (node (node (node (lf 22541129293829) (lf 15772057652) (lf 22541129293829) (lf 22541129293829)) (lf 11879702697) (lf 1843409) (lf 16980598971)) (node (lf 32437673631771) (lf 35738222026805) (lf 69825498701911) (lf 3244331)) (node (lf 811043) (lf 140200551833775) (lf 9003056068993060733092) (lf 3162479)) (node (lf 101716705222793) (lf 15637995717) (lf 140203773452495) (lf 92369580261406))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 3691405331) (lf 14765670596) (lf 9445872513899808129212)) (node (lf 121506840682637) (lf 95507501207548606221221916) (lf 123710025097375) (lf 3375425)) (node (lf 99517145063557) (lf 106115691421857) (lf 1908841) (lf 3539321)) (node (lf 1532067) (lf 1925325) (lf 1071986469257216176) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 15906480269) (lf 2056403)) (node (node (lf 1466515) (lf 16913031292) (lf 1466515) (lf 1466515)) (lf 170428463505458) (lf 14967070931) (lf 141304358772929)) (node (lf 35736342749201) (lf 9298010295745849426076) (lf 123709890896033) (lf 3359063)) (node (lf 127005338443943) (lf 811075) (lf 1941739) (lf 98965710602256))) (node (node (node (lf 882795696314450053) (lf 15771959336) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040583343) (lf 8781650092566125265038) (lf 16577781943)) (node (node (lf 14429905043) (lf 126459138850916) (lf 14429905043) (lf 14429905043)) (lf 12416622761) (lf 15101305037) (lf 3211529)) (node (lf 15100813469) (lf 69823216672799) (lf 13134568226422340206660) (lf 3514795)) (node (lf 97318121824421) (lf 1630279) (lf 9298226494919463764140) (lf 105563585773596))) (node (node (node (lf 1122439) (lf 12214362166) (lf 1122439) (lf 1122439)) (lf 11879686313) (lf 1728595) (lf 68726792364093)) (node (lf 120407060603027) (lf 68723570860085) (lf 69825364451415) (lf 3375413)) (node (lf 1859747) (lf 9371810785588751548574) (lf 61029942616103) (lf 3342703)) (node (lf 8560118005452542083208) (lf 14027366537) (lf 17248936173) (lf 10603749406))) (node (node (node (lf 918828892453707908) (lf 15772155968) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550856883) (lf 16376365252) (lf 1720444884832075870)) (node (lf 990895282853224602) (lf 103916399665309) (lf 140202699612319) (lf 3522881)) (node (lf 125906229502117) (lf 141300197744817) (lf 7047258153) (lf 3391869)) (node (lf 3288703013) (lf 1794243) (lf 1007715) (lf 12885426211)))) (node (node (node (node (lf 1089541) (lf 17046683683) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 6375989319) (lf 1728691)) (node (node (lf 1243008891726479364) (lf 125358687682646) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12416639143) (lf 9224371956933029675162) (lf 17248821441)) (node (lf 53328528777233) (lf 69823350956091) (lf 1153045214564941984) (lf 3490135)) (node (lf 127005875364007) (lf 1859779) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 14027448465) (lf 8523849851)) (node (node (lf 14429905031) (lf 15772467302) (lf 14429905031) (lf 14429905031)) (lf 12819341499) (lf 123709890863261) (lf 3522847)) (node (lf 15100813457) (lf 106115691372719) (lf 13134568224772871192612) (lf 3457381)) (node (lf 101716705222823) (lf 14430101703) (lf 13503516619794991923246) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 125356540198966) (lf 11342520453) (lf 11342520453)) (lf 11879653521) (lf 12470404365078690807826) (lf 14020088513050138345532)) (node (lf 981886983818403986) (lf 68723839311925) (lf 69825364353055) (lf 3522869)) (node (lf 29139809902597) (lf 35738221944865) (lf 131407277777063) (lf 3539315)) (node (lf 385059) (lf 127556637982856) (lf 17248919785) (lf 125354929586206))) (node (node (node (lf 113811198828687) (lf 14362894422) (lf 113811198828687) (lf 113811198828687)) (lf 1387137825643986964) (lf 14967038151) (lf 14093884496544365527102)) (node (lf 10551960982613844549658) (lf 106115557138589) (lf 140202699514015) (lf 3260741)) (node (lf 8412490009117514285188) (lf 141300197695665) (lf 1908967) (lf 3539325)) (node (lf 7315234853) (lf 5436448837) (lf 679987) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033720928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 14832771277) (lf 2007251)) (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1098981675520925874) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 12819095695) (lf 103915996946589) (lf 6510338081) (lf 3162443)) (node (lf 30239321546759) (lf 9445602264933595480224) (lf 15638241449) (lf 3506559))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 16040730831) (lf 2007269)) (node (node (lf 1499295) (lf 139652339056726) (lf 1499295) (lf 1499295)) (lf 101717107974313) (lf 68725718491165) (lf 3326211)) (node (lf 123705863954589) (lf 69823350956079) (lf 6913040483) (lf 3391835)) (node (lf 1384489) (lf 13758931077) (lf 16980484325) (lf 139647641436176))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 11215908654132681342992) (lf 14027432081) (lf 8255135803)) (node (node (lf 12416458889) (lf 17046683755) (lf 12416458889) (lf 12416458889)) (lf 12550824091) (lf 9298167940976811278492) (lf 3522857)) (node (lf 303139) (lf 140200686117023) (lf 9003074085041039229124) (lf 3539303)) (node (lf 101716168319113) (lf 15503777927) (lf 17114718415) (lf 139648446742556))) (node (node (node (lf 11342585993) (lf 12885450816) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 14698569875) (lf 9445872513900345131228)) (node (lf 51129505521685) (lf 68723570810925) (lf 140202833862871) (lf 3506487)) (node (lf 88255274378863047984037892) (lf 1441187619047604256) (lf 9076843046387410583718) (lf 3449251)) (node (lf 1925293) (lf 1695949) (lf 15638077617) (lf 139648580960286)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 13758931085) (lf 2023635)) (node (node (lf 1204243) (lf 1597547) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 14832853203) (lf 141304359002305)) (node (lf 18144022470673) (lf 7084401006900703232156) (lf 123710025212065) (lf 3293515)) (node (lf 56628540137479) (lf 565315) (lf 909419) (lf 9663963152))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 16040845519) (lf 17114783959)) (node (node (lf 1761463) (lf 15772418144) (lf 1761463) (lf 1761463)) (lf 12416639145) (lf 123709890977949) (lf 3547567)) (node (lf 123708011454623) (lf 69823216705567) (lf 59930162520101) (lf 3375457)) (node (lf 10920940888539839889416) (lf 13758931077) (lf 16980484269) (lf 92369446043676))) (node (node (node (lf 1188959098322862084) (lf 138550545711156) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953460911) (lf 15101206673) (lf 17114816731)) (node (lf 50029859676187) (lf 35738222026781) (lf 53332690001951) (lf 3309867)) (node (lf 1351843) (lf 140200551833759) (lf 9003074083391570215076) (lf 3211631)) (node (lf 6789194545579406164104) (lf 13356277897) (lf 140203773452463) (lf 98966650126366))) (node (node (node (lf 918820095555379332) (lf 125357211287616) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282405043) (lf 16376365266) (lf 9335178535360133824700)) (node (lf 121508719763613) (lf 106115557187765) (lf 140202833862815) (lf 3408193)) (node (lf 125906229469349) (lf 141300197744829) (lf 7047274597) (lf 3187075)) (node (lf 1925307) (lf 1695939) (lf 1153052362329948336) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 1695823) (lf 2056371)) (node (node (lf 1728659) (lf 17046683715) (lf 1728659) (lf 1728659)) (lf 170427993702438) (lf 14967070875) (lf 17249050849)) (node (lf 53328528793617) (lf 1564735) (lf 141302345474209) (lf 3408215)) (node (lf 100616656707719) (lf 1614019) (lf 1958123) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 138549740404776) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 1712209) (lf 16577650871)) (node (node (lf 12282224775) (lf 15772450916) (lf 12282224775) (lf 12282224775)) (lf 12953526441) (lf 16980386013) (lf 3195157)) (node (lf 123705863938193) (lf 106115691405495) (lf 13134568226422340206628) (lf 3375461)) (node (lf 101716168335525) (lf 56630687948871) (lf 1957999) (lf 10469531676))) (node (node (node (lf 11342520455) (lf 13087719478) (lf 11342520455) (lf 11342520455)) (lf 12953460909) (lf 6107619411) (lf 1711436586065690716)) (node (lf 120409073885339) (lf 68723570860061) (lf 52232909938719) (lf 3391797)) (node (lf 1351717) (lf 9371810785588483047582) (lf 13208364209916567371846) (lf 3482023)) (node (lf 8560118009301034123400) (lf 15637979273) (lf 16040960209) (lf 13087522846))) (node (node (node (lf 17043571204103) (lf 138551351017536) (lf 17043571204103) (lf 17043571204103)) (lf 1482805) (lf 1761367) (lf 1720444884832075838)) (node (lf 990895282651873420) (lf 139100906021045) (lf 140202699579599) (lf 3547567)) (node (lf 125906229436549) (lf 106115557171377) (lf 15638257893) (lf 3416479)) (node (lf 4094042157) (lf 1925339) (lf 1007699) (lf 12886237248)))) (node (node (node (node (lf 1409359877) (lf 17046986878) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 7449731143) (lf 9224480056518695862450)) (node (node (lf 1302675) (lf 126458199326806) (lf 1302675) (lf 1302675)) (lf 16577405111) (lf 1810525) (lf 1157564759124213952)) (node (lf 53330676293661) (lf 35738356211759) (lf 9445746397716005126304) (lf 3539287)) (node (lf 6715398561535624495238) (lf 1613893) (lf 68726792429645) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 35737416605737) (lf 15101206735) (lf 8389615707)) (node (node (lf 963870386419810438) (lf 138553901154406) (lf 963870386419810438) (lf 963870386419810438)) (lf 12685107379) (lf 139103322218653) (lf 3227941)) (node (lf 15101075617) (lf 106115691372703) (lf 13134568226422339960868) (lf 3539301)) (node (lf 97318121824393) (lf 15503843527) (lf 13503584176538449985582) (lf 125354795368476))) (node (node (node (lf 1122437) (lf 126456051843126) (lf 1122437) (lf 1122437)) (lf 12953460881) (lf 1761491) (lf 1711436585126035516)) (node (lf 981886983952621714) (lf 35738221912093) (lf 123710025195735) (lf 3359031)) (node (lf 55528894308389) (lf 11806208975238779502624) (lf 128108608413863) (lf 3252619)) (node (lf 10994736881380318609442) (lf 127557309087880) (lf 15906709681) (lf 126454441230366))) (node (node (node (lf 783713206245908614) (lf 15033172035) (lf 783713206245908614) (lf 783713206245908614)) (lf 1387141674136010772) (lf 16577650887) (lf 9445881521099734106334)) (node (lf 10551960982613844549646) (lf 139101174472885) (lf 8265145767599913156766) (lf 3293509)) (node (lf 8412526037914533249156) (lf 141300197630113) (lf 15638257833) (lf 3359103)) (node (lf 7315365933) (lf 6241755205) (lf 1666398938913718322) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x444466c32106c5 0x2164241885a919f 0xa0c304828c91a3 0x182631e86788507) (w 0xd140f848d3866a 0x17dc33c433b8676 0x235e34a852291ab 0x1c239cc7770e71)) (q (w 0x180c33648d9881e 0xacc143466d8ce2 0x18bc27b84808ce3 0x1c563c0871491b7) (w 0x23762ad85fb052d 0x234a46fc7810dbd 0x1ddc3ba48e189a6 0x1542398c73111c7))) (q (q (w 0x19fa2a5c54b0c0a 0x11ba2a8c60f0c2a 0x239e23088e58c46 0x3cc07c82c101bd) (w 0x23ae2fc829491d3 0x1e1437388ed8cf2 0x1c6438e86ab0d5a 0x13b427183f88d57)) (q (w 0x11d4303846c8d5b 0x11d630a846e88db 0xa5238cc6230cce 0x192433348ef84ca) (w 0x1e043bf48f18c46 0x19e447ac77311e7 0x23de31e84db0cb6 0x23e604f80a50035)))) (q (q (q (w 0x180c47dc3ab08e1 0xd0c0f848fd8c2a 0x149c2ab43398672 0x1dfc3c087608687) (w 0x1924347866a91ff 0x240e3bb86ee9203 0x1f6a482c7710e11 0x1462483c13f0256)) (q (w 0x19243354909889a 0x18ac17f89009217 0x1dfc3c0872e921b 0x1ac43ac85fe8e5f) (w 0x243e34a851c8eb3 0x1b5236cc7670db1 0x244e149891191be 0x24561d485a70a8d))) (q (q (w 0x245e41282af10a5 0x245c15682b71045 0x1cce39a8732922f 0x11aa48cc9030dad) (w 0x1924334491b8746 0x247e315846e923b 0x1bb2490c3230cf1 0x1a3448549238f02)) (q (w 0x24962b788a89217 0x7c2493c8df0dd9 0x1844143492982d2 0x24b612981f09257) (w 0xe2a497c3a308d9 0x1b7c149493184b6 0x24d622685229267 0x19aa49bc26504f9))))) (q (q (q (q (w 0x1cb438749398c46 0x24ee0ef83e50d9e 0xe0a49ec273050d 0xf1400d493f84b6) (w 0x189417f866a9283 0x4ac1a383889287 0x77c35486d0928b 0x244e48989368da3)) (q (w 0x251e36b87770ec5 0x244a4a4c45f08dd 0x17ec29d491384ca 0xc2c312866a9297) (w 0x142c39788d2929b 0x20ac15a88428e5f 0x254626288e4929f 0x254e41082af1075))) (q (q (w 0x254c15a82a91045 0xf7420283de92a7 0x255e10081f092ab 0x11b236bc7770dad) (w 0x256e1d189598986 0x7c24aec30b050d 0x248c3bf43498692 0x20f2491c3670eff)) (q (w 0x25024afc845027e 0x4fc43549418732 0x96c0ec49619136 0x4d4099886c92c7) (w 0x4d409187da92cb 0x53c0a881d492cf 0x25ae3b3876492d3 0x25be31c896d8de2)))) (q (q (q (w 0x12dc28e497186ce 0x1e043a04973825a 0x25d632186788e83 0x77a4bbc64b0939) (w 0x127c29146cf8d9e 0x4b4277852092f3 0xaf4116835892f7 0x25fe249851c92fb)) (q (w 0x26062c0819b03ad 0x17a24c1c42b0ba1 0x102c1fc4985881a 0x14842918429091a) (w 0x119c06a849c930f 0x262e12d83889313 0x6a4c6c1330191 0x28c3ebc7cb0fae))) (q (q (w 0x1f624c7c0a9015a 0x263c401887d11f2 0x9bc312895c91f3 0x2ac050801a92bb) (w 0x162412d81d69323 0x22644c888649327 0x265649383629323 0x1de236cc6d90ef1)) (q (w 0x1b6432d49978ece 0x2666252865a8db3 0x3224cdc4910c3d 0x267e086899d8092) (w 0x11c24d0c49f0cb5 0x23d432c49a38766 0x233c493829091eb 0x142432d42918642)))))) (q (q (q (q (q (w 0x1e04376877306c6 0x18f419182930dbe 0x1b7e19083608a13 0xd8a3c0c3230525) (w 0x265414949a58dda 0x240c3ba49a78646 0x1c7a481c3630eeb 0x1c7e374847b0d5e)) (q (w 0x1df24d4c3a90a99 0xf824d5c65b0d5e 0x9e24d6c3a3088a 0x1b6617484a50db2) (w 0x24161f289050e9d 0xca41b349af8b7a 0x192433f49b18232 0x1e143b386e29367))) (q (q (w 0x26d633c82930dc7 0x1c366875f0d41 0x26e618481f0936f 0x26e24ddc49f08e5) (w 0x24a414449b985ee 0x5ce0b982889253 0x14da4dec26504f1 0x16cc2a349bf8bea)) (q (w 0x270613282928b67 0xbe617c830d03e1 0x1c72353c6a90d4d 0x16c1f046a98e6a) (w 0x270e0af81ac8e3b 0x26d24e2c3231369 0x26d631e84d3066a 0x196a4e3c3370709)))) (q (q (q (w 0x240c32d49c98ee6 0x273648c83629397 0x17ac21185b107f1 0x17a24e7c3990be2) (w 0x16d4103c5f1040e 0x6f40cf49d18bd2 0x19440f849d3844a 0x1dd63ba865893ab)) (q (w 0x1a8635186a1000d 0xe0a351c6b11265 0x16d2358c22d044a 0x24ce2f585f10812) (w 0x195a4ebc6d10ea9 0x1abc36349d98802 0x1ba635786e88d8f 0x1b724edc19503e1))) (q (q (w 0x26dc0ef46af8d5e 0x26de2ce86568dbb 0x14d2366c6cd03bd 0x1c2c1f249dd8bea) (w 0x277e17781f08e17 0x278618382f503e1 0x166c30b82c31251 0x13d4069849c8587)) (q (w 0x169c2a449298c9e 0x1b0e39c86c293c7 0xa2a4f2c209050d 0x17e433c49e784c6) (w 0x27ae228808a93d3 0x1a02362c7570d89 0x166c4ea49ed8682 0x193c27a868893ab))))) (q (q (q (q (w 0xb2613a82c893df 0x1a024f8c3210531 0x5444e949f38c92 0x27d6132829693a7) (w 0x1bd24fbc3b30a99 0x26544e049ab9356 0x27e62fc865a932b 0x22a4fdc0590109)) (q (w 0x131423749fd80c6 0x280606980f493ff 0x9e2501c3211381 0x1ac4fd49cd939a) (w 0x2816160831093f7 0x1ed2503c0690191 0xbec4ef4a0985d2 0x283610483129417))) (q (q (w 0x11b24fec25d13f9 0x284629a8a0f873e 0x19e2509c45f08e1 0x14da50ac4db0652) (w 0x10242f54a178bf6 0x5cc4ef4a198be2 0x93c1c44173850e 0x286e22685ee93bf)) (q (w 0x287606680cf1275 0x7c250fc7670f09 0x265c39d4a218b9e 0x289627284809447) (w 0x289e1c481390629 0x28a623284df0901 0x18dc1a084e70d05 0xbc418081f09457)))) (q (q (q (w 0x28b612b81f085e3 0x1be2517c2570715 0x82c07c46f98ee2 0x16e42dd893a9463) (w 0x28ce22683e08b73 0xa2251ac03302f9 0x234a51bc0c90056 0xcf41784a3989b6)) (q (w 0x271a51dc3890716 0x95c12781f105e2 0xbec51749c79476 0x28ee2218522945f) (w 0x14da39dc7670e75 0x16840ad865d1446 0x1d0e50f87428cbb 0x1f3a3b3c4c90a41))) (q (q (w 0x1ab6420884d0d5a 0xe141c582570671 0x1d163ab8744943f 0x1482511c43f0a41) (w 0xbac32e4a3d89d2 0x10fc272852085d7 0x137c257851c8cbb 0x89405581a2947f)) (q (w 0x322520c2a302a2 0x1e436e4a4380be 0x3fc06680cb00ee 0xa8a03bc10f01fa) (w 0x1e61a086810aba 0x229446584db0fc9 0x3363ab873c8197 0x283207fc49f08d9))))))) (q (q (q (q (q (q (w 0x15761448287057a 0x28b239ec2250711 0xe141c58337067a 0x1d964cb87648eaf) (w 0xd0415149978cb6 0x1a545154a0d8c62 0x28b62d386689457 0x159a4abc22712ad)) (q (w 0x9c44ab4a45807e 0xa361c58287051a 0x1a02523c02d0a99 0xcec4ef4a498c26) (w 0x181430d82849497 0x293e2e0867e949b 0x2946302861b0511 0x284a529c6330ad5))) (q (q (w 0x8ac3404a558c56 0x1a9e353800694af 0x159a52cc62d0ac5 0x296e29485770c66) (w 0xa8c2e485c10345 0x23da52ec6310d02 0xd341a44a5f8652 0x29860f483128693)) (q (w 0x298e31481770511 0x1562532c2310545 0xf1c1ef4a678a4e 0x27964f2828894d3) (w 0x29ae0058009017d 0x1e1e3c386a908f5 0x1bd2536c5170191 0x1e241b286f58dee)))) (q (q (q (w 0x29be293855a86cb 0x1a02538c63d0cb5 0xea40be4a7393aa 0xf7a53ac28908e2) (w 0xe2253bc44d0afa 0xa8a53cc12f0672 0x12dc2374a7b8086 0x7c419e89de94fb)) (q (w 0x7c253fc30305e6 0xc52540c30305e6 0x1a02541c1e103d2 0x14a42b04a858c2e) (w 0x2a260168470950f 0x182235ec6f70d79 0xf1c53b46f791ea 0x2a2e31e8a1491eb))) (q (q (w 0x2a3643182e30f65 0x1a1c34185c913a9 0xa5418b8682951f 0xa22548c5f90c76) (w 0x18742d785a7146a 0x12dc237846d0e32 0x2a2c1948922946b 0x7c41a586829247)) (q (w 0x16543344a9393aa 0xe14143828d0c2e 0x182c343428d85fe 0x9cc05f46858d0a) (w 0x136c304468784de 0xbc105817c952b 0x236601888d8952f 0x68254bc14f152d))))) (q (q (q (q (w 0x165c2e841a182a2 0xf2e1cc83ca8ba3 0x67a295c39d0a55 0x5440d2419f82a2) (w 0x68e0a881a2834b 0x5f22dac5950b69 0x53c0bc417d829e 0x5fe0a7817e82f3)) (q (w 0x5ea0c0c14f0301 0x165c4c1417b829e 0x255e0a789569307 0x168a2d2c58d0b49) (w 0xe4c22e45a38b1a 0xeee1c883ba88bb 0xe822dfc58f0b7d 0x163c2de43a1871e))) (q (q (w 0x59e0a381668b7b 0x260254cc2b31319 0x207c4c8498180ae 0x26a631389a89323) (w 0x27da098c13113f5 0x18ac23849f78c4e 0x261e1cb898693f7 0xb0a4e7c1e7139d)) (q (w 0x340b942c38c06 0x1e6318807882e7 0x1a2dcc58f0b71 0x1b240ef40078d4a) (w 0x77e36581de8d4b 0xf92364c70707c9 0x1c341f246cb8e12 0x1c2638783e48e0f)))) (q (q (q (w 0x11721f2c71107c9 0x1c9c245445d8e26 0x122e394848a8e1b 0x17fa387c75b0bfd) (w 0x1ddc38645ff8eba 0x1c3e3bb870e8e1b 0x1c0a35dc7350d75 0x1dbc3a647038ede)) (q (w 0x1a963b786a48e23 0x1ada364c76f0d91 0x1dc40ef46b78ee2 0x1b2e3b886ca83bf) (w 0x1bea35fc75f0d7d 0x1d7c39246fb8ebe 0x1bf63a986fc8e27 0x1bfa383c7530e0d))) (q (q (w 0x1cb400346ff8e5a 0x1c263968708800f 0x6a392c8910035 0xe6c00d43ef87de) (w 0xe5e1cb801a8737 0x6a393c7fb0035 0xe3400d4729911e 0xe661cc801a871b)) (q (w 0x6a1cec39d0035 0xfd400d43e987d2 0x1cb6414801a87eb 0x6a39ac8850035) (w 0x225400d474d90d2 0x1d6e44c801a8ea7 0x6a3aec87d0035 0x222400d475f90ae)))))) (q (q (q (q (q (w 0x1dc6440801a8edf 0x6a3bbc8410035 0x1ee400d479b8f36 0x6600c83f88037) (w 0xfe23dcc7ff07f1 0x541fc400f801e 0xfe640b87b8802b 0x14aa392c8170e49)) (q (w 0x514393452b82aa 0x1ca640a87288e4f 0xe721c6c7fd0719 0x1fac396439d82aa) (w 0x1cd640587348e5b 0x1d4a3a6c7f70e99 0x207c3ad47539036 0x1d76401875c8eb7))) (q (q (w 0x1dba3afc7f30ebd 0x201c3b8476f901e 0x1dde3f787768ee3 0x6a3c8c7910f35) (w 0x3c1cd401b8f5a 0x15442e3879b802a 0x2843a647b988c6 0x56436e47fb8156)) (q (w 0xcac0c380990046 0xa5c13d82790662 0x1abc374826511de 0x197c2ce854e8dbb) (w 0x11b4238849f0c32 0x25bc1b447ff8c4e 0x2106493835e9053 0x14fa42bc32111de)))) (q (q (q (w 0x252c13c453f82be 0x13ac3cd486982be 0x11842ca85ad0f72 0x12dc237871908c6) (w 0xca44b8479b8c46 0x21f602a88f48f73 0x220623183ab0735 0x188c25b846f08da)) (q (w 0xb6c16e87c4910b 0x160c1d483e09113 0x21a2448c44d111f 0xf82434c6d70e72) (w 0x22562c1844d075a 0x226605580a1072d 0x22424a5c3210529 0x18d42b3497180d2))) (q (q (w 0x1ba414a4a9b8332 0xcd451c8789153b 0x16ac1894a9f84ca 0xa0c144854904e2) (w 0x16140b7862914a2 0x138427580149543 0x2a96108866a9547 0x26040ea82010301)) (q (w 0x23ba4c0c19b0b02 0xc4c1434aa7866a 0x2aa630b865113ca 0x99431c894704f5) (w 0x5bc13982889557 0x2abe1cf8470955b 0x20a2558c96d06c5 0x2ac431c4ab385b6))))) (q (q (q (q (w 0xf7a55ac3291563 0x2ae62268ab78b12 0x2aee2bf85c10bd5 0x2af6194832110c9) (w 0xf7255fc96f119d 0x28405588990732 0x2b0e0b682889583 0x1ec2554c6031551)) (q (w 0x1462562c2dd05c6 0xe5a563c4eb087e 0x11b448f8ac988c6 0x215e16d88569597) (w 0x2b3605580a10e59 0x2b3e05580a10eed 0x2752568c2db119d 0x1a042b185ab032a))) (q (q (w 0x14a431685c11576 0x6642b14ad38b0a 0xd141c44ad58b82 0x2b661cf847295af) (w 0x3e256dc5b70ced 0x195a56ec283152e 0x1ce447185370bea 0x2b860ab853a95bf)) (q (w 0xa32571c6490d05 0x9c4143428d8c4a 0x25d6265897495cb 0x6b2573c18914cd) (w 0x15aa574c149028e 0x1b143b44aeb8786 0x2bbe326866a95db 0x156a578c40f00e9)))) (q (q (q (w 0x134c33d4af38312 0x18944ff4af5866a 0x2bde1de88da93ff 0x1d3248dc4c11235) (w 0x2be600780150032 0x1d6a57dc187052d 0x2bf6464800f002a 0x2bfe035805b0119)) (q (w 0x19e2580c347070d 0x14dc404432f865e 0x230a581c147029a 0x2c162c685930cb2) (w 0x196a176c6eb05d9 0xb5e16b86eb8c82 0x23ea583c3ab07c1 0x87433b4b098c56))) (q (q (w 0x1a3c48e4b0b8436 0x2c063498b00961b 0x91e12386a50da5 0x1202369c32d0525) (w 0x1b4a587c6330786 0x1a9c38046d384d6 0xe3c0128b118742 0x9bc15282869627)) (q (w 0x2c5e34589b2962b 0x156a58cc34f15c5 0x86c1494b1b8bf6 0x5240a381ae8437) (w 0x1bae16886ea963b 0x86610e821914cd 0x2c52066c0cd0ed1 0x17c258ac62505fe)))))))) (q (q (q (q (q (q (q (w 0x149c29a4b1f8b82 0xc7432286789643 0x2c962fd85349647 0x17b2593c5c10d09) (w 0xf0c2b04b2988a2 0x2cb62e0857d1657 0x14da597c45f08e5 0x7dc32c4b318a4a)) (q (w 0xc741b141f78b42 0x27764ee86589667 0x7da59ac033072d 0x6ba0fbc5a1137e) (w 0x5439a49bf8046 0x1a2259bc00f0032 0x1a2c3354b398b82 0x2cf63128b3b8c92))) (q (q (w 0x2cd2576caed0365 0x21d457c4b35829e 0x2cfe31d868895f3 0x2d06238840b098d) (w 0x1da25a1c5c71365 0x16bc48e4b458e8a 0x2d263128309168f 0x16f25a5c0190731)) (q (w 0xcec3404b4d8eaa 0x15f42e08562969f 0x2cce1688b3296a3 0x2d4e2e2819d0ac5) (w 0x1d725aac68b1691 0x228c00c800f002a 0x2d66309868896af 0x18ac13989e514e9)))) (q (q (q (w 0x1bd41b14a759612 0xa542fc892096b7 0x2a3a5aec8df11e6 0x29ca5afc6930676) (w 0x1a4c12b824f0676 0x14ec36181ae94e7 0x19e2361c5270312 0x10ec21a4b6191e6)) (q (w 0x2b9c20f855a96c7 0x2d960c485270ae2 0x29cc2be85c11431 0x2c3a5b3c6930b82) (w 0xf0c1ef4b6988be 0x19f25b6c57d16d7 0x240c538467d8b6e 0x2dbe32686689207))) (q (q (w 0x7c44dc85af0cd1 0x2dce00a8b3496e3 0xa4c3a3c6e90e8d 0x129417189ca96eb) (w 0x1dd63ba83629397 0x132e26884cb0e11 0x13462e183bf0ad1 0x2bf2351c6a30d81)) (q (w 0x7c257ec8c90032 0xa125bbc257049e 0xcea5bcc153029e 0x185c1444b499692) (w 0xef41e28b4a96f7 0x1bb446f82949697 0x2dfe22f8b0896fb 0x2d721d3c3a707c1))))) (q (q (q (q (w 0x16c1ef4b5d8646 0x8c40cf4b8188a2 0xf7a5c1c5670ac2 0x14aa5c2c05108a2) (w 0xb41ec452b8b32 0xf342384b8787be 0x18f433a4b8988be 0x2e362e389d09717)) (q (w 0x2e3e2d684c111e1 0x2e462e483510d01 0x11ba5c9c61d0515 0x275c2df4b958c1e) (w 0x8641b349d7831a 0xe601c83ba972f 0x2e6618f818d0525 0x155a5cdc18f052d))) (q (q (w 0x22220cc41b0832 0x1202014c08b0052 0x15f42b0408989e2 0x2cb25cec5c10837) (w 0x15fc56a4b2d8c5e 0x2e7e16e865895ab 0x5f25d0c09301bd 0x13b45114ba38752)) (q (w 0x2e9e3878782974b 0xd561aa81e906ad 0xcea1abc4290795 0x27ca5d4c695145e) (w 0x2943964bab8c62 0x1a5c3334bad813e 0x8342d3817c975f 0x12dc2364bb18cd2)))) (q (q (q (w 0x18842d386669767 0x29fe53f8756976b 0x29ca5dbc6910a39 0x3725dcc62d0b82) (w 0xb2c4d04bbb8582 0x291601e8a449343 0x1cb2398c7310a15 0x167429a4bbd8146)) (q (w 0x2f0634789f2977f 0x3225e1c69914fd 0x1541cd4bc580b2 0x28bc19d8384978f) (w 0x2f2e34c88249793 0x2f36019854502f9 0x2e8a5e7c03b0191 0x27940be4ba38756))) (q (q (w 0x18ac1434bd18512 0x2f56294854897a7 0x11b2532c23514c9 0x2a145064bd79746) (w 0x68a542c19d0b9e 0x13144804bd98086 0xea42354bdb860a 0x2f7e5eb828897bb)) (q (w 0x17ca5f0c4b70cd9 0x1d0c33b4be3889a 0x2f9622685208e87 0x2f9e0a4814b0525) (w 0x1d82498c2b11261 0x1740644be991be 0xa1c1398b3497d7 0x136c3c34bed8506)))))) (q (q (q (q (q (w 0x1e1e1c983911516 0xe325f7c5c90d09 0x2fce1d58bf18126 0x2fde2498bf588da) (w 0x11ba5fcc3ab08d9 0x33429a4bfb8c02 0x2ffe24988e697fb 0x11ba5fecbfd0c71)) (q (w 0x2252600c4930932 0x1d644d2489580be 0x1a4444b863d0646 0xe4c28d8519021a) (w 0x269616e8265072a 0x2ce2601c48310f5 0xefc2b04b398c5a 0x301e31685cd180b))) (q (q (w 0x220c604c5750a75 0xad40ab8177104e 0x37416382870516 0x302e1ca838f071a) (w 0x3a527c62d149d 0xe3406c83ab12b2 0x2a457b8093111a 0x1d644e4495988be)) (q (w 0xe541c9826505ba 0x20fc5848bf09393 0x225c22f863d1392 0x256624f886712b2) (w 0x224c3118bf308e1 0x21ec5fa845f12b2 0x2fdc42a887f0906 0x4d409680d892b3)))) (q (q (q (w 0x2fce21f851a97e3 0x1a12606c6331655 0x30462e38c0f89d6 0x36406d8019058a) (w 0x64007838c81b7 0x101c609c43f058b 0x12e406d4c15911a 0x2234348897b096a)) (q (w 0x24c5dd8c0a81b7 0x20fc3bc862b0e76 0x18f417189c90cb6 0x12dc25c88930f6e) (w 0x305406d8897093e 0x219c5fb895917ea 0x188451640db90aa 0xb0417e80dc8e77))) (q (q (w 0x336066853a92b3 0x2fb44e4c61d13f5 0x18ac4ac8a2d850e 0x3624acc0930566) (w 0xe325ddc1330256 0x36c0498bbb1486 0x57c6044c0b97ee 0x2e0a604c395071e)) (q (w 0x220c31983c30a52 0x15b42b98575110e 0x1d8c31c4c15904e 0x306631e870f182f) (w 0x306e31383a908e1 0x1ce460b4c1d88be 0x220c604cc09183f 0x256441f8c15183a))))) (q (q (q (q (w 0x302c15b882717ee 0x8340bc4c1581b6 0x26a42a3805f1843 0x14a431383a91122) (w 0x15cc2ba88871106 0x1ffa611c8270ada 0x220c0ab8c258752 0x1abc471886904f2)) (q (w 0x308c31c876d0ec6 0x12e444987b705d2 0xe3c241887f096e 0x21ec413883f04ca) (w 0x21545fb8959182a 0x36e06d8c0b056e 0x25661ca839115e5 0x304a06dc0db17e9))) (q (q (w 0x5b41c64bf58892 0x2fde143828304e6 0x302e1e1844d170d 0x1a12609c3c307b9) (w 0x19ba60ac5c709fa 0x18e2611c623098a 0x14a44d440cd819a 0x30a63118a7c984f)) (q (w 0x102e237840b08e1 0xd8a5a0cb4108dd 0x9141b34c2b96fa 0x30be2db8556985b) (w 0x24825fac88d17e9 0x1c7c47749218c7a 0x139c3ea887b0642 0x13241c9839109de)))) (q (q (q (w 0x30ce02284809863 0x30d6190811906cd 0x5235dc6bb0dcd 0x49c28e4c37884a) (w 0x30ee1d485469873 0xa1a61ec26504f5 0x27ec236861d0cc6 0x310616d827a987f)) (q (w 0x117c48dc6231235 0x193424d80dc9887 0x311622f89508937 0x311e60180ad01b5) (w 0x19ac1608bff01b9 0x1a5c31184b70936 0x311c43f80db0022 0x14742068c3681bb))) (q (q (w 0x185434b86670a46 0x188c600846f1766 0x12fc06d888d026a 0x376623887f01ba) (w 0x155a24dc6150cd5 0xa525ffc639168a 0x146a07ec0fd0d76 0x1f5409686bb889a)) (q (w 0x124c24b88930f0e 0x124c24b8bb68f0f 0x233c493894a976f 0x4d43ea87b7124f) (w 0xb745db8c01825a 0x225c48f883f04ca 0x124c24c88930f0e 0x74a24cc0ad10f6))))))) (q (q (q (q (q (q (w 0x18e40ab82390ada 0x1bb43b0827906c2 0xae437088df0dae 0x9dc13282dd11de) (w 0xa2a3c3c32106b6 0xad425c862b17ae 0xb1c1608787107e 0x1f5406c80df03ca)) (q (w 0x1540648043014a 0x1264008889317e2 0x36c623887f01ba 0x12e423740df90aa) (w 0x126624b897e858f 0x235c28e84431545 0x1a5424c80d90972 0x1f5441f8a9f112e))) (q (q (w 0x2b405282b310f6 0x4fc008888d0192 0x224c06f886700aa 0x36c623887f01ba) (w 0xea423640db90aa 0x37e22f8bdc81bb 0x247a221c01517e9 0x1d8431c449988be)) (q (w 0x256446bc7410f0f 0x1624443882712ff 0x29242b14bb78afa 0x17c41308225044e) (w 0x1a4431685c1040e 0x1e6412287b9112e 0x4fc09e87d510ce 0x2926413810d025a)))) (q (q (q (w 0x225c3b088f31241 0x1a4431c88671126 0x148c264869d0d2e 0x25fc4438a490a36) (w 0x220448f497f904e 0x2b2a440c7fd10fa 0x6925f8c3ab008a 0x2fd60ec81d5049a)) (q (w 0x1a41f08bf107bd 0x21543fe8bb712fe 0x22041f0497f889a 0x15d4443882700d2) (w 0x11344bf856d0ade 0x11ba440c0dd1106 0x54162497f88c6 0x2dbe2d38b6e858b))) (q (q (w 0x101c21f888d0885 0x197423d887a8887 0x2ede26483930722 0x1482162c88d0589) (w 0x2ede22182c5176e 0x1674443857d0bd1 0x1ce43a2853512b2 0xb1438b871b085e)) (q (w 0x15d41ca838f176e 0x1c5e25584430a42 0x1a7442a8881096a 0x15f4524471b827e) (w 0x145446b8959110e 0x256644188270aea 0x196c17184b90f6d 0x225c3b1863d11c6))))) (q (q (q (q (w 0x1a5c34886391126 0x15d424f89590e2e 0x219c25a8883104e 0x220442a88270e36) (w 0xad406447179106 0x1a455c471b80d2 0x240e191890292b3 0x1edc2e382e3112e)) (q (w 0x12d444989d1058a 0x223425b84ab0972 0x15c5fb4a49893e 0x10ac1588a0b1572) (w 0x274416288670b96 0x18ac25584b51492 0x22343fe8589096e 0x1c6c28b8515021a))) (q (q (w 0x145642a88810e2e 0x306c231805f0735 0x22441d483d9007e 0x14542c1844d0ffa) (w 0x1c5e2318c1a8a2b 0xd82440c4ed0a35 0x188c5ed4a498646 0x2f6e2c48826976f)) (q (w 0x2fc621284270d09 0x209a5fbc3bf07b1 0x15bc2b9888312e2 0x209a4b8c3bf110e) (w 0xea4441857500d2 0xb144b883d907be 0x25c62b684b50956 0x30661ca83931831)))) (q (q (q (w 0x219a61bc70f0dc1 0x25ec09f87d5157e 0x225c34884eb0a42 0x1edc17489711832) (w 0x12e425a8893058a 0x25c613284b70956 0x110e4b884ab0885 0x30024b8c06907bd)) (q (w 0x4fc3db886705b6 0x146c41f8265026a 0x300641f84430872 0x21ec38fc71f154d) (w 0x13ac27287d5112e 0xe4460084c909da 0x1c7a600c83f0726 0xb1238fc3930722))) (q (q (w 0x20fc22184e3125e 0x311e42a85151802 0x1a54624c13f1475 0x30c42708867058a) (w 0x311c3ea871f112e 0x1454600883f0886 0x234a38fc4c910aa 0xe541c9863d174e)) (q (w 0x2e9c6148892974f 0x13a427387d5112e 0x132438f887b08be 0x215428a883f04ca) (w 0x11ac30a86668e3f 0x101631184050812 0x1026162846112ed 0x118424e860308dd)))))) (q (q (q (q (q (w 0x146434e88668fab 0x1f541628449134a 0x20fc2218c010e3e 0xb1606d88550a2a) (w 0x224c2048443125d 0x36c600871f058a 0x215428a883f0886 0x18cc1e1856881b7)) (q (w 0x10260968502858b 0x30ca221c3230529 0x1184237451588ca 0x1f5616e82788e3f) (w 0xf6244bc43b0be1 0x10ec2c189a58752 0xefc1ef4ba7877a 0x30c608f83629803))) (q (q (w 0x311e05680a30719 0x117c2388c4b8756 0x188c626c48310f6 0x21fa627c0db10fe) (w 0x275a626c0db189a 0x1904537855702c6 0x1ce438787410a76 0x18e460c87630ec2)) (q (w 0xe4c1f183910ade 0xe541c7888b0ff2 0x304a1f1c85504ca 0x17c1f188870afa) (w 0x18ac234883f188e 0x117c60d8c4d1106 0x36c43f848310f6 0x2bda1f1cc4f1126)))) (q (q (q (w 0x312c236446988be 0x36c43f8c0307c6 0xf8e311894881b7 0x151a42ac0af01b5) (w 0x30842a348878c32 0x153630386190a9a 0x17c02a87170719 0x120c448887e871b)) (q (w 0xe3642a887b071a 0x752445c43907c1 0x1a2c33349498332 0x275e31086490b4e) (w 0x2156241885510f5 0x1134601c06907c1 0xe344418575104e 0x209a60cc85510fe))) (q (q (w 0xe3444180691812 0x215443f8a331813 0x9145ed4c219832 0x219c3cc87b71566) (w 0x43409f813d026a 0x215443f8c090192 0x305a3cccc210ada 0x209c16e857510d2)) (q (w 0x1e6415682af10ce 0xe3444180db071e 0x1ede2b68c188f33 0x11aa433c2db1569) (w 0x22125edc4b70c46 0x21fc06d87fd0156 0x1e663cc889310aa 0x33242ac62b0511))))) (q (q (q (q (w 0xaa43db885502ae 0x220c3cc883f04de 0x36c1ca838f071a 0xe360198898819b) (w 0x22621c7c2451565 0x33406d87fd0756 0x9bc3148288819b 0x1ede273867e8f33)) (q (w 0x752441c4eb1685 0xd8a449c58100c2 0x16c1ed4b4385ba 0xf9c21f8b8c9813) (w 0x267c1b44b8d8d22 0x267e36386f50362 0xa160b782710509 0x75a496c2491259))) (q (q (w 0xa8a60bc195049a 0xfc1e54c198c6a 0x30861ec83e10856 0x15a2623c62d0ac1) (w 0x5e2625c5c10c5a 0x8940ea4c4d8066 0x4643c64c4f83b2 0xd245d54c518242)) (q (w 0x84415e81f09757 0x37a629c66b0cce 0x119404440df8c4e 0xba44cc40898c5e) (w 0x196a62ac63d1333 0x2bec0b34c5785ce 0x1b3c36680070d7e 0x9e40fe865e82cf)))) (q (q (q (w 0x1afe47186d705ce 0x1f560a3814b0fa9 0x201262cc16f1011 0x2bc4004c5b8d2e) (w 0x2ad43fa4c5d8906 0x1f2451b810d027e 0x2ac05380a10e4e 0x18ac14382cb0ada)) (q (w 0x317440282a904de 0x318602a872698bf 0x151642a854513f5 0xa8a631c62b1585) (w 0xa244f281bb0692 0x18c41378813028a 0x317c40e8c65854e 0x4445584c678c56))) (q (q (w 0xd2453d4c6985c6 0x9bc409814513ca 0x11c253dc62b0c62 0x118c14489e5179a) (w 0x20741378a7b0e4e 0xaa4633862b18be 0x2994349868094f7 0x27941a4863102e6)) (q (w 0x204c0a2826f0c56 0xe8437c86b482e7 0x6bc29d859f009e 0x1b1c39c8adf048a) (w 0x18e43b68763133e 0x23f424f81730fea 0xc000814908da 0x1fa42b6814d028e))))))))) (q (q (q (q (q (q (q (q (w 0xeac62f881d18ca 0x202431582870596 0x29ec13782a914c6 0x16fc38886b282e7) (w 0x156c122841f009e 0x51451a404f8ab2 0x206434b86b38c4a 0x69c62e880502e6)) (q (w 0x2d142ac41738552 0x16243f446b58c72 0x284393417382e6 0x9bc63186f98156) (w 0x4441b14711854e 0x2ba402781ae933f 0x29ee22685ec809f 0x26da52dc3c314b5))) (q (q (w 0x1c5c39349b7893e 0x114c09e808a979b 0x17c445800e98bb 0x27ec23180ab0e4e) (w 0x2f7c5d184ab096a 0xaa4315885513ca 0x2bc4008483100a 0x1c440b9826f1026)) (q (w 0x1c46007872682e7 0xa32445caa30032 0xa36159869b027e 0x18e262fc61d0511) (w 0x162451a4be997d2 0x316251ac625028a 0xe7c2ce88550a72 0x29f45d987190c3a)))) (q (q (q (w 0xa5c3708739096e 0x5340a3814b0292 0x1acc0b987f10c4a 0x1ace4dc8bec8a73) (w 0x1a460b887d07c2 0x5142b7880d089a 0x14e451a86251026 0x169c528854898b3)) (q (w 0x3164404816f0c4a 0x17143594c59946a 0x21f42d385e90a8e 0x2034404844d0a52) (w 0x31643f485730aea 0x204c0a28a350a72 0x25ca29cc6970c4a 0x27c440e87c909de))) (q (q (w 0x52436088df0f02 0x6439346b38296 0x12344b9c00f002a 0x148429184310826) (w 0x4f42298c5d011a 0x12411c82450f1e 0x204c3598b1d15d2 0x2dbc0f844138d2e)) (q (w 0x17a414081750b8a 0x113429485a70a92 0x15cc2ba880d1012 0x1fd434b84130ada) (w 0x14e415a82b30fd2 0x5cc3f88813028a 0x18b44f942818c4a 0x15cc02744138b82))))) (q (q (q (q (w 0x51c00180010292 0x1db436381dd029a 0x1c9a001c7610e82 0x13e5bf80ad0146) (w 0x14e640284831002 0x1ace0a581490f01 0x117251ac5291655 0xa0429c445d8e0e)) (q (w 0x1c1e46f82968503 0xe22388c0150e21 0xb8c1484b1d827e 0x4b409a87c90f56) (w 0x52c0a482b5140e 0x5cc3f882811032 0x2f32148c483100a 0x2034404887d112a))) (q (q (w 0x201431c85730aea 0x2cae14887e90906 0x13bc3488b271019 0x207418b87c90006) (w 0x1ba43598be713e2 0xa443f48b2b0eda 0x20140b987f10292 0x18f44e240038906)) (q (w 0x52426484e7103a 0x1fc414088190296 0xa46001880102e6 0x934359c0ad0349) (w 0x5bc03481d503b2 0x15bc3f48809056a 0x20040b9856d0ae6 0xa5a4e2c80d0006)))) (q (q (q (w 0x18e43b68b2b8dd2 0x1fc40a58149138a 0x2a440049c582e6 0xad45614bcd8006) (w 0x187430c8b830e4e 0x120405680a30c0e 0xc40089c50c66 0x18e42b685390522)) (q (w 0xc845f388df0ec2 0x5cc3f88bcd0f92 0x117c25c891e82e7 0x27141e181728523) (w 0x281a001c0031002 0x120c4028173827e 0x200400187f50562 0x118c53a4539809e))) (q (q (w 0x4fc5218727138b 0x120c402887d0566 0xc3fa81450a72 0xa12027c04f1002) (w 0xa16158862905de 0x2ab45288a470e4d 0x7440ec803d0c52 0x514142892d0b0a)) (q (w 0xc3fa82b11026 0x290c630428582de 0x20144e2813f0192 0x51460e88010906) (w 0xacc14280030fea 0x282a001c0030fea 0xa165e48a2f1496 0x2024158c56f0c71)))))) (q (q (q (q (q (w 0x14e6027880d0006 0x18f431f89050b7d 0x167c40887f903ba 0x20643b187391606) (w 0x156c2ac841f0502 0x53429c87610e82 0x203400188090ade 0x27ea0eec149009e)) (q (w 0xe7c0ee870f08aa 0x14e43b187390a76 0x203400188090ade 0x5340a3814b009e) (w 0x14dc2cf83a08007 0x5340a380010a76 0x77615b8a06809f 0x1bf402785750fd2))) (q (q (w 0x4cc13e809d0d72 0xb7417487f50f56 0x51c00280010296 0x1b5c39c80030fda) (w 0x52c60d880904f2 0x1b5c00187ed028e 0x161a0898a8003 0x53438784550001)) (q (w 0x1f543f6404f8296 0x5439342818006 0x130c25989728a73 0x10ec29e8a0f1026) (w 0x170455d85f10b3a 0x306c404856f101a 0x1a4c2b6814d028e 0x1eac31e881d04b6)))) (q (q (q (w 0x51c0a5827905d2 0xa043fa80030fda 0x1ae62e38896829b 0x26a42d481710a71) (w 0x1704406856f1012 0x186440985f10be6 0x15b435c846308c2 0x14e422287108a73)) (q (w 0x204c12d86930d72 0x53423184610ada 0x18f440e82810fea 0x16ac3498b4e829b) (w 0x189c1d485290a8e 0x2034404862d0b82 0xa043fa85730aea 0x204c0a2814d0fd2))) (q (q (w 0x15b431e881d0c76 0x14e614b87f0829b 0x18e43b686e9055a 0x1ce40a6814b0292) (w 0x1b5c02782810fea 0x281c57487e88dfb 0x1fc41a083810472 0x20740a48133052e)) (q (w 0xb2c14087f50c7a 0x1b1c37482e90f56 0x51c13c86390eda 0x53400187ed0296) (w 0x13e02786d70e72 0x53602e816b03b1 0x2012027c6fd009d 0x5e444a82818906))))) (q (q (q (q (w 0xea44d485470b56 0x203440485290c4e 0xc3f485730aea 0x1be429c41798ada) (w 0x1a422683e10756 0x15b40a5814902f2 0x13c24188050dc2 0x13e02787630c72)) (q (w 0x101427684e312e5 0x204c25b85230a3a 0xe062e48a8082f3 0x10160a58149052d) (w 0x13c40c848318b5 0x12dc24d8a7c8df3 0x1be4140849b8c46 0x1b8436b82790596))) (q (q (w 0x20640a3814b080a 0x101600187ed009e 0x126a37cc4250a45 0xab453f46fd8596) (w 0x1c464098145027e 0x222a3d5c32906c5 0x10bc2d684e11026 0x8441a48bab15c6)) (q (w 0x514318890b11e2 0x51625b86231026 0x1e3a0bcc12d02f1 0x43408a8523089e) (w 0x20740bc87c90f56 0x1bbc38887f5028a 0x12dc37e82790dae 0x51c0a58483100a)))) (q (q (q (w 0xc3f6804f1032 0x2062001c4050fe2 0xa04001804f0d2e 0x52405785388007) (w 0x13e00188010296 0x17ac2f984270ba1 0x1b143b48638828b 0x52622f88fa828f)) (q (w 0x28c39380031002 0xc4008623015a 0x4f422985208297 0xa0622f8c2882f3) (w 0x13a0a5c14b1031 0x200422f80010dc2 0x104a000c14b0006 0x1a4456340038d16))) (q (q (w 0x52e2b78a6e809f 0x2b52202c56f14cd 0x189c5ee44138c5a 0x1c463108b6e8a73) (w 0x239a393c57f182d 0x44442b47698962 0x1f263248aa88f1f 0x2e323eac0171389)) (q (w 0x1a443cd47e987e6 0x1fb600489808f37 0x2d9a3f8c11f1395 0x180449547f58c5a) (w 0xa1634982848ff3 0x2a12400c6931691 0x18ac61f48058c6a 0x20363128b709013))))))) (q (q (q (q (q (q (w 0x7da361c5710d85 0x27945ef41f783ea 0x159430685689023 0x15a62b88ae68acb) (w 0x1fd202bc0570fd9 0x18ac5c447ed87da 0xd361a688048feb 0x22d2402c62b1021)) (q (w 0x14ea408c5730aea 0x2dca409c52702be 0x11d44a648198032 0x2caa40ec623098a) (w 0x222e0c4885784ca 0x86411186a30359 0x8662b481890ae2 0x62413287070d81))) (q (q (w 0x8420083a08d47 0x222c39f853b0a6e 0x1b3c37f86a3035e 0x86429381890ae2) (w 0x15a42c7815f04ca 0x116c2ff42198002 0x1bec1d0445b8c8e 0x191e20085ff8e16)) (q (w 0x864323845b1621 0x14ec29b840103f2 0xa3c06d888b0e7e 0x6b42b4858f16ca) (w 0x15c42ad81af006e 0xde00085270312 0x9f222dc7510b7d 0x1a344d9464782ca)))) (q (q (q (w 0x1b063188b188d47 0x187a37dc8b7166d 0x19b244bc6490c62 0x148a184c5af0612) (w 0x1a7422684b90272 0x14c0cb81d49217 0x24ae2be83dc832f 0x253605680a30eb5)) (q (w 0xa5a4b9c5751071 0x18ac5e8498184da 0x271609f80c89317 0xacc631861d1611) (w 0xe5c26384729397 0x229a523c3e907ea 0x1f9a267c4d3099e 0x133626787d9099a))) (q (q (w 0x73a267c6931165 0x27c3b84a4b8326 0xcd447b4a6f814a 0xde40e280c891ef) (w 0x71403481d6838b 0x8c449941c58566 0x292c0f84a7583e2 0x291c1fb8053125a)) (q (w 0x54c30e82731682 0xbec17f82ef05fa 0xacc31582830512 0xe6c5234a4b9396) (w 0x2d041fb8a74948f 0xbbc1bd8a4708c6 0x53c4e5862b05fe 0x6ec0da816902de))))) (q (q (q (q (w 0x6e402180c91532 0x1a1a0dac2b31496 0x6d41438bed14aa 0x6e4064812b0086) (w 0x6d652582b30c56 0x11c41cb80531325 0x18ac143861d04e6 0x292c0a789cb0566)) (q (w 0x72c4c941bb836a 0x292c0da81bb038a 0x4743d441b58566 0x45c3c541bb8f1a) (w 0x288208bc1bb0226 0x6ee316856b0b2e 0x71613282dd0a11 0xd820e5c6f90a39))) (q (q (w 0x1426191826516fa 0x234c37cc8ff0c71 0x18cc1e18a2891a7 0x272e19a829891ff) (w 0x1aaa510c3ab1811 0x136449d4a29957a 0xd82523c00109aa 0x1a343604a4b8dea)) (q (w 0x181430c847294eb 0x1de000807694fb 0x16e250ec0011439 0x436e45b98002) (w 0x1a9e00086a68dbb 0x1a350c0010d41 0x436740078002 0x1b4600086d08d9f)))) (q (q (q (w 0x1a92366c0010d99 0x40ef46a58002 0x24ee000893a83bf 0x2c4a123c001048d) (w 0x40b34a7f8002 0x59e24684fe8003 0x169c2d780330301 0x16242f681d907c2)) (q (w 0x2a6662287c0950b 0x2d72554c3ab07b9 0xf8c4684aad89a6 0x217a56ac2af158f) (w 0x2db4573c85d0ade 0xabc468845f1836 0x2b5424f850b086e 0xabc4314ae98a0a))) (q (q (w 0x17b433085f09607 0x127c0e6850b086e 0x14145818ad515d2 0x2b020e6c56d0b6e) (w 0x25a4330c3e10756 0x9740a14ad580d2 0x31145038069150a 0x141421b8ad511a2)) (q (w 0x2b02542c56d0b6e 0x2b1c034896917f2 0x1414542850b093e 0x2bc4524a858ada) (w 0x2ab40e68a8510c6 0x9dc1ad86390906 0x134c304867b01f6 0x1ccc378896b0dda)))))) (q (q (q (q (q (w 0x46419483630de6 0x1bce2468500839b 0x20ac542c0af1045 0x227a556c483155a) (w 0x2bc563c89d184e 0x234460e885c95ab 0x2ba42b68ad495d3 0x15cc0d589c10a0a)) (q (w 0x57c0ab86390906 0x28d62bc8a348357 0x2ab256ac5831351 0x1bb446f83290356) (w 0x1b5c13c86f112d6 0x4640e683630dde 0x6ae19484d313d2 0x1c2a0e6c0070d9d))) (q (q (w 0x1a843a8470b8e26 0x57c41547138b7a 0x2d6c3c44751913a 0x46419481ab155b) (w 0x14dc20085a48357 0x16960af85271026 0x6400780150ee1 0x1a9c1f24ae9915e)) (q (w 0x9f60af827c9607 0xf6a1c0c3811781 0x167c49d4b11880e 0xac0e84b138c7e) (w 0x5444ed4b1983ae 0x1b2439584a893b7 0x1b261598a428953 0x1cae0f081e9061d)))) (q (q (q (w 0x298a595c21d0b79 0x84c0394a638552 0x15d412d88348427 0x165c22685e8966f) (w 0x15e461d4b498b2a 0x2d3e2cc85950c4e 0x2d6e31c8a9d0ed9 0x2bc4308b6784ca)) (q (w 0x2ba418b848316ae 0x2dbe1fb83ed07e6 0x16542cd86230cd1 0x2dbc2be8b4896e3) (w 0x96c626437586ea 0x2dbe31385490a8e 0xdd42b68b37116e 0x9dc2cc859503ce))) (q (q (w 0x16540f38b6e86eb 0x2cdc45b856d0b32 0x2dbe54a87e2966f 0x28b25b9c5770ac5) (w 0x1582516c62b179e 0x16642cb8563008e 0xdac1b98a2c96fb 0xdd44268b8986e2)) (q (w 0xdcc1b88bce86eb 0x1b144ce81b0971b 0x21840c489c10dca 0x96c41a85730142) (w 0xc5c11c8b8d0e4a 0xdd445e837306e2 0x1c921bacb89109a 0xdd24cec0a10156))))) (q (q (q (q (w 0xdc61b883731486 0x151a1bac1891381 0x16642ca83a90c4e 0x265e4cb86389713) (w 0x21825c6c5831711 0x2f060c181890546 0x23c25c6cb8d116d 0x1b7439f4bc9896e)) (q (w 0xacc42682e91026 0x11c41cf83d70192 0x24d43e184b7118a 0x1f8c5a4890b027e) (w 0x218424188af09de 0x183c31786311146 0x162c34086850c02 0xdc441a8571111a))) (q (q (w 0x1a4c5c6859b0b2e 0x2bc46988608dbb 0x2dc43f188c509a6 0x23241bf83790256) (w 0x2f36051872486ff 0xdfc064805f00aa 0x21840c489ca86ff 0x2f4605480af0fc6)) (q (w 0xdfa5eec1890361 0x1b745c688350ae2 0xfb41f983f716ae 0x18dc1378bc086ff) (w 0x1b745ee88608dbb 0x6cc0d8815f109a 0x1244e241b38ae2 0x1b740a381b28dbb)))) (q (q (q (w 0xdc411c837f115e 0xfdc5ab88350ae2 0x6ce5c683ed07e6 0x57c1bfc1470359) (w 0x218442683ed8312 0x8e40d982ad0566 0x6ce41a8b8d0ae2 0xa8a36ec571028d)) (q (w 0x2f3c3924bc197b2 0x22bc09f87d50d92 0x262a5ecc1b30906 0x17c4e24bdf9612) (w 0x120c457899d17cf 0x6241bf41b38366 0x21340af81b310c2 0x2e342b8823917b2))) (q (q (w 0xab443041b3906a 0x57c36e81ad0312 0x6cc41a85710472 0xacc426437f971a) (w 0x187a0d9c1b306fe 0x16642cd845f0c6e 0x6d21bfc62b04de 0x96c0d9417382e6)) (q (w 0x2e3631686808367 0x2d3232bc63d0cad 0x308c3e14b4d8da2 0x31342a34bd9918a) (w 0x27c1cc4c098a92 0x205c1598a43182f 0xf440644c278256 0x22bc5f38c1687a3)))))))) (q (q (q (q (q (q (q (w 0x2a440b88a30906 0x12e45fc83989877 0x9e417487c3013e 0x57c31c876d0d5e) (w 0x2cdc5f088b7118a 0x228c24188af169e 0x20d443082650786 0xdf41bb82b7055a)) (q (w 0x205c613884d1876 0x309e0d988bd0b2a 0x21844648a9f1189 0xddc1568b8d17c2) (w 0x16542cb859b06fa 0xdc60d988bd06e2 0x4fc1e8869d1691 0xacc1b8884c87a3))) (q (q (w 0x228c61387e307a2 0xdc424188ae86e3 0x6cc45e83c31146 0xdc60d988bd078e) (w 0x15424188f5115d 0x15921e8c1b3117a 0x324034819f0afa 0x18d424188af027e)) (q (w 0x22f41b881eb0b2e 0x165c20d83d10366 0xdc40d988bd0b32 0x180430782c687a3) (w 0x60c174856b0f86 0x1abc0af81ad04f2 0x2d3c3b688b70d8e 0x120c59b88af0c72)))) (q (q (q (w 0x20d44308265118a 0xadc156884d16e2 0xf44159837d06ee 0x22f411c85990b2e) (w 0x67a163c3710366 0x70405783778086 0x228c319856b0ac2 0x16640f58597058e)) (q (w 0x6ce1b881b3117a 0x43409689230fc5 0x1a4446288c90192 0x120c4578b490d2e) (w 0xb1e0d988750472 0x6f416383c31145 0x15f42b08563037e 0xb1a0dec5990b2e))) (q (q (w 0xf0c4518065053a 0x15840de8261033e 0x79c2be856316fa 0x6cc2cc81eb0b2e) (w 0xd84165828a837b 0x1db45d182b90dea 0x19431c83e1058e 0x20d41308575089e)) (q (w 0x180411c81eb03ce 0x18b446483230c22 0x6cc43a863510c2 0x22dc2be8483115e) (w 0x6f431988a3169e 0xdc616e8508853b 0x1a5c15a88c5109a 0x21d411c8b49058e))))) (q (q (q (q (w 0x1a424188af0366 0x18d4430862d1192 0x18cc451829d0afa 0x4643f141bd837a) (w 0xaa44c5429d86ce 0x188c33342c784de 0xa4a1bec5950b36 0x1d8437488f313d2)) (q (w 0xb745ec43d18eda 0x16542cd82cb05b6 0x142602283ca8837 0x1a2259bc0ad1799) (w 0xc8c3f188c909f6 0x165c2cd83170642 0x7ec0ff8536969f 0x2df631788c883f7))) (q (q (w 0x21d411c8b4f1492 0xc8c5be4bcd8366 0x142455c4b4f969e 0x2cdc4518483115e) (w 0x1a415a81d502da 0x322284c1bd07e6 0x2aa43924b7d8386 0x1f8c052809f0796)) (q (w 0x75415788610642 0x43437a836116fa 0x15bc31c88290eda 0x1a420d8b89116e) (w 0x6f445e823907e6 0x6cc43a8509109a 0x2f66057886096fb 0x21d411c8361179a)))) (q (q (q (w 0x2e2445b4bcd8366 0x1bd45e64c278ade 0x106c61386390eda 0x142442681bd117a) (w 0x14265be81b310ea 0x165c2cd862f0f6d 0x246648c83608f6f 0x2df602e816d03a9)) (q (w 0xf7a1f6c57107d9 0x2c6c3c04bcd80ca 0x1d043b686e90312 0xc8c14c4b1b8ec2) (w 0x30ee3b686e90312 0x31362b98c3f8c72 0x2e0405a8b85072d 0xeac3924b8187b2))) (q (q (w 0x2d4392871d078a 0x218440b8b81078a 0x79c1308453189a 0x142441a88af03d6) (w 0x6cc43a81bd117a 0x16c1e583de8e3b 0x16e0de83f30012 0x6f41f983cb1799)) (q (w 0x204c163884c902f 0x28cc1cf8b89116e 0x1c7402d881700a2 0x1d8c39c8c4d10c2) (w 0x98445784530c72 0x20d42b981eb03ce 0x21d40de88bd0a12 0x120c45140518366)))))) (q (q (q (q (q (w 0x218238ec05100b7 0x20d42b98b1b0176 0x142443a81bd117a 0x2f3205dc71d0366) (w 0x26c43f180bb076a 0x114431c876d0dea 0x7ac0f382610472 0x22f428488350ae6)) (q (w 0x1440d98875037a 0xc5c1a7829c80a3 0x2ee0d988750472 0xfcc05380af09fd) (w 0x1a442f4429d87ee 0xfde2ca859708a6 0x6cc43a8b4f0531 0xa74344471d80b6))) (q (q (w 0xa7643086310176 0x1bd42cb859b0e3a 0x15cc31c876d0dd2 0x22bc0de88bd106a) (w 0x98402888c907ee 0x6cc0f581e70a12 0x205c0c4829c902f 0x15cc31c876d0dea)) (q (w 0x6f445e85970b36 0x23241fb88af106a 0x6cc284826100a2 0x16a028c1eb03ce) (w 0x62438e429d8c5e 0xa7434080bb10c2 0x18e43b686f50dd2 0x6f445e85970b36)))) (q (q (q (w 0x14205dc0510ada 0x2ee05d88350b12 0x2ea14ec2e30f85 0x1a2205dc0510bca) (w 0xc5c3f183f789de 0x1c762f280508a13 0x13bc43083210fc5 0xc5c34086850c62)) (q (w 0x292a40bc5970b36 0x18e43e1876d05c6 0x4f446289350972 0x7ac0f382611792) (w 0x205c2b682390b2a 0x1624525c1b310ea 0x2ec457871d00a2 0x1c761e886388177))) (q (q (w 0x20d4264818907a1 0x17942f3825d0a42 0x43408a88af0f46 0x1db437a83671362) (w 0x6f445e80510472 0x21d405d88c90646 0x1442b686390366 0x2e0605487e29637)) (q (w 0x265a58dcbd91636 0x1f0c462863d05c6 0x148c24f84b9096e 0x15b424188af027a) (w 0x9842f285e7132f 0x21d402881eb03ce 0x228c05d88c90366 0x14602885891636))))) (q (q (q (q (w 0x2ee02180af0349 0x17944cb80bd1145 0x79c1308451170a 0x11c0d081b310ea) (w 0x1440de81eb0346 0x117c5848b368343 0x1440f580ba8367 0x11c1e540bb837a)) (q (w 0x228c24188af1572 0x6840df81bd07e6 0x1eda0d0c0bb00a2 0x70452541bd8d22) (w 0x120c45786911692 0x232402880bb1146 0x1b443aa40518342 0x18f432c40bb8b7e))) (q (q (w 0x79c51383828343 0x3fa0dfc05103de 0x57c13c40ff873e 0x166c31889ec8383) (w 0x99c13c43f38b2e 0x1ede35287488eab 0x62e0c583b90295 0x265e36681870d41)) (q (w 0xdf21fbc34f07ed 0x166c1fb437d896e 0xfca1fbc6310b2e 0x1be430443f38d2a) (w 0xc9c18e86ce93db 0x1e8c08d8362944f 0x231434b837c9497 0x2a2c05387e29573)))) (q (q (q (w 0x2c6e31c876111e6 0x228a5a4c8751572 0x2d265a48b85815e 0x6140c3801d0e25) (w 0xa5414c872504da 0x223461d809f014a 0x19dc210876d0dd2 0x248451c87e30c7a)) (q (w 0xc8c31c876111e6 0x2ae443a8b4910c2 0x1740b681ce9713 0x29414c87250306) (w 0x2e2441a82b5013e 0x1ba40288a390fc6 0x2d2443083230eda 0x18e43b088f310ea))) (q (q (w 0x2a44514b899572 0x61c3894bc99712 0xa54136888d17a2 0x7419182990442) (w 0x61e05680a30e4a 0x61c41a82b517d5 0x1ba405680a30e4a 0x19dc49084210eda)) (q (w 0x21d45a488610646 0x18e43b088f30c7a 0x61e5c488a31572 0x43409a829d0f55) (w 0x21d45e487e3030e 0x2ae431c876d0dea 0xc5c19f8b6e830f 0x165c34e8a1a853b))))))) (q (q (q (q (q (q (w 0x61e0c380510b2a 0x11b2389cab9115d 0x2c6c3894ab9805a 0x12a258dcb8510ea) (w 0xd8c210848701ce 0xc8c4908aab0cee 0x29c42018b1b10c2 0x1c4c31e82dd0cb2)) (q (w 0x1d8437a88e311e6 0x21d431c876d0ec6 0x61c426888d0b16 0x1a6c1be458b915e) (w 0xa7434e81be8d37 0x231431c876111e6 0x2e1415681870d36 0x57c06e88b6837f))) (q (q (w 0x174392429d893e 0xadc5e780c9013e 0x196c13c829d106a 0x1db4357863d027e) (w 0x99431c876311c6 0x1a6c4628a9f0fc6 0x6fc4308187109a 0xc40528724853b)) (q (w 0x11b407a80f901a2 0xba43e180d18972 0x2a7c3f1829d0596 0x213434d88c5027e) (w 0xa760df8861030e 0x2a414a83350fc5 0x99414e88a30d37 0x1db437481bf10c2)))) (q (q (q (w 0x61c426858b0c72 0x1a341be4187915e 0x28dc09a8312837f 0x79c4ce862b050e) (w 0x9bc15481bf03de 0xdf617188ce853b 0x4b409a87e30f86 0x1c4e2be85628b17)) (q (w 0xa62446c5990b2e 0x22f40c489f10a12 0x14262cb859b111a 0x1f0c14b82e313f1) (w 0x22f424f84b90312 0x1424307862d08de 0x7ac41a862b06ee 0x1d8c471876d0dd2))) (q (q (w 0x21d40df88c50c72 0x61c464829d10c2 0x21842c5871b115e 0x18e43b686f5053a) (w 0x232445781bf118a 0x17aa14ec875030e 0x16542cb898b0a8a 0x25c159817300a2)) (q (w 0x2f3c05f868714d6 0xacc1f98695128a 0x22bc028829d027e 0x25e23b81871192) (w 0x1e8c34884530bdd 0x1442ca8597048a 0xfce3488816853b 0x1bd416e829d06c2))))) (q (q (q (q (w 0x267214ec6390eda 0x1426157813517d6 0x1f0c08883f306c5 0x1bd414e88350a12) (w 0x231416e86390eda 0x21d41fb87e3037e 0x205c525429d909a 0x1f0c34885ef08a6)) (q (w 0x162c4a587e301a2 0x18e43b686f50dd2 0x6fc462831105ba 0x21d414e886104ca) (w 0x16540f7859703ce 0x61c46488af00a2 0x286a04bc097109a 0x1a5402885950b2e))) (q (q (w 0x61c46488af012e 0x25c0de88a2812f 0x25e45781871192 0x1442ca859714f5) (w 0x25e04b856d115e 0x7640e7857f0349 0xd840d489c081a3 0x87c1118558830f)) (q (w 0x6f624180968353 0x4645c041bf970a 0x18e43b686f506c6 0x21d40df8861169e) (w 0x7be0de88a3012e 0x1a2445e847d0ad5 0xa5c46481890c5e 0x165c2cd83770d36)))) (q (q (q (w 0x218441a859903d6 0x6f40d988a283d7 0x57c60e88b68367 0x18e43b686af04f2) (w 0x21840d9884d04ca 0x20d40de88a3037e 0x25c28281b4853b 0x73a1bbc1ef053a)) (q (w 0xa5c392818300ba 0x55c02880ad0146 0x1db437486af04f2 0x6fc43082650c72) (w 0xa7415b81bd1146 0x1461bb884d03de 0x62445e863315d5 0x6fe2cc85970306))) (q (q (w 0x18ac1498ba313cd 0x20d40f381bf14aa 0x1ba41bf8861169e 0xb2c0de88a30eda) (w 0x6fe31c884d00a2 0x228c141816d166d 0xad402882cb037a 0x21d420d884d037e)) (q (w 0x1a645b841bf80a2 0xa5418b81ea839f 0x9945f480af10c2 0x6f445180af10c2) (w 0x23120f3c1b3109a 0x4cc3e182e9039e 0x28c392805d0192 0x21340f382b7015a)))))) (q (q (q (q (q (w 0x14416581bf0366 0x30b2028c1bd1146 0x16c04b41b38242 0x15b461388bd181a) (w 0x1462cb859900a2 0x16fa02dc4ef14e9 0x196204bc14b083e 0x6244f841bd8b42)) (q (w 0x6f617081bc837f 0xf620e7c6971269 0xf620f3c57d089a 0x1543a941eb8afa) (w 0xacc17e8adc83df 0xdde154895c853b 0x26fa14ec1330539 0xaa4431401f803e))) (q (q (w 0xfce2be8c4a86ff 0xfde096813d0f19 0xe12197c645065d 0x14a4623433f867e) (w 0x24d220dc5770b82 0x1fdc1a4441f826a 0x1d52284c0510682 0xaec3ac454585aa)) (q (w 0xacc14142bb8526 0x107e25f841e8ad7 0x21b225fc12d0f51 0xa8a2c5c6970d32) (w 0x21b22cac15302a2 0x1d622cbc68f0d1a 0x17045b9459984ce 0x1a0a2cdc62d0a52)))) (q (q (q (w 0x2832322c6310682 0x1a5c459469b855a 0x2ac3a947258d16 0x1e8e2bb85468eab) (w 0xacc09f8ba90709 0x14a43d147c380a2 0xcee028833a8f47 0x261a0f8c05103e1)) (q (w 0x14419c47e380a2 0x205e02889328673 0x278217cc05105f1 0x144505483580a2) (w 0xbc602882f0909b 0x287a430c05113a1 0x1444ab487580a2 0xd260288348911b))) (q (q (w 0x29e23abc0510ead 0x14454048a380a2 0x22de02889b8915f 0x3a45ec0511525) (w 0x14400a400f80a2 0x660288018802b 0x29ca462c0511545 0x14440648c980a2)) (q (w 0x24ce0288b5e901b 0x2dda4abc0511751 0x144142495d80a2 0x20060288800850b) (w 0x2f0a4c3c0511771 0x1444e3499d80a2 0x26fe0288b4a9373 0x2eaa4e3c05118a5))))) (q (q (q (q (w 0x14449649d180a2 0x20660288818925b 0xe024edc05113b5 0x9ac15d405180a2) (w 0x207c2cd880e8577 0x1d4a1c0c1511016 0x27865e7859b813e 0x279e099813f0f79)) (q (w 0xa1a505c00f0eed 0xc7c3674a0d8552 0x1a6e34d875e9437 0x1d7a176c6a505d9) (w 0x1d4a50fc00f0032 0x1a444bd4a4b8032 0x6400a876e92f7 0x16245194a73801e))) (q (q (w 0x545054a7580d2 0x94c19d4a798032 0x69253dc3850716 0x7640e88abb00a6) (w 0x4c0a8869a9503 0x1a6e00b8153001a 0x14263188509151d 0x2a3e00780190e59)) (q (w 0x2fba45ecb911179 0x2a8e45b8a9386a2 0x2d5445e8611050e 0x14da45ec6250c92) (w 0xb7432f4add8a4e 0x2c6e2fc827895d7 0x218259bc1210f4d 0x545254b498b82)))) (q (q (q (w 0xb643674a4b801e 0xb8c3d74b4b859a 0x2d7e09a8a06969f 0x22f258dcb1b0cb5) (w 0x149c29d48bd8d16 0x259c25f87bc96df 0x2dc603180c8897f 0x2cf25b9c58917c5)) (q (w 0x1cb2551c68b1546 0x9540f84b7780be 0x16240e98b81849a 0x4fc09a87b4970b) (w 0x2e462c483dc9713 0x10a45d4c42b0cfd 0x10bc27f4bab8796 0x6a5dccae313e6))) (q (q (w 0x2f0e0078019002a 0x2ba2386c63f0e19 0x17c25e4c4f509fa 0x218a5e6c44d0b12) (w 0x162435c47558eaa 0xb640b1827897a3 0x170412a85ea97b3 0x545474beb8afe)) (q (w 0x287e00a8a1e951f 0x14da606c33703e1 0x30845e64c278b3a 0x1f6a5e6c25b0b12) (w 0xcf46064a6f94de 0x311e55a87cc981b 0x2c605880b70ee1 0x60205bc2230b79)))))))))) (q (q (w 0x74c57f808d0416 0x19dc595836095ff 0x19c2278afe9897 0x26e634e89b880cf) (w 0xe1a57fcb0b06c1 0x4e44dc4b0b92ba 0x314e2e285629373 0x75a627c589189d)) (w 0x17ba62cc24d0326 0x27c3af4c5b8b96 0x1cd404f87dc98c3 0x2c96592829498cb)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3456759802112509794809503356645026060241616900),(1,140204712976574),(2,77380661164109754487087264),(3,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940888539839766533),(20,7674638256168252850309),(27,59488956659663841706005026728650768388),(28,1468220762757849127),(39,140202833838287),(40,77078356160925530878091426),(43,8523422683936004055175),(45,1148557008301383839),(51,38552236824279618729385960291882475665),(59,47522051017481406482645614444041871364),(60,5192928283521324121560996096958642),(68,140202431144134),(75,906280312266833333302367469606),(88,1008906932516323424),(91,1648378493358686271),(93,38085258972469627871150124),(101,9372081014208897974367),(102,67),(104,455616947075850039990990995590),(109,1491011),(110,1876188),(111,15369732311),(126,28412044404934395033804826),(127,761925),(139,711654512695975969),(152,936835043887792261),(162,77380624464302782478155950),(163,2433128),(164,16376324229),(165,1612345298226036774),(166,8560118009301302583429),(179,8265145769249180598430),(185,106115221594281),(188,140752589668497),(189,1026919682631073957),(190,1026915284316102788),(191,1026919682362613892),(192,1026919682631049348),(195,6491138615640223706682639711019045),(197,13208332683068834127879),(203,8560118013149324804231),(207,819750800968704134),(208,1711437685778645052),(209,1035923583082487942),(210,1035927981531652230),(212,13208337187768711503919),(213,4685909879624235917343),(217,11806353092076256960529),(218,123158255804585),(221,631419243840446821342454792354),(222,14020088513049668362285),(223,11437445232199360389151),(224,11363649245956354228265),(226,38388006895667805359087654),(229,1153045214430617760),(230,262463237744553761983627837444),(231,139103322210464),(238,12953395360),(239,1769972931565568044),(243,127008694124740),(245,127007553274052),(247,1134987379641188476),(248,102266259734690),(251,114861087508177387602190381),(253,13134550210374361653293),(259,1153052362061512877),(265,1067465272343003277),(268,886396201694690895436865437737),(269,11437229051170506792998),(291,32038895664264827462058000),(318,11363649242107862130708),(320,16980386007),(321,103366442524836),(322,9408708773487171616928),(326,1139534413736353954),(328,123709488013469),(334,8412706195644597207197),(344,25233776741),(349,124833028297934009629335590),(353,75867068878839691840135330),(354,1071984270166909094),(355,1026921332502495364),(356,9224227824150620070042),(363,1711436584052023325),(373,2535603289261842429467073706270749),(374,262462633392378466706752110620),(376,869298643609600157),(380,1139514621251829917),(388,1153060607593193645),(407,1720444882952609823),(412,869299742987010207),(413,1148524020670759074),(415,77378373745326616365760671),(417,13208364209916567396422),(420,1148522920622260386),(422,77380661335251488196714671),(426,1144019871287656606),(427,1035950524204638342),(434,14130498728526183006240),(440,4686035980413466746928),(442,11437445230550093045801),(443,139100503318685),(446,11806479192865353490461),(447,1135008823070654518),(448,89618654216292),(454,108314177609890),(455,31434469625423263170797585),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(464,178125984538628),(467,1044949476517675141),(477,1468220762757849094),(485,1035945575865442438),(488,13909417040410885677094),(497,16980345047),(498,15053020595190753755202),(500,923326993851793540),(502,3800484172986658979881),(503,932334193106534532),(505,140203236311206),(506,986377388634980484),(507,123705862897680),(508,119860593524899),(514,1612349146651205670),(516,76775091584784699926102177),(517,16376283341),(521,1148544913740587177),(524,13208337187768711651407),(525,140203236565190),(527,140754468741277),(545,1396185707835744306),(557,1783494729120989230),(558,262470492332655769768214151186),(564,17114521807),(566,1802436),(570,16846323932),(581,126941712488478997090025498),(588,14765711541),(589,140754468741308),(596,262472305979671133941301526556),(607,88517128732700),(613,122408425186410819356295234),(614,1144031963700273247),(615,1157548262489571424),(616,1108013067185807526),(644,77380661294713593186762816),(650,1108007568822427783),(661,15436906723),(668,15369732306),(671,107598382910851808959569961),(674,1387177408666705956),(677,1062977070777794724),(678,70126147096801536703266948),(680,1153061708313116883),(686,623995531359238163929329189020),(690,1071984270166769830),(692,13208364209366676987945),(693,106115490029732),(709,141304223498304),(714,1107989974287311011),(715,1157565308946088000),(716,15237560097920202006581),(717,1134994526265442428),(721,1639370194458083372),(722,7383678546517717019819654160678953),(729,76473561146694288360972484),(730,1135037413527748780),(732,314470321470415540720478142508),(734,1648378493358686254),(735,1648386740299874350),(744,1144045712428351662),(767,32039854985043497856811012),(772,1720444885033271358),(802,9445881521098123124919),(803,11363649242107861958661),(811,1711437685778645084),(814,1153045214095073440),(816,1044949475041493128),(822,1153060608667254972),(824,1098984424568430770),(830,14094388902452215398462),(834,1153061708313116862),(835,963869838073380998),(845,140200685887542),(848,1787965337157812228),(849,9408979023553500029150),(850,1751958533056086060),(851,1842008532686258180),(852,3514711),(853,1544804497485185079),(854,8302039248048467902494),(855,3547445),(856,9445602263833815408807),(857,1035946124010438823),(858,495453140528414758),(859,3219733),(860,1153061707910340784),(861,123709958095008),(862,3547423),(863,15385147558008279416877),(864,9445881522747390484639),(865,31133566403654604560826376),(866,3481897),(867,3547433),(868,106115020095621),(869,14499618272979467206722),(870,1783483730447679532),(871,1819512527466643500),(872,1842030525603495980),(873,1396185707433091110),(875,3416373),(876,37783433305389451108974621),(878,163284389765161),(879,11806208974138932330527),(881,3137847),(884,3547447),(885,1711436584052072507),(889,9371954918371362455710),(890,3547457),(891,38388007008281438160666684),(892,3137640),(893,1026940575633997924),(894,140754468741181),(895,3318085),(897,3187015),(899,227052842532902),(900,14942340130748496445506),(901,12728730841903350251586),(902,126035128804232467466305562),(903,1878068121400131634),(904,1153060608197230779),(905,1108016365720846502),(906,3383639),(907,1876115),(908,140754468831452),(909,12148088992),(910,4685941420764680347686),(911,16376365275),(914,141304223744096),(915,1040432680737775752),(916,80273342496875),(917,864795044384989340),(918,756685010740740136),(919,2576175533993503016825790451154975),(920,14056855885013754445856),(921,3514721),(922,1026900988382969956),(924,3416421),(925,1153060609606852796),(926,77378373754333815083688096),(928,3383655),(929,1616862093402554430),(930,3481959),(931,2941239),(934,864771401797632064),(936,8412679160296561352741),(937,1134987379439861884),(938,1134987379305578550),(939,77378373745326616365777056),(940,1860053722890649650),(941,1143994578694602878),(942,963850593599782998),(943,819735405523927094),(946,3121529),(947,1153045213624926303),(948,2072795),(951,1035908187637710950),(952,1008886589873487968),(954,37783433354935644885319712),(955,810728206269186100),(959,3137857),(960,11437553318590417354790),(963,3375208),(967,2398324456702026702877),(968,657604719426961424),(972,1031425482020004004),(973,140204712927394),(977,1099008066954502340),(981,11806488200064943783967),(987,1643872141999194156),(988,4685941404820822032415),(993,77380661308229890700910754),(996,9408969986663807099036),(1002,101167217836179),(1003,711649014467035166),(1009,9445746390018014355616),(1012,9408974512256620175567),(1014,1148544912331382946),(1016,4612235510912603635741),(1018,128107534672053),(1020,135802304004277),(1021,105565398270016),(1023,14020556928097073471548),(1024,9408978994413287415970),(1026,990893085239427240),(1028,1157564205609975989),(1030,77380587633839737786450082),(1032,126459138875433),(1033,107598235332395619655786537),(1035,77380550686333686760472748),(1036,981897982156251301),(1038,140754468380829),(1044,468410099401359392),(1050,851279847053607069),(1056,11474167581912007573536),(1062,869298644079460514),(1066,101167217918116),(1067,238047958835238),(1072,77380550686333686760734924),(1075,38387231988294922868613149),(1076,126034354072493372836585513),(1082,77378373745326614956474527),(1086,15503990919),(1088,8302025739450421870751),(1089,9445881522749001441487),(1090,139103321735302),(1091,9003074085041039106244),(1092,1134992872366907445),(1093,1950115267191676969),(1094,105015844151461),(1095,15369633928),(1096,15369773192),(1097,8523224517305122979973),(1098,15369773189),(1099,77078356151936474907336882),(1100,108314177585284),(1105,633893309312739995191319216287),(1111,1139516821281816738),(1115,1139514621721690274),(1118,77078356052834191414673567),(1122,1148541615004549255),(1124,9408947493955041632418),(1126,11806208974138932199455),(1127,11806208974138932191261),(1128,123159665098806),(1129,4686036001856560750623),(1130,1720444882952806462),(1131,2941032),(1132,108313439240333),(1133,1148536116574019782),(1134,108210298305266001851637798),(1135,3383607),(1136,14093884498192760234015),(1137,3416445),(1138,16980345042),(1139,16980345051),(1140,66498963579883554308505740),(1141,170432557203511),(1142,14094708658023879393335),(1143,170428463505461),(1144,1153061709319864540),(1145,3383679),(1146,127008693616775),(1147,38388006873161902185701407),(1148,8859074590),(1149,16376283269),(1150,2056325),(1151,127008694296791),(1152,9408979022452780179644),(1153,38388006873149807557795872),(1154,13540387581146570522690),(1155,106113677393950),(1156,140752589668572),(1157,15101075613),(1158,1148557007965921461),(1159,9408852909568585900192),(1160,2548021),(1161,2287643992259098345492),(1162,1139544861714456802),(1163,101709120978984),(1164,1391648023146627120),(1165,16980263117),(1166,9445881522748867313852),(1167,14765670581),(1168,14093884498192558989367),(1169,38388006850631808615448607),(1170,1026943867390058592),(1171,2398346975799809400861),(1172,9408830389920510238877),(1173,127006882168968),(1174,869296994543542434),(1175,1802445),(1176,9445602263833614033056),(1177,9408947485158948569250),(1178,140752589652128),(1179,1387138925356941332),(1180,1153060609606779068),(1181,262470492037476332793191841836),(1182,1098981675520925843),(1183,9445602264933595545769),(1184,968383332164452484),(1185,9445872513898734166197),(1186,9445881489759491457183),(1187,3088693),(1188,70126220762173494038659208),(1189,1396151622304153631),(1190,139652406214782),(1191,963872030854643752),(1192,16980263069),(1193,101708449873960),(1194,127557107761288),(1195,631417429234200764237563052192),(1196,15101116585),(1197,1679517),(1198,106115355779234),(1199,810736450055700532),(1200,963858837386477632),(1201,8560158546095726952584),(1202,88521222914112),(1203,88521222914078),(1204,1044936279962443912),(1205,3449209),(1206,3088705),(1207,2629736),(1208,127557309087913),(1209,1144006672785416293),(1210,1720444883154198590),(1211,9335052421375286984858),(1212,1153045213624926301),(1213,140202833739935),(1214,9371806280889343991966),(1215,16376365203),(1216,170427993604115),(1217,1144045712428294318),(1218,9445804950007913750725),(1219,1148544911525945506),(1220,9224371956933029240979),(1221,8412544059460740776068),(1222,106115221397640),(1223,14429487134),(1224,139646836129846),(1225,869295894495019144),(1226,19647332235249081842450464),(1227,17613609726801645310645872814238875652),(1228,14020088513049399828509),(1229,74357940935342691024781490),(1230,9334921797192467628192),(1231,11806208975238779363357),(1232,1711489367120257146),(1233,134155788238981),(1234,127558718456006),(1235,38385793119740276106379296),(1236,127558718603428),(1237,1445724208050700348),(1238,15570935944),(1239,274854729019115366590001463342),(1240,11806488217657465503775),(1241,9445881522749001547998),(1242,38388006895662307465281567),(1243,1711498165360763002),(1244,8301904129064732737693),(1245,134154513055837),(1246,1387141674270367780),(1247,8043748802220791185540),(1248,1396149973036736550),(1249,89464348029142593159110694),(1250,123708011643016),(1251,633901773896676362166604251298),(1252,13154820275),(1253,1396185707164516383),(1254,19647332235247982129479712),(1255,77380034150470326601253037),(1256,77380661434355418943291554),(1257,833265998501306502),(1258,1148555905367113890),(1259,140204712960220),(1260,14020088513049064480837),(1261,1040433780048076967),(1262,940942028867007175288410374204),(1263,9445602264933327036576),(1264,9297987763452651798652),(1265,9335151507164830122148),(1266,1098979476296319149),(1267,106113677393948),(1268,1720444882952634419),(1269,792721505079378056),(1270,572025879132880958),(1271,9408947493956786569375),(1272,1396151622304055327),(1273,9445881522749001547966),(1274,170427993727014),(1275,1044961022799282309),(1276,1711436584052031539),(1277,14094467253),(1278,936841641964216462),(1279,139102315258013),(1280,8117553784115428581533),(1281,11437274089915827929119),(1282,9298023808193998979227),(1283,12349415584),(1284,7084252354570109820981),(1285,65894058146388948185825332),(1286,1098981675453817010),(1287,1802309),(1288,13135072631779830308962),(1289,16376324292),(1290,14093884496542821785631),(1291,13134568226422339821604),(1292,1153052362061488304),(1293,122105418783589787358388268),(1294,2150128559605231334346751075393563),(1295,981897982156128310),(1296,114362498031749),(1297,1153045214564835488),(1298,9076811512392852299974),(1299,14905541226988472623148),(1300,849303640454503249197754933279),(1301,9408965501208202059959),(1302,103366442524832),(1303,9445602261634590810272),(1304,8117414164280978440349),(1305,127558449922184),(1306,1108016365720871127),(1307,9002839869819446362245),(1308,14093884498192089145375),(1309,1153045214430601376),(1310,9445746393866908729503),(1311,9445746396066401747101),(1312,609136019573626447386241278120),(1313,12349341829),(1314,9076843046387410083975),(1315,2576128491667288936085707345477676),(1316,11806488200064943972400),(1317,1135026966690889852),(1318,1022420481855627428),(1319,1153061709118496990),(1320,124806919266468),(1321,8781690634858913120422),(1322,14430011573),(1323,77380661420849018577494191),(1324,9408911461862038323366),(1325,127008962699430),(1326,42540468498593689517227840538143899782),(1327,38388006873161902521286687),(1328,9298023808193663434908),(1329,1031424932129947781),(1330,9076874545743393079471),(1331,13208364209916567396390),(1332,1044962121102721159),(1333,117659959279749),(1334,1157548814124908680),(1335,123154161467422),(1336,1711437685778513980),(1337,1035947774888738918),(1338,15101100201),(1339,127008694124680),(1340,981897982156111924),(1341,633902376256405123706484179104),(1342,15235514564),(1343,342311506240749574),(1344,42540468463944062138338641748566548644),(1345,1135011022027219100),(1346,118208774717480),(1347,9076870068535266418886),(1348,134154512572549),(1349,14093884498192089227295),(1350,9297978754048064987190),(1351,981897982156013608),(1352,93701196901652660139024439),(1353,1153061707238989983),(1354,14093884498192089202719),(1355,125355601207437),(1356,1139537163991171100),(1357,8560329705973257527465),(1358,238048428613682),(1359,4686035992508094652447),(1360,76170776109299692654108828),(1361,77078356052853982623973535),(1362,77380587633871627382128813),(1363,1396185707164639263),(1364,127556637491333),(1365,468407350286786580),(1366,1724914395572043808),(1367,16376283205),(1368,468410099535675424),(1369,3837215530447645442077),(1370,4685941404821627338783),(1371,114362498228360),(1372,14765072517),(1373,9445881513402145570985),(1374,1144014365272825887),(1375,3837215534296405893149),(1376,1044935729736646788),(1377,9002839869819446435973),(1378,810733703222796349),(1379,8560253110688288637014),(1380,950367834143244420),(1381,990891434696556676),(1382,100616589312040),(1383,100617394618420),(1384,11806208971390018904093),(1385,633902377658542324192136994978),(1386,15369781412),(1387,77380661164109754017374368),(1388,134155184259141),(1389,1720506457818873918),(1390,13134568226422474448932),(1391,126035128867289459990429732),(1392,13134824931601100324932),(1393,9445881522749001416894),(1394,1098981675722277045),(1395,1035953270835454006),(1396,1008926177124515936),(1397,14020088505352482988085),(1398,13909313432329279275016),(1399,9445872510600199241915),(1400,887303695062114436),(1401,108202698242201285109932073),(1402,14093884489946423025695),(1403,140202162667727),(1404,981897982156210240),(1405,1396146124410396679),(1406,1144034165945630846),(1407,945882908765622169971961856047),(1408,9408708775685859311775),(1409,262470492037476332790507159556),(1410,208924121587772),(1411,127557308579973),(1412,14094344325),(1413,77378373754336014845100192),(1414,9408979022453853921468),(1415,127008492937426),(1416,995408230879887496),(1417,20771682440423528494610438377968091180),(1418,139101174423733),(1419,1148557009711120606),(1420,8560118009301034123397),(1421,114859316620739711664037924),(1422,9445746381771073061040),(1423,9445881511203122577584),(1424,13134568226422474448964),(1425,1720444882952659003),(1426,881507003707176039301626970167),(1427,1153061707843354814),(1428,1071986469256954001),(1429,1648378493358686257),(1430,140203236540631),(1431,134155184300228),(1432,13135104156977221902372),(1433,11806488233050628382752),(1434,108312969494662),(1435,9371594577066536214561),(1436,1148555359436914878),(1437,1148557009576755388),(1438,1148557007965880501),(1439,9408947493956987895931),(1440,9298258014618626179228),(1441,11806479192865823432736),(1442,3088743),(1443,9445881522748866920621),(1444,633902378433319108630298624204),(1445,14905446628856040955950),(1446,33551602663459632861003820),(1447,6198808639032118452264),(1448,1148553160413692070),(1449,9076843046387410460847),(1450,140204712566957),(1451,981902380337037398),(1452,9408947493957323702462),(1453,57178765844530),(1454,1860056471401144375),(1455,123707407540381),(1456,1860056473280430142),(1457,1071978770998018190),(1458,13208332683068297371689),(1459,57178765844533),(1460,15503966423),(1461,1044962121573073032),(1462,127008023117960),(1463,13134550211474074664996),(1464,101166412464273),(1465,1153051262079860905),(1466,1616826354777866278),(1467,756685010942083112),(1468,1098981675520925859),(1469,1130537659238097060),(1470,8560118012049813192837),(1471,14429888645),(1472,102266461036706),(1473,609136625549358428175966994566),(1474,6862949995027451101320),(1475,127557309087877),(1476,123705863176220),(1477,1720444885033402462),(1478,9445881521099197178046),(1479,140754603188429),(1480,108864805871752),(1481,1098994320173080740),(1482,16577888476),(1483,7261894951168312449307894763348000),(1484,11437445232199360462895),(1485,1396172513025081351),(1486,1148553160413692102),(1487,14020088513050138124341),(1488,119859250970779),(1489,108313439436965),(1490,1153045213557817503),(1491,15369691343),(1492,77380661420849020725223623),(1493,633902378359595182179548192902),(1494,92369648123944),(1495,9335178535360133865692),(1496,633901773896676344572874629252),(1497,16980385988),(1498,1153060609606852828),(1499,140204712665245),(1500,5192928284428498070106432943407262),(1501,981890832444645522),(1502,968366287855058984),(1503,13135149190774271000644),(1504,609136019573626447386241253544),(1505,981897982155915292),(1506,101165808361605),(1507,950348591616041092),(1508,9408848406517640323168),(1509,1157564203729944616),(1510,633894821650741259777816928425),(1511,12349341831),(1512,1153061706232365225),(1513,103366442524850),(1514,9003074085041173471396),(1515,120957823156389),(1516,11363649248705133297709),(1517,139103322128580),(1518,89464348038150891925479432),(1519,8412661154700521259176),(1520,1153060608667295932),(1521,1153051262550024368),(1522,140752589668512),(1523,123708011643013),(1524,2547816),(1525,9445881513402145546409),(1526,9002898420463295701126),(1527,1153061707239112879),(1528,1153061706366836926),(1529,1013431976714690720),(1530,574473698252265855907775185030),(1531,1044962121103302852),(1532,1802373),(1533,16577691858),(1534,486445941139456068),(1535,495453140528414790),(1536,1044962121103302792),(1537,127557309071529),(1538,9076870068535266394319),(1539,1148545463832297679),(1540,604186074354943536044875022504),(1541,1044962122244219013),(1542,869299743725289634),(1543,9445881514501254799550),(1544,1153061707440578750),(1545,1044962121572974728),(1546,1153061706232479903),(1547,896305396959985796),(1548,8523251547150365376678),(1549,1876178),(1550,1876183),(1551,2924648),(1552,8818588628804915822788),(1553,1139548160517439645),(1554,1711493763489046588),(1555,13135149190774271000612),(1556,16980386002),(1557,2398355985748178911264),(1558,11806208975237504303121),(1559,13208945174268498165830),(1560,11806353092076257116189),(1561,1108007568553951367),(1562,11806353092075787255839),(1563,1400686560898859058),(1564,9445746397716004724893),(1565,13909417045358889328681),(1566,1387141674270367764),(1567,4685941425712683999273),(1568,11363487112521276694548),(1569,16980304077),(1570,16980304029),(1571,415995610455703955040134037536),(1572,1153045214430601409),(1573,63478060952964682481413056266532012092),(1574,572013781887410217),(1575,828758550046343304),(1576,711647912471830561),(1577,9076843046387410395302),(1578,14020097521897922011165),(1579,14020088513049064284205),(1580,8560118008751278063751),(1581,9445795929614452129967),(1582,1013406682913554568),(1583,1098994319904645284),(1584,819742552349507638),(1585,828761849185247365),(1586,1026894391178723358),(1588,4612154428526923341853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724502,get4 s2724502 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724502 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c138816903e1 0x16845234c67850e 0x4fc22687e298d7 0x1a8a636ca7512b2) (w 0x152a351c5cd0c5a 0x2e022a5c5a9074a 0x12ec53c4c6f8696 0xc9c57f4c71895a)) (q (w 0x166e052859a95ff 0xf741f084230795 0x31860528c6098e7 0x31d6052809f0eb5) (w 0xe623a1c74314cd 0x8940d24c77808a 0x31ee21683da98f3 0x29d23dbc7b70b45))) (q (q (w 0x31f622689590fc6 0x252a63fc4450be5 0x13bc61c4c8184ca 0x320e06980f29873) (w 0x321609982f10715 0xede1dc83b71605 0x22a0c7c18f0399 0x99422141cd80f6)) (q (w 0x25262c089488773 0x286a581c5af03e1 0x2943a64a1b8632 0xbe43354c87813e) (w 0x1b1c3a080369913 0x57c29b873f0e6e 0x232239bc2650a4e 0x237c15d45d98bb2)))) (q (q (q (w 0x1a042178ae28577 0x1ac45e04c8b8c92 0x170c2b24c8d8546 0x32462d7833a991f) (w 0x324e00185af0691 0x17c264ac12f0f99 0x4ac19f4c978b86 0xc64885ea867f)) (q (w 0x17ca64cc9870b82 0x25741d288190876 0x15262a485470c96 0x206641685751151) (w 0x15d4405862113c5 0x15b40a781550fd6 0x326e13a8c1893c7 0x24b64b4892d03ad))) (q (q (w 0x1cec38886130a91 0x22ea2a4c5a70c42 0x1a44b4471192e6 0x25ce2e7856292d3) (w 0x327642385751041 0x152264fc57d1931 0x69c4f145498b06 0x2c2e19c8b0a9943)) (q (w 0x2faa647c3bf191d 0x276c4b94beb8b5e 0x16ca4b9c62d03e2 0x10ec64b45b3874a) (w 0xd2e1a581f093b7 0x17aa602c5c31809 0x10ec53c4c97844a 0xc342e489d09947))))) (q (q (q (q (w 0x15c456e430d85f2 0x32962e585e895bb 0x27a2118c231192d 0xc8c4d383630efe) (w 0x16dc0c18564934f 0x2f562bb8bd4992f 0x289a360cbc90d81 0x56413c4a278e12)) (q (w 0x2bc60188af09793 0x28d2109c4150425 0x9bc53144158c66 0x298e0538c60946b) (w 0x323a2a5c5830a95 0xabc0cb4c618afa 0x220e3468882832f 0x5ca409c5711025))) (q (q (w 0xad45be41738566 0x107e34b841e96fb 0x2d4a5afc2b516bd 0x15f46024b538c6a) (w 0x2f762b98bdc980b 0x3262002c6930009 0x2de46334c8f8d26 0xc36345830c96f3)) (q (w 0x1f0a02dc05b0d81 0xe441db46c18d2a 0xede2b885a48723 0xda2d2c5710e6d) (w 0xa3c514403782be 0x19e09b80668e6f 0x1314143861d08dd 0x123e1c30b0c4a)))) (q (q (q (w 0x19cc39b40058556 0x28a60968ba48e6f 0x2c0a633c4230ac1 0x2c0e335866d0c9a) (w 0x172e21d85cb0be1 0xda610cc210bd1 0xa6264cc7410d8a 0x21044f84ca78dc2)) (q (w 0x1ae463786849083 0x1541ef4c6f8b8e 0x276c112819e9953 0x2672655c57d18c2) (w 0xbdc5724cad855a 0x9440454caf8c4a 0x231400c8a0a9963 0x2de2505c4eb09c2))) (q (q (w 0x1ba41dc4cb3916e 0x32de46c80f8996b 0x2044417856f1061 0x20b42b988aa9973) (w 0x220621c88809977 0x14a45ea82091811 0xc5f5834897ab 0x5542094beb8d16)) (q (w 0x15bc460441397d6 0x15bc4244beb9176 0x24944554cbd908e 0x32ce3128cb2924b) (w 0x189445b8aef03e1 0x202c2b7880e95df 0x207c2e08a58997f 0x19aa52cc15102aa)))))) (q (q (q (q (q (w 0x25ca660c6130c0a 0xd2460c861b04ea 0x192c33349738332 0x3316220851a9987) (w 0x331e25884c1151d 0x23c2664c46312a1 0x2a963118649154a 0x26a2665c68b1165)) (q (w 0x22a666c5290af2 0x8340c04ccf884a 0x7c258cc1d11632 0x5c44fb4cd1844e) (w 0xe6454d49f78a52 0x190c2454cd3873a 0x1b3a245c4d508ae 0x2eba321c2d305ca))) (q (q (w 0x33562d6891b0c2a 0xf82133c26704f5 0x2572227c3a9089e 0x13146444cd785e6) (w 0x5640004c898c46 0xa3c06d826502be 0xf9c1f584fe8003 0x12c42608a7882b3)) (q (w 0xc4016808499b3 0xccc0c289c099b7 0x100437f83a099bb 0x338604c800699bf) (w 0x19ac25f863b1429 0x2f6a671c2cb05b6 0xfe4672c39b072e 0x112400a800f0032)))) (q (q (q (w 0x12dc29181cb0ed2 0x285c0e04ce78d2e 0x199c454859d02be 0x2b644344a17976a) (w 0x57c29b4ad98c46 0x2ed62ce85a71152 0x2064507ca0f10d1 0x2c2a674c82d1152)) (q (w 0x19ac336864d0b5e 0x26404d80069617 0x24640e04ceb8c86 0x33b613281c09233) (w 0x1b8407186d704f9 0x33be13288ef01fa 0x33c61df8ca91955 0x22bc332837918b5))) (q (q (w 0x2c240f0817c99e7 0x32bc30b861d101a 0xacc2a48283050e 0x203631181b505fe) (w 0x2f7e307861117bd 0xea42c188871835 0xa2a443c6230b4e 0x183c3088b0902fa)) (q (w 0x191e04d8646995f 0x9a613f826914fd 0x12c453fc46108d5 0x26c01b4cf58c46) (w 0x1b5c362874504fa 0x1b1613286e10dca 0x32465868c910705 0x33de15b80691325))))) (q (q (q (q (w 0x33e612d82b70705 0x169c5eac57717a9 0x13140928b0a99f7 0x7941ac4b0b8c46) (w 0xcec0284cfd83c2 0x118430f40518606 0x33fe0a9815507f2 0x187a44bc275112d)) (q (w 0x2a94295830f057e 0x2ee4258846113ae 0x187e32486230006 0x34062d782030bdd) (w 0x17243358c890c3d 0x188c5dc89f30962 0x10946804bb98c92 0x7840f283529913))) (q (q (w 0x19241a889c686a7 0x1abc00f827c86a3 0x169456e873f0d8e 0x624132857102be) (w 0x91c02686a08b4b 0x33740fc832d0d9a 0x27040d7898115f6 0xfb42b886c50b4a)) (q (w 0x36c13281890dba 0x2bf2026c15f051e 0x148c0e584490ed2 0x4fc67343ed896e) (w 0x2b6430a8a168d9b 0x1ce43b686af0c46 0xe7c29f47698ec6 0x18542ce84730a7f)))) (q (q (q (w 0xb2c335866d08e7 0x188c3b187390ed2 0x10ec2be8cf08ed3 0xab442d804d1156) (w 0x13641688ad06b6 0x18542fd8c27175d 0x12dc3118ad90382 0x19aa50bc15f0e72)) (q (w 0x285c1658be108e6 0x11ce39c84b70c46 0x244613c8911154d 0x216c19c82650fb6) (w 0xc0c165899d0712 0x285e40382f312ba 0x11aa488c2651221 0x10ec6794ad98c2a))) (q (q (w 0x285e0af8807142e 0x21d442d8aa70fb5 0x33ba5d7c807133a 0x136c36b827d01ca) (w 0xc5c37082651222 0xe145d7885b0fb6 0x57c403899d10ea 0xcd4677891081cb)) (q (w 0x244626d815f10b6 0x19f25d7c6351809 0x257464685ef062e 0x185c31d864d180a) (w 0x19f6334860b0c26 0x2b742928baf1155 0x2ebe0af859d176a 0x1ce4479843b0cfa))))))) (q (q (q (q (q (q (w 0x206440387630ec2 0x434483891109b6 0x211441688a901ca 0x1d8c357847281cb) (w 0x1184614467d8eda 0x22bc4ae8c5a9223 0xd245dc42f385e6 0x2e3c403863100b6)) (q (w 0xd444a587da80b7 0x22ac36a800311be 0x216c13285a504f2 0x2a94478859d00b6) (w 0x21b4403862308ee 0x26ca1a8c84502be 0x171c31889d11912 0x309e2708a4e9773))) (q (q (w 0x54007801919c9 0x322625b804e98b7 0x2642672c60f1851 0x1f1c3d382450f1e) (w 0x4d409e8bf90fce 0x21e425b83ed025a 0x244462d8c891072 0x10bc6804c5b8b5a)) (q (w 0x1134484830f15fa 0xfb45ed81350746 0x199c30a864d0c96 0xfb625b862311e2) (w 0x316c0f6841f061d 0x11ca1f6c3ed0b5e 0xacc3fc44738dae 0x20042588ae91916)))) (q (q (q (w 0x2e3c40382ff121a 0x329c39c8a1097b7 0x6ec45585270312 0x2ba42148317045a) (w 0x1864230855113e6 0x23c42ce891f0c1e 0x274442d82f7171e 0x201c5aa88b70b92)) (q (w 0x62419088408377 0x3054455811b0fb6 0x944113857d0f3e 0x10ec2f785e90472) (w 0x6ec258866515d2 0x22dc2e489d110b6 0x20743de88070596 0x27ea0ddcb55171e))) (q (q (w 0x14dc1cf81571726 0x62465387390a6a 0xf41ef42f78a4e 0x22ac1f9857d1956) (w 0x26cc18b842905ee 0x24742ce8caf13e6 0x274442d843b0c46 0x20644038b550b8e)) (q (w 0x12c4574882d1152 0x21b40dd8b8f167a 0x22a440c882d17b6 0xbde403880c8377) (w 0x20e2406c4fd1525 0x33fa420c7eb0f36 0x12dc311879b009e 0x1cfc46f8b2491e3))))) (q (q (q (q (w 0xc841af86f50dda 0x1c443d387e7048a 0x167447888791176 0x18541cf840d0596) (w 0x43409e812d0c1e 0x247c5d9849b0e32 0x21041afc4b719ce 0xb1c01988549083)) (q (w 0x103447888650552 0x1c6430786150c3a 0x103625b891f1766 0x12dc614861d1009) (w 0x27462c485ca900b 0x239c2d68a1195d2 0x2c0a473c25b0e32 0x201c4738a93915e))) (q (q (w 0x96c4e848e78c46 0x274626084b115d2 0x276c1ef89830be1 0x32442c480690876) (w 0x188c15b89d1115e 0x13042588ae9100e 0xd1c60a49d184b6 0x33240c9839a9607)) (q (w 0x7a43958b8512a2 0x2e5430f419380d2 0x1924335847701f6 0x13d44bb41e98c46) (w 0x1f6c60a8ae908c2 0x271c0f882c103d2 0x2fe40c0819305f2 0x19ac5528b8f100e)))) (q (q (q (w 0x28420c9c6230c92 0x2bbc126891f08c2 0x2e3c4038aa50326 0x16c5dc8b468327) (w 0xf7a02dc8070c46 0xefc03481e98876 0x1f6a160c56d124a 0x8e4214878f18de)) (q (w 0x1a421d86b907be 0x211402d885b0b12 0x22cc436880708ee 0x32cc1268bd08c3f) (w 0x1ef4574861f056a 0x201c0c984c50962 0x2ba20c9c8b3171e 0x2bf230fc4b10982))) (q (q (w 0x29d41d1879b0e3e 0x1462395c4b70c46 0x1c7c281478f8892 0x10a44ac471f825a) (w 0xd424bbc4b71212 0x188c324866b0596 0x28462e885ee86a3 0x1a8a592c3f90735)) (q (w 0xc2457746a389d6 0xb2c13481c08613 0x14dc200859d161a 0x149c0af818b1026) (w 0x1d8c39c876d0d5e 0x2bbe31c87610e82 0xd2a586c1bb1089 0x2c2a1a5cc15101a)))))) (q (q (q (q (q (w 0x8ec1b34305860a 0x2ad41658a0c901b 0x27c1cb4a0d84de 0x2c2e5fc846d014a) (w 0x22aa59ecbf9058d 0x188c64f8b0d15de 0x2064454882d100e 0x2d1e2628b0a95df)) (q (w 0x8e44edc57d13b5 0xc8c61d83671156 0x20325c2c76d0dea 0x2c2c3ed480d864e) (w 0x211440e87bd0222 0x22aa5c9c8070ed2 0x285c0724b959876 0x131430f87bd009a))) (q (q (w 0x18e417b88450ed2 0x22a440c882d0c46 0x1362418aef1166 0x16c16d8ced10b5) (w 0xd44262861f0f7a 0x20b423b81bb161a 0x2ba202dc86d1152 0x11b42308b850746)) (q (w 0x2114163891f10b6 0x22a4416876917f2 0x4a401480b081cb 0x17bc3cf87db0866) (w 0x2ebc11c8245156a 0x1d8c39c8ab305b6 0x1f6a014c43b0c72 0xa44228a0d014e)))) (q (q (q (w 0x187c3de8b8510b6 0x20b431180e5098a 0x1db4357805b1166 0x21b445488190c72) (w 0x2e52014c483009a 0x29c052885b1956 0x187c3de81110fb6 0x22cc0148b93098a)) (q (w 0x18e43b686af00b6 0x22a440c804d10da 0x7c2014c483105a 0x221c014404d84a2) (w 0x16e03283e08053 0x151a058c9c90ce1 0x2b6433540e58b3a 0xacc51641bb8c46))) (q (q (w 0x704134886884a3 0x8fc1b4426982be 0x2dc33a42f785be 0xd4634c8028816f) (w 0x2aaa2a3c15119ed 0x11b2074c0e901ce 0x161c1f047699132 0x30024e4c3a900d2)) (q (w 0x18642d94a17887a 0x73621e81cc8b67 0x15940a183c7182d 0x2df40eb822b0496) (w 0x281c3e18cb3032a 0x21ba115c2b500d2 0x246a125c8710ade 0x108c1e580150b66))))) (q (q (q (q (w 0x1a44e48cf507ba 0x11c2211c3a90c46 0xcdc64d45b3879e 0x19f4437491b925a) (w 0x339c366895f104a 0x2112496c6390b16 0x22ac416885b1116 0x2b6661f835e9393)) (q (w 0x120c2c5892d0051 0x192c2e5850295df 0x250c486824f025e 0x1f4c19a83d0921b) (w 0xd7c0c4812d0c72 0xd7e412885310e2 0x13245778309121a 0xa425b89351212))) (q (q (w 0x32e424184770b16 0x1ebc56887cc87a3 0x252c3ee490d9042 0x1db4374867d04ca) (w 0x6fc3e749438d2e 0x1bd448689431092 0x20ea0dfc76d0dd2 0x1a5c411885d08e6)) (q (w 0x107c09681be921b 0x243425b8697126a 0x18e43b687631392 0x1c920dfccb90906) (w 0xa4416885b187e 0x243665c84831156 0x118465483c10a05 0x247c09688850f36)))) (q (q (q (w 0x12dc4848935089a 0xf440df890d0d2e 0x31c4c543d188ee 0xed4226893507be) (w 0x19f43a087ef0ab6 0x149c0c486390ec2 0x1fcc40784b70d2e 0x3440387eb1016)) (q (w 0x32e424183d102a6 0xa4486858a818f 0x1b341af43d18906 0x12dc48484c9126a) (w 0x32e457783d10d2e 0x1a5c4d3884086bf 0x2ad43e8467d86b6 0x8dc0c1867d081a))) (q (q (w 0x174c2ef85030862 0x1e6c23083550596 0x247c096849b0e32 0xd6c264810d08ee) (w 0x32e425b86970612 0x6fc25b8909126a 0xf4434b80c706be 0x1fcc56c880e818f)) (q (w 0xd6c0df80c70fd6 0x32e41e8869706be 0x16ec33b40c7910e 0x1d2431d86a5064e) (w 0xb643de83b71846 0x9a416582db059a 0x62c5da8add0802 0x194c293815f1026)))))))) (q (q (q (q (q (q (q (w 0x1db43578483115a 0x23cc3a087630e72 0x22a20dfc6390ec2 0x20b442281bf110e) (w 0x120c014858b0e4a 0x20244f28ba2837f 0x9bc31182a910aa 0x22ac0148cbb037e)) (q (w 0x20120dfc0c70906 0xfb459d42cd8552 0x11cc3d043099072 0x20a21aac6970f2a) (w 0xd561aa82450dfa 0x24b21afcc951049 0xede0df84831972 0x169c1d485831841))) (q (q (w 0x31c16683b687a3 0x6fc34b844d07a2 0x188c18443b788ee 0xc264108697096e) (w 0x4340968ce3188d 0xc2431c876111e6 0x24d424186231042 0xc261ad84b70d2e)) (q (w 0x43434b813d06a9 0x24d418486390ec6 0x3352184c4b70d2e 0xc221aac4b70c46) (w 0xf4465c83b7059a 0x31c0df8697089a 0x118449440c788ee 0xf8401f83d8837f)))) (q (q (q (w 0x162c4e888e6807f 0x31c166c48310da 0x10a43cd871e876f 0x339c3fb890912b2) (w 0x12dc31184770d9a 0xedc06384830b16 0x187c0b68aca876f 0x1a42e58c59189e)) (q (w 0xad4659824d0b12 0x2fe43b443d1900e 0x1982206c80707db 0x1034239c61f0876) (w 0x1db437483b910b6 0x162403488450c72 0x201c1ad819307a2 0x2b8462743d18906))) (q (q (w 0xad44048cb3073e 0x1ba439c83b9108a 0x201c31c876d0ec6 0x1a424187250a4e) (w 0x103440384728937 0x1624034849b10b6 0xf4624188a907a2 0x1a239c2db133d)) (q (w 0xf4224dca1b1736 0xedc0638483124a 0x1a5c4bb872a876f 0x162e26d8b5c87a3) (w 0x172e484835712b1 0x25642e583c10e3d 0x1a5c25b86231212 0x23142e545d399ce))))) (q (q (q (q (w 0x1a5c1aa89090ba6 0x31c23b83b7096e 0x10ec222800e876f 0x11dc2c384228b97) (w 0x31a1dbc3b7018e 0x203c24188ab07a2 0x19cc2e94423876e 0x31c24188ab0846)) (q (w 0x1dc2063c3b708ee 0xd4443643b792fe 0xcdc16443518906 0xb3616683508593) (w 0xa62418ccb0051 0x1e7c30f8065142d 0x15f4403811b1616 0x2c2c03d861e86a3))) (q (q (w 0x19409484510116 0xd9c11c82450f3e 0x2d1c3de442386a2 0x108c3ed88070b0f) (w 0x31c191858b0fb6 0x1bd43b0882d100e 0xa424186390eda 0x10ec5fb4423859a)) (q (w 0x33a4434861f073e 0x174e2be882d1152 0xe6c1d18c050029 0x11b45fc861908c2) (w 0x1ef426289511992 0x201c42285d305b6 0x18d416686390ec6 0x31c241842310b6)))) (q (q (q (w 0x1ef40888a0c8ba7 0x174c05383770fb6 0x120c311842310b6 0x64a014c029059a) (w 0x120c166802906b6 0x64e24188b30d16 0x162c1b183510fb5 0x1bd406384830646)) (q (w 0xefc30f435185b6 0x334c59a8bf907ba 0xabc050894900ae 0x15e0348581100e) (w 0x162c1a885870fb5 0x21140c9805710b6 0xa41668807018e 0x120c31c87610eda))) (q (q (w 0x31c2c0822a80af 0xd6c02b8483100e 0x330a014c029059a 0x159457485db0bae) (w 0xf1c0cd895507be 0x1a430f8bf9076e 0x20642b686230582 0xa606384830052)) (q (w 0xf4202bcaef0612 0xa4063867314b2 0x2564214871e8327 0x188c34b8ce71212) (w 0x16040c9c193096e 0xa4063847700ae 0x3014478840880af 0x12dc34b8ce71212)))))) (q (q (q (q (q (w 0x18642308bb30746 0x11dc48f860f0c2a 0xa402b84b7018e 0x278c43e888480af) (w 0x15b423b81928457 0x31c01480570456 0x15e431189148053 0xa601480c70a52)) (q (w 0x15e13e8ceb0381 0x31e46085a51175 0x64e16d811f1399 0x1202115c2651539) (w 0x273c0f842c189ce 0x193c3288b530ac2 0x17044c38b8d0c26 0x159a166c3410d26))) (q (q (w 0x2ffa184c3c30b02 0x1d9431c43518ae6 0xede22f848086ef 0xf464258b9f10e5) (w 0x16442c785730d69 0x108e3bf86768813 0x12022bcc5c3150d 0x2e1c1cb45878c0e)) (q (w 0x16960c289968b23 0x174e27184ab0a35 0x1d0a2ebc4ed1989 0x67a199c333031a) (w 0x176e2b18561008e 0x21d445182ef12b9 0x8b439e45df945e 0x1946014886a845b)))) (q (q (q (w 0x21921c7c11b071d 0x198643c87e7119a 0x200a33ec4e10c89 0xef424046b58052) (w 0x26fc0f346fd89ca 0x640078a73072e 0x15d444e4719802a 0x112453c471f9056)) (q (w 0x161e30085868e4b 0x6fa160c62f0581 0x123c26341bf8966 0x123e315846d08e2) (w 0x1e42395c0650f29 0x19402f878d013e 0xce239ec0c9179e 0xb9c5e447438606))) (q (q (w 0xf9625083e48ecb 0x18e23bfc4c913d9 0x307c4ee479b92d6 0xe023cdc79b0ef2) (w 0x238431c85750ae6 0x1d4c65086388703 0x1bc4479896b0702 0xc8408c83630dda)) (q (w 0x1f5a1c0c72d072e 0x1d7416583810152 0xa1a1c0c75f0e9a 0x2d8437646f18596) (w 0x1fde16d81aa8fe7 0x7c44ea82bf00f1 0xd341c483850406 0xb740d540798682))))) (q (q (q (q (w 0xd3613a895c8357 0x334a402cbc10712 0x6640ea819700ba 0x159a0cbc0a1055e) (w 0x18cc1e1815102aa 0x10c2c848419006 0x16461e180a307b2 0x6b2442c0291085)) (q (w 0x1b1c0ad8add03f2 0x221e3b187390eda 0x228e0aa815114a5 0x1be631e86f90ced) (w 0xa2a466cac514e1 0xb2c16e87ef0c56 0x31aa473c14f02a6 0xc7419386590806))) (q (q (w 0x1be431e8a711716 0x1d8447188f314b2 0x333431c87350ec6 0x5c2be884111ce) (w 0x1ff40a78013001a 0x108c524431d902a 0xabc11c875f0646 0x18f4034896903a6)) (q (w 0x1cd42ba8a590fd6 0x3400b88e7199a 0x15b40a8814f0026 0x29c3e5431d863a) (w 0x5c19183290ebe 0x203a193c013001a 0x5c3a6831d863a 0x2102211c013001a)))) (q (q (q (w 0x206c01487cb8afa 0x108e40785b70846 0x2412420c3c31145 0xd8432c8b2b0b3e) (w 0x333437a88e30e6a 0x136426a876d0ec6 0x53c4f6863911ce 0xc9c18e88150ffa)) (q (w 0xa440d863d101e 0xc7600680170026 0xad411c83710eed 0x53c034896903a6) (w 0x4c014881b02a2 0x202a193c00d002e 0xc9c3968575199a 0x200c0a7857d063a))) (q (q (w 0x3400b80131082 0x15b418e4327901e 0x18d4193875e863b 0x3400b831d0ac6) (w 0x200c0aa81510026 0x197a18ec80f1082 0x1c4a193c46d093e 0x108c18e875b0c5a)) (q (w 0x1d340aa8151101e 0xc76009800d002e 0x201a1b8c5890fd5 0x260402783910942) (w 0x18540c48cff0ab6 0xb1c48f875f0c1e 0x5840af87ef0c56 0x149c29d85890e5a))))))) (q (q (q (q (q (q (w 0x11b439a839f0746 0x196c201849f01ba 0x4c00680170cb2 0xa5a1c8c56d102a) (w 0xaa4396875f0312 0x53c0a98855056a 0x3400b8013063a 0x1cd40e083708847)) (q (w 0x17e42118777184a 0x1ce447187410722 0x1d8c3b086e90d5e 0x15b431c88e70eda) (w 0xa440d831d029e 0x4c00680170e9a 0x108c0e0877686e3 0x127c396865b0bf2))) (q (q (w 0x11dc639846d00d2 0x1abc374873511ce 0x18e43b188e30eda 0x5540a789a9197e) (w 0x206c18e874d0aa6 0x3400b80130052 0x201c25c80f88723 0x43408d81210f5a)) (q (w 0x974414879111b2 0x1fac03481d30472 0x108c3bb83110382 0x239c0f6815103c6) (w 0xe443b686af0dd2 0x154c65f874d0c72 0x1cd4014881b063a 0x5c0aa814f1352)))) (q (q (q (w 0x25a2188c013001a 0x9943f5875f055e 0x4c006801702be 0x1a9c1f288068847) (w 0x5845b2826d009e 0x1cb43af8cff0316 0xad4154860f0c2a 0x1fbc42a862b123e)) (q (w 0x17e432d849f0846 0x2c8429d859f0622 0x1d041c8839f0746 0x1d8c3b0873911c6) (w 0x1cd465f85270c72 0x53c0a989a911ce 0x154c40a87fd02aa 0x1d34014881b063a))) (q (q (w 0xdc4009800d002e 0xdc616387ee8623 0x1cb461d88130ebe 0x11b439a839f0b12) (w 0x238c538849f184a 0x18e447387630e72 0xa440d814f0ada 0xe4600680170026)) (q (w 0x62c3af826906e1 0x1abc39a872d1876 0x100c3b087410eda 0x1d8c471865914e2) (w 0x18f42a98cbf0c72 0x4c014881b11ce 0x1d7a134c00d002e 0x74c15782391492))))) (q (q (q (q (w 0x1bd4134806912d2 0x239c65f86390eda 0x5540a8814f1352 0x4c014881b0aa6) (w 0x207c1c8800d002e 0x4c18e874d0622 0x2152134c00d002e 0xc460a78153056a)) (q (w 0xc9e1cf8533064d 0x2a411c86df0fad 0x1fac034858903a6 0x239c0a8814f1116) (w 0x15bc31c876d0dea 0x4c00b800d0eba 0xe46057875e86e3 0x5c006875d06e2))) (q (q (w 0x1fdc47c43718026 0x201c1fc8af7103e 0x117c1f18c290962 0x1d74622801b1886) (w 0x206c00680170026 0x343a6831d06e2 0x26a218ec013002e 0xdc60aa814f0ada)) (q (w 0x53c18e8ad51015 0x12e4189431d82aa 0xaa41c08807096e 0x12644fd83110516) (w 0xc743f788550c56 0x53c0a981e308be 0x3400b875d03da 0x107449d41ed8026)))) (q (q (q (w 0x7b613481ec8623 0x9a62a98371197d 0xc4e0aa814f15a9 0x222c18ec5470fd5) (w 0x7b413486390eda 0x12d421c83f886e3 0xe0628e85210956 0xfe41f2c4b51475)) (q (w 0x1a541c084eb09c2 0x12d434e89348703 0x1f5c26d89ec883b 0x207c2ca8a63062e) (w 0x200c014881b0d36 0x1d7c0f682ad015e 0x108e00680170026 0x1d8c39c8aaf1025))) (q (q (w 0x34134872d0c72 0x18042a38013002e 0x7b413484230c1e 0x9a4189880a84d3) (w 0xacc42a426986e2 0x53c13487ef03da 0x54c42a426982a6 0x54e3f782b3029e)) (q (w 0x155a1b8c13f0701 0x1b6a01cc5590072 0xe0613286d51932 0x28f2211c4b908d9) (w 0x12ac28e44a1825e 0xfe22acc4df0a67 0x1f5a2cac4b50956 0x1a6e26484e911a6)))))) (q (q (q (q (q (w 0x1a9e13282dd1855 0x2bc47c83350ebd 0x22341c546db88ee 0x82451846df870a) (w 0x1e462728c328e27 0x243a3d6c4df1865 0x45449147fd827e 0x28c4d1839c9017)) (q (w 0x1864302860d1866 0x284055875c902b 0x1a4425c8c389083 0x149c0d48b96911b) (w 0x239e4718b1a9147 0x1b5c47189f90381 0x239e36b88e691e3 0x2436122811506d1))) (q (q (w 0x112e220844b15f9 0x5122bcc3c90af1 0x243e0f08201041a 0x11b248ac18913e9) (w 0xea42a649298066 0xb744e6454d9836 0xac5368928925b 0x31d401580c89287)) (q (w 0x9944964949825a 0x28ca4b4c865157a 0x239c3b186390ada 0xac0198929093e) (w 0xcc238497782ae 0x12cc007499782fe 0x2e84078499f8986 0x1f1c43c84b30266)))) (q (q (q (w 0x1d8c47382e905ba 0x79410488cb0c72 0x11c4428817b0c46 0x24a4019849f14aa) (w 0x117c0ab80a9129a 0x2892078c711152e 0x3a0bdc6330792 0x268e49484b50956)) (q (w 0x3c24d3c62308e1 0xcc4a640f1983a 0xc242468a7c9393 0x10ec22281b915fa) (w 0xf0c5b483d907ba 0x6e62b68beb0c66 0x243c0eb82b70d3d 0x60c4fd81810402))) (q (q (w 0x239c32187c68613 0x214424f84b30dfe 0x740b689290742 0xd0c20082210612) (w 0x1d0429d85370ab6 0x18e43b187610e72 0x2bf42938cf51196 0xef41e184451182)) (q (w 0xf741f08a33076a 0x55c463858900d2 0x27240dc88bb08be 0x269a078cc1d01e2) (w 0x2543ad41b988be 0xc2623189fa812b 0x29d2200c4b917ad 0xe36432881f071a))))) (q (q (q (q (w 0x2fac24f887d1595 0x17e40b7816d0cb6 0x1bbc493885111c6 0x1f9c3308969157e) (w 0xb8c1ad8157103e 0x5be14780291196 0xad4428897718e9 0x22cc1c6816f1292)) (q (w 0xa446582e30906 0x1d6a0b7c0f1114e 0x1c5c44a889100aa 0x4f4032808c871b) (w 0x20a411c82450f4e 0x11341c68711152e 0x120c45946439072 0x232c17186430cc3))) (q (q (w 0x82c57846438052 0x229c0b786428dff 0x2bb431c416f81e2 0x82c04980f68c87) (w 0x118c48f81810412 0x12e4330420b8e2e 0x82e453820b121f 0x21424e4c90f114d)) (q (w 0x22cc5af889912d2 0x11b405287e70906 0x272401488cb103e 0x229c0ab820b0eb6) (w 0xb744bb86608417 0x232c105816d10a2 0x1f1c07888a70052 0x4d4389420b82de)))) (q (q (q (w 0x120c45984b90802 0x5bc3e3820b0803 0x229a0b7c0f1114e 0x1d2105c0f10802) (w 0x22c0428201005e 0x12ac57e844b00f6 0x24a463a4201896a 0x22cc03282018402)) (q (w 0x44408f87a70fce 0x43410587c70236 0x18c100420b82de 0x47c3d387e71166) (w 0x4343e3811b0222 0x1f9c08a87a68403 0xad463a80dd00ce 0x22cc0e481b70386))) (q (q (w 0x80408684830192 0x3cc50280f880cf 0xbc0b6816b036f 0x4341ad802900ce) (w 0xbe100890f0402 0x45445989490fcd 0x71c03187a70242 0x229c0b7820b005e)) (q (w 0x4fc0ee402f81e2 0x1984017887900c7 0x2572033c0f1114e 0x1984453416f95ca) (w 0x1c5c0be41c381e2 0x2f3c104802b0eb6 0x21441598251138a 0x21e40e1813f00ce))))))))) (q (q (q (q (q (q (q (q (w 0xe340bf402f805e 0xba44bb417f84ee 0x5fc49484b90f8e 0xbc45380291196) (w 0xbe07880670386 0x9940c486c5052d 0x21842be88c11322 0x2f942558afd085e)) (q (w 0x1a741f2844d126a 0xa441c838d1176 0x19e48587c7027e 0xacc42a8bcf0129) (w 0xbc09f806710a2 0x233c2fc89aa80cf 0x12e416587c7124e 0x1a1c565828b093e))) (q (q (w 0x2644315802f103e 0x1c4204acc750fce 0x32c2078cabf1122 0x103c0388afd0882) (w 0x247c236846111d2 0x1f1c25c8307106a 0x21e440f82cb01e2 0xdf43e340f18fce)) (q (w 0x247c46f84b90dda 0xa2c131861d1296 0x4401d804101e2 0x31d44c887e7012a) (w 0x21e44658477005e 0x46315802900ce 0x256171811b06d1 0x914414838d0e21)))) (q (q (q (w 0x4f43e387a705c6 0x232c41c810d026a 0x1c4431c40f18052 0xbc612417f871a) (w 0xb740bf876311c6 0x4442880291196 0x70e033887901e2 0x3fe47880ff10d1)) (q (w 0xb740e188bb0e22 0x232c41c801110a2 0x21e40bf876301e2 0x1d8a008c02900ce) (w 0x1c44033c63901fe 0x229a078c8391176 0x79a008c011129a 0x304c5fa417f8786))) (q (q (w 0x1a44a680090756 0x3c20e1c0af0b12 0x3b446587c705d2 0xd406488510c46) (w 0x2c2402f84711836 0x70c4a683ab17f2 0xbc24188a708be 0x2bf4246881481db)) (q (w 0x1864235854b174e 0xea401785831352 0x120c45340f18c4e 0x12cc23740f181e2) (w 0x25340628aa88387 0x8620e3c3c30afa 0x232c16a8639168a 0x11c44de862303fe))))) (q (q (q (q (w 0x57c00e83ab0702 0x69c22f8711129a 0x229c0e388c1018e 0x3c445d80ed0906) (w 0x1f1c4a888ca818f 0x31c05788648393 0x337a063c483114e 0x14ec29b8b4b004a)) (q (w 0x7220eec9bd126e 0x7a20e4c2dd05b6 0x12c41d58afd137e 0x310c31183e308e2) (w 0x25320ffc45f103e 0x20a2100c3dd0756 0x17ac11c825d166e 0x8041da85570b6e))) (q (q (w 0x1a7c19389dd0b3a 0x7740e481ff1196 0x1ce447187411732 0x1d8c3b086e90d5e) (w 0x149c13286390eda 0x21e446088650ade 0xadc0e382af00d2 0x117c0768505118e)) (q (w 0x3c445d8483114e 0x31e06388390b12 0x31c4288b7f1299 0x146a063c483114e) (w 0x18ac4bf40ed8972 0x11bc0168ac881e3 0x12e42118bcf0192 0x45461641c7826a)))) (q (q (q (w 0x7763488b1e8393 0x24ba0ffc5b118fd 0xfc42634201896a 0xef4007420b87ce) (w 0x101c53c4307937e 0x272a193c48d084a 0x13ac51143698dc6 0xe062fc8c2a86fb)) (q (w 0x202a1c6c4b514f1 0x28c3bb4401848a 0x31ec098440f815a 0x30da21ec05f087a) (w 0x9b6136898108b2 0x29e2225cb5d0dd9 0x244432e8c711476 0x11ae21f872488b3))) (q (q (w 0x221442787671715 0x23cc2f485b708ee 0x20842b986390ec2 0x16744bc8656898f) (w 0x238c09f844d098e 0x20842b986390ec6 0x11dc442884f1092 0x1742263c69d18da)) (q (w 0x14822a5c5e9049e 0xd341c1455797e2 0x4cc56b8c848cc3 0x12d42758a788d3f) (w 0x152c2f94711891a 0x158c02389d28a97 0x12e465b45f38ac2 0x1ee2389c2f10846)))))) (q (q (q (q (q (w 0xea42114725822a 0xd961b286088ecf 0x1e8a2bcc6330af1 0x1a45b645a98b52) (w 0x1ee65fc840e8f47 0x32745b487a3064e 0x11b23d1cc1d197a 0x2a43e7480b87aa)) (q (w 0x20d61408844903f 0x11aa434c43b19b1 0x120c42248e98956 0x1e8c42188e911e3) (w 0x11e0238b90921f 0x210a497c693149d 0x23a4422848316d2 0x101c6514949864e))) (q (q (w 0x33dc1a8882092d3 0x78433f81a50b6e 0x21243f789330d26 0x25de5628abe86a3) (w 0xd4442884d30e5d 0x211c2938977107a 0x11fc05487cf183a 0x1ec4057883b1092)) (q (w 0x127c21b83c5076a 0x12444a4890f064e 0x213c2288795023a 0x21a44b484b30f62) (w 0x161c47d840e823b 0x120c421845f023a 0x23a4422411d864e 0xc8c33b411d823a)))) (q (q (q (w 0xd461bb8a70864f 0x1c7223fc4d3103d 0x4743dc44918312 0x300a38ec069156e) (w 0x1244410472f8b12 0x152240fc5891092 0x19aa2a4c699115e 0x19ea2eac66f0baa)) (q (w 0x2212434c4d30652 0x23ac19348e98f46 0x243e59a83dc91d7 0x2c5a4a4c05f178d) (w 0xf8c44249698c5e 0x22141de897999b2 0x20d641a88849303 0x1246248871d1041))) (q (q (w 0x20d238ec5c712d1 0x25e438e885108fe 0x2a4442447f910a 0x18cc40f8b86906b) (w 0x23a419a8481081e 0x1c74428843b1302 0x1f3c23f888512f2 0x18dc240447f906a)) (q (w 0x2604442847f1076 0x1c76057888488ff 0x260447484911091 0x1c7441d83350992) (w 0x13e43e784f710a2 0x11fe442897908fe 0x18cc2be859109a1 0x10ec44287ef08fe))))) (q (q (q (q (w 0x13dc4b4447f92f2 0x117c23f44918b8e 0x15dc2bc447f910a 0x2de05b86788af3) (w 0x139c488846b0a31 0x1646345888518e2 0x147238ec4831085 0x117240fc521023a)) (q (w 0x24ca048c4890122 0x17c207445d8c5e 0x20d64bb87b08913 0x156e0c488d70ab5) (w 0x149c2ad872f1041 0xf6c1da83c31092 0x30741d5811d108e 0x2bc41d87a30f72))) (q (q (w 0x320a207c489081e 0x1a4c59344898966 0x1cbe3458b8e8ab7 0x1a0c4e382351365) (w 0x4dc28d42358c92 0x188c34582348f47 0x8ce1198082846b 0x6ca1c6c4ab0719)) (q (w 0xf0c48747b98646 0x80c66848e98146 0x18045a84203857a 0x841d0490f8c0a) (w 0x22c43b387c48043 0x292a1d0c0291172 0x218a3b3c88109c6 0x57c4a5884f058e)))) (q (q (q (w 0x11ec1da8959106e 0x27a446a85f50a76 0x1ce438a88f3142a 0x1db43b187610dd2) (w 0x146c2648bf90a5a 0xa43f28329089a 0x1a4446587670c72 0x24d428d839f0746)) (q (w 0x113409a84b908da 0xe8401488b10f8a 0xe86233899a858f 0x153a233c4830ee1) (w 0xec631481770762 0x1c563cf81150fb5 0x77c1c983950b31 0x7e42de874f0d96))) (q (q (w 0x1084243821d0806 0xd845388b9f160a 0x1bbc3be86790cee 0x1b5436b86af11e6) (w 0xe5616e863d0ca6 0x8742108487135d 0x1bd41b086790cee 0x2c143b088f30eda)) (q (w 0x18f45cf84030ca6 0x1d8c47182dd14e2 0x12ac25a8a8e8b33 0x1b2e241882c8b7b) (w 0x174a3b3c2450129 0xe5c4954969825a 0x100c482492b8732 0x18f41a886591896))))))) (q (q (q (q (q (q (w 0x1bd431e865b090e 0x23cc3b188e30eda 0x27b421086390ec2 0x2cb440749058df2) (w 0x201a0aac15504d2 0x554401848306e2 0x89c4ea41558676 0x1a221b8c1dd149e)) (q (w 0x1a2631d85f5185e 0xb841b081f90cb1 0x18241118b8a83f3 0x248e08889228447) (w 0x187a4bcc6931605 0x15ec4fb461f896e 0x210605788408af7 0xcfa49ec62b1279))) (q (q (w 0x18ac338433f855a 0x1e3e25a878e8ce3 0x1eb233ec64f0cf9 0x188467d47ad88ca) (w 0x264634c8a929303 0xc124cdc0dd1679 0x18ac05843058d32 0xb3631882cc8163)) (q (w 0x2d3236dc0ad0db5 0x99401b49a98b1e 0xbce34c82f2806f 0x1c622efc69d0bbd) (w 0x15c4443471987f2 0x1c4e09c8712910f 0x65c56080331465 0x1f724d5c0690ada)))) (q (q (q (w 0x22e24dfc7df0ade 0x6da4e3c8bf0ade 0x4fc5f248d991b2 0xf424e6c69d1393) (w 0xe942d443d18b1a 0x1a443278c268b53 0x2734246893493a3 0x7b41a449d3827e)) (q (w 0x15d441b49d582aa 0x261443049dd9172 0x7764c381dc930b 0x1c624f1c43f0869) (w 0x5fc2bc88ff074a 0x78453043a58aa6 0x27a62b988288af3 0x22aa163c2c710ed))) (q (q (w 0x1eaa4fbc8a91026 0x86c0d649f98896 0x28c05687708437 0x283634b8be0940b) (w 0x16744798adb0bd9 0x2ac43ba86ed0ada 0x30b2511c63d06c6 0xa444f4a258236)) (q (w 0xca43f987aa945f 0x28ee01488369463 0x2dc2299c4e30a65 0x16dc4304a3d827a) (w 0xda524c52d0ad2 0x12e45fc47458e8a 0x9bc1538ac294a7 0x1ba43a088dc854f))))) (q (q (q (q (w 0x127246ec76d0ec2 0x322069c0d3095e 0x25b40d944af825a 0x1bd40c341b38c72) (w 0xadc1c441878dd2 0x5c40ec4a6184b6 0x2b4c2d5815482e3 0x29ce12d86931576)) (q (w 0x1d520f7c05f03dd 0x218c1538a7d8142 0xb2c1318bd2854f 0x1db43748abf1296) (w 0x2a4e15a8a878c72 0x170445886911719 0x15742c588cb0906 0x249c46782630dda))) (q (q (w 0x1c9c5bc82cb0586 0x206c54989c700d2 0x2a8431582a710ee 0x1c9e3f282b50f8a) (w 0x9c42bc8b8101a1 0x1740b68c630506 0x5cc393859b014a 0x18ac40d82a7051e)) (q (w 0xb2c55840d1856a 0xa9e2be83ca82e7 0x166c544861d146d 0x29f653e88628e4f) (w 0x1f545218bcf0ea5 0x26f467589369527 0x2a5e3498b1e926f 0x10ec52584611835)))) (q (q (q (w 0xea438b81ef07c2 0x15cc45f86270b52 0x7be2b689dd106e 0x16a605680a30ea5) (w 0x166c3f281ef150d 0x3842d488a501a2 0x1bfc14549dd94fa 0x1043a986870612)) (q (w 0x8e42298c5d011a 0x28941b382cb0f4a 0x120c4b788b1119e 0x277406180c503de) (w 0x2294068862b106e 0x1f9419081110b52 0x2360708a7d0b36 0x10b451485e518b9))) (q (q (w 0xeac5108a4b1466 0x166c0628bf9096a 0x30e09684530ba6 0x1f14191896f1449) (w 0x2c2c4bd84b91196 0x30c3d2881b089a 0x20dc159887706fe 0x247a061c2b503de)) (q (w 0x2e8a184c4610956 0x71c42a89e501a2 0x1874236862b1036 0xd9e24c88a5123e) (w 0xd9c159808d10ed 0x7bc24c88a5058e 0x22c41b382b3056a 0xd9c15480c314d6)))))) (q (q (q (q (q (w 0x1e1a163c8b10932 0x9821b3c8cb0b16 0x16d42f78227844e 0x15441a984710766) (w 0x13ac2e381790d0a 0x7bc43b83670d22 0x16d21b3c43f0fca 0x89c2f785f10a82)) (q (w 0x1a142a8835308e2 0x1a4427585c702f2 0xd9c0464227887e 0xc241008a4b0c56) (w 0x30c15a837f0552 0x12e43e282b310ee 0xa62046c8b1058e 0x5ec45f818917d2))) (q (q (w 0xc8404688a508be 0x21dc41b81ef0fca 0xdfc15982b50186 0x22c418482011496) (w 0x18ac1478226811b 0x3ec18482011496 0x21544a18a5c8187 0x9bc53e80ab0aba)) (q (w 0x18ac40d80c310c6 0x22c416384b90f92 0x1c9c25740c3811a 0x234458862b025a) (w 0x1a544ab8556844f 0x206c27580c3027e 0x22c418482011496 0x30e11387e5011a)))) (q (q (q (w 0x7221b3c08d1525 0x1e94194837f92de 0xd9c09f813d10ee 0x20dc0f780c31196) (w 0x30e11387e51162 0x21dc55089c71569 0x18bc5d488da83df 0x15e416181ef1196)) (q (w 0x5ec40d813f0a2e 0x1f1451e87a5021e 0xb2c06888a509ca 0x117c0568bed140e) (w 0x30c06888a514aa 0x12e404682270fca 0xc241008a4b058e 0xf6a046c62b1162))) (q (q (w 0x2dfc2d440c38b96 0x2360468483114a 0x18ac544802b18bd 0x43e3018b7a81a3) (w 0x23b20f7c60718bd 0xacc1424227866a 0xb1e190837e8587 0xd9e2b7852717f9)) (q (w 0x1c721bfc1991235 0x11344bd442d881e 0x15062168844895f 0x6ca2abc11d1015) (w 0x1a4c422883d1436 0x62c52480070d22 0x56c46b883f1096 0x2e0c42486c302c2))))) (q (q (q (q (w 0x56e410847f051e 0x56c0d9cacf1075 0xf5c1e786010c0a 0x11b4237839f0746) (w 0x1cac024840f1086 0x1c5c64e8847011e 0x1ddc231855700d2 0x6ca0adc05f00aa)) (q (w 0x16cc1f941b380be 0x6c44248183121e 0x27320d8c04917ba 0x91441e88f10e22) (w 0x6c21e7c40f1086 0x56c0d983cf028e 0x1ddc2318717193a 0x17c02a872b1042))) (q (q (w 0x2874245414780d2 0x88c175859f0b72 0x214431e86571716 0x1ab416b841709d6) (w 0x1ec424f838d0992 0x242c49a881f083a 0x1a742078843027e 0x11fc427883f1096)) (q (w 0x149c2c488210ada 0x238c4b5857d1092 0x56e3b088f30ec6 0x1ce42d081fb0341) (w 0x103c42141b191c6 0xf94505881e8367 0x9144f441fb8d22 0x15f4410884905d7)))) (q (q (q (w 0x51c1d183e114ea 0x221453c884f158a 0x139c28884e109d6 0x1e544af8135021a) (w 0xdc21e7c845027a 0x2744342846b040e 0xdc634887ef0b82 0x32f40a3c1471121)) (q (w 0x24221ebc56d06e2 0xebc236446b8d22 0x122e5328bc0875f 0x2182026c2590099) (w 0x180c33f42598856 0xe9e03083a68aaf 0x166e1f385c710c1 0x113a2d9c16b1125))) (q (q (w 0x27b43ca856d0e56 0x100626d83290802 0x1004227c0a70f9d 0x100623f884f10a2) (w 0x20f41568be7159d 0x211420788430802 0x2b3c55c89c48803 0x1d5c165865b093e)) (q (w 0x20f44af82ad0d3a 0x18f442287ef1516 0x174e207884310a2 0x113a303c49f06a1) (w 0x23cc3b188e30ba6 0x100464e86390ec2 0x10b423f884f034e 0x238c0fb80768803)))))))) (q (q (q (q (q (q (w 0x1e0c1b286bd0e72 0xca43d88ac50f12 0x20f408681351516 0x271406484db0f2a) (w 0x15ec3e78847147a 0x2b3c053801d00ba 0x2bc4218885109e 0x20fc425842d108a)) (q (w 0x10044a9882110a2 0x26ac2a0401d851e 0x100441087ef003a 0x25cc2d98ace803b) (w 0x66400e87ef0b02 0x1de14781a712a6 0x1a440fd83cf0d09 0x742e0842d108a))) (q (q (w 0x7240bc879483ef 0x15b431c876d0dea 0x29e20e4c69106e2 0x27440e484eb0402) (w 0xd3c3e788210a82 0x7dc18b8341107a 0x164200ec01d00ee 0x233203bc8850922)) (q (w 0x4b4076851b093e 0x2a2c3e786090992 0x103c4218885109e 0x306c65e86388393) (w 0x1f3c545878512d6 0x213c421801d014e 0x20820fbc40f110a 0x2b143f4858905d6)))) (q (q (q (w 0x43409a8795071a 0x7ec0bc814708d6 0xf3c0a3c84f0d22 0x2124207888503f6) (w 0x14140fb8851003a 0x4741ed41f78a82 0x252208ecbf90756 0x2142175c4630fde)) (q (w 0x2b141ab8a5f028e 0x2fe4529811d093e 0x2b3c05587cf05d6 0x210c00e8849014e) (w 0x7dc22f8885109e 0x1840b8411d8a82 0x474031883c80c3 0x7442485731042))) (q (q (w 0x20f409f81fa828f 0x5c62168845023a 0x131c0ad8583108d 0x7431c817110a2) (w 0x21140a3811d107a 0x298200ec1b3085a 0x7ec2a0411d8d26 0x20d403b884e828f)) (q (w 0xf3c09a87cf07ae 0x7441d8147025a 0x27e203bc5410a0a 0x221426d884f158a) (w 0x4d43e7840f1086 0x150441d810d025a 0x20f403b8851003a 0x182426486ba82b7))))) (q (q (q (q (w 0xd8c24f86ed11e6 0x20ec19185411206 0x2b1403b8851003a 0xe34084851a82e3) (w 0x114c4fe807b0a82 0x44408d87cf0f2a 0x4263d8854102e2 0x1504442869708b1)) (q (w 0x1ba42fe894a82e3 0x248439b878908f6 0x256c1da84c90d5a 0x20ec226895901da) (w 0x210c03b8851003a 0x213c0848541081e 0x42641e815b02e2 0x1c5c44a887d0eed))) (q (q (w 0x18e42b98c9d1092 0x7220adc8210a82 0x20ec1918541089a 0x1d8447188f3003a) (w 0x2144084815b0ec6 0xa6203bc83d00ee 0x31f40ad41098312 0x1ab451c878512d6)) (q (w 0x20ec207841d1086 0x213c34e881f003a 0x257c0a3885102e2 0x1504282807706b6) (w 0x1de25c87a2803b 0x51e17f862502dd 0x187439d8b0902f9 0x2f4c1418cfd0c2e)))) (q (q (q (w 0x20041c5812b162a 0x1a6417f81470706 0xa340da88030566 0x4fc0da415b9006) (w 0x33da0b8c93102df 0x5c4426816f045a 0x6d20b7c2b31006 0x21020b7c16f0d3a)) (q (w 0x1b1c10d4171946a 0x19a20d9c1850dd2 0x80c2f741c985e6 0x720fbc5ad0cda) (w 0xba461e41fb8586 0x14a42bb85da8437 0x2902116c62d0b82 0xa361568389069a))) (q (q (w 0x12ac175c4e10ff9 0xd36426801c85e7 0x2d5a0adc15b0039 0x7721a7c48d0982) (w 0x2f320eec44d0afa 0x143c0fb4365889a 0x1a8c5278b570a22 0x200c00189d10b82)) (q (w 0x12ec5ab41f78c92 0xbfc00e4371895a 0xe361ff89d885ff 0xf3e27084eb16ad) (w 0x72c21789b70bd1 0x1e4400a43d7887e 0x29463243ff8f5a 0x2802035c06b01f6)))))) (q (q (q (q (q (w 0x120c45444018966 0x1abc0c389bc881f 0xebe25a83ae830f 0x10b613782a910a9) (w 0x34a227c63d0ded 0x26244a040d389c6 0x11b222cc64f09e2 0x11fe24f86550a7e)) (q (w 0x23bc14b821f031d 0xf041ec418f84ca 0xe9c0a685b4843f 0x96c2c48be300c2) (w 0x113434e86cd0556 0xc5415f8bc0829b 0x198464642bf9506 0x12b61bb81a0874f))) (q (q (w 0x139426f83af001d 0x131e20885b48977 0x15f4245826f057d 0x1b341bc8be30bde) (w 0x2e1a288c44d0d3a 0xeda294c57d0786 0xede2e8898309ca 0x14fe1de84e50869)) (q (w 0x3c26f84ab0a31 0xedc2f785b10a7e 0x30341a0833d00fe 0x1d5c1d3814106e6) (w 0x1a7425086370012 0x5342268529001a 0x8441db85ee80ff 0x1a74606833d06d6)))) (q (q (q (w 0x20120a0c637089a 0xeda1b9c24f06f2 0x11342f7851103c2 0xede34e83890c6e) (w 0x84426384bb1211 0xeda25dc6cd0d3a 0x18dc34e814106e6 0x185c24543739372)) (q (w 0xd042738a2b0d0a 0x5dc3cc43b78c6e 0xdcc10884bb057e 0x26e431b86cd074e) (w 0x113429483b7001a 0x1fa15fc69d029a 0x1a741db82bf0282 0x1134294814d001a))) (q (q (w 0x50617484ac80ff 0x7fa03fc2ad00fd 0x12ac5fc414d84ae 0xefc0f342bf801e) (w 0x241ab89cc83cf 0xafe1d582bf03ce 0xeac15f805f07b5 0x123429142bf889a)) (q (w 0xebc15f43738a42 0x4fc146407f80fe 0x640ee839706ca 0x19f460883f9002a) (w 0x77634e86310682 0x7744e680a70a05 0x21842e18cb8857f 0xb2c156838486cb))))) (q (q (q (q (w 0xc5c3b188e30cb6 0xebe31e89ed0c72 0xd962b689a506c9 0x10a41b283af14f9) (w 0x24d4290849f0992 0x1b341478011027e 0xafc031844d0d3a 0x7842da401183ba)) (q (w 0x1a744e9801080c7 0x7762db86f88023 0xe42008c07f0021 0x4405e828f016a) (w 0x16c4508401180fe 0xcdc606833d12ba 0x4fc1f2407f87ce 0xb32008c69d0022))) (q (q (w 0xaac49f407980f2 0x7f60fe827e857f 0x11bc07889290735 0x5b4560427f8c56) (w 0x16242a3806903b2 0x19c21b2c2a504b6 0x172c2f743af84de 0x2c242638461076f)) (q (w 0x29943ae81711336 0x284055826f0542 0x2f7c40182a3109a 0xde43ae836d146a) (w 0xebc17d837b0906 0x2ac057826f054a 0x1b243ae41718142 0x5c405080ab0906)))) (q (q (q (w 0x5c600e80af06ca 0x11842638a65076d 0x27941bd8379109a 0x266c5ef8b090d92) (w 0x1dc451a862b0ce2 0xa9405580a106ca 0x440b8880704de 0x15f403f4171803a)) (q (w 0x1fe1a0844503fe 0x5c600e8b1502e1 0x85447d813b00dd 0x2574606807f132e) (w 0x15244ce8615066e 0x19b42628669067a 0xab434c8c0d0b5e 0x1be0b882770c46))) (q (q (w 0x16240a2806906fd 0x25742d7806f0556 0xcf419b8699181a 0xa4057880280df) (w 0x1fc457806e80ff 0x31c459406f867a 0xa86014889a83ff 0x264424980a11775)) (q (w 0x2574300860b0592 0xab46568383074e 0xa9634c806f057e 0x304560849317f1) (w 0x257405082c901b2 0xcfc65681330706 0x3062be8699055a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734915701146394773334972493348868),(1,140204712976574),(2,1148524020133863584),(3,1823994134176776196),(7,119860593524869),(8,15101075639),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1474612),(15,10920940888539839766533),(16,178125984538633),(20,2072663),(23,17047003262),(27,886454532439467932373360123908),(28,886463599641382996314285588558),(31,127557309071495),(35,882798446905458823),(38,102266460979345),(39,140202833838287),(40,9408979023550479835298),(43,51177428023221085351112044226535464966),(45,127557309071505),(48,8560320675682782093445),(49,1135037413527748783),(51,4612154448317998604329),(53,8412431456273702166628),(55,1144053406526595255),(59,1013431975908974737),(60,633902377658380191307486478496),(63,16980041891),(68,140202431144134),(70,16912916604),(72,262472003489930288054682533909),(74,11806479192864883712017),(75,906280312266833333302367469606),(88,107765093073077),(91,115465919361883271307444302),(93,38085258972469627871150124),(96,626473226265393394670493950114),(97,981893583572369541),(99,17046683745),(101,9372081014208897974367),(102,67),(104,101167217582213),(105,9224385467181551575197),(109,1491011),(110,1876188),(111,15369732311),(114,9003056068993060733037),(116,3837341632337058996253),(118,1013431975908999325),(120,14765432979),(126,28412044404934395033804826),(127,126035128849273409461723177),(132,1396172513494884393),(135,138001058799780),(139,711654512695975969),(142,1148524020603625632),(152,936835043887792261),(160,4686036004056255078429),(162,77380624464302782478155950),(163,9334921797192333533346),(164,16376324229),(165,1612345298226036774),(166,1153049061714567341),(169,12953346100),(170,140200686117036),(172,1008928926440464542),(173,1139528366421622836),(179,8265145769249180598430),(183,963876435277455446),(184,12953509940),(185,851237508540252192),(188,140752589668497),(189,1040455223410835663),(190,1026915284316102788),(191,127008694264004),(192,1026919682631049348),(195,130868618329269356340879401),(197,13208332683068834127879),(199,51509735027119074660969479674926350340),(201,29318849481636657039179805),(203,8560329682331811217570),(207,819750800968704134),(208,1711437685778645052),(209,1035923583082487942),(210,1035927981531652230),(212,13208337187768711503919),(213,4686035998006323879967),(216,126035202730826948493983789),(217,130870057143776410199203876),(218,123158255804585),(219,623988277804270929959900651660),(220,16980304068),(221,1153060607593316540),(222,14020088513049668362285),(223,140202430685341),(224,11363649245956354228265),(225,134155117150365),(226,38388006895667805359087654),(227,1099002016485884061),(228,5192923331761572830935764128243874),(229,1153045214430617760),(230,7637744768021773295752),(231,139103322210464),(238,1076430138319372350),(239,1769972931565568044),(243,127008694198468),(244,127557241979016),(245,127007553274052),(246,1573027),(247,116010826244260),(248,102266259734690),(251,633902378470208089878615564374),(252,114859759342613973703311405),(253,1148524018724503604),(254,11363685274753373151252),(255,17047486590),(256,1843405),(257,105016045478050),(259,1153052362061512877),(261,1135030266232430748),(265,130302598054029),(268,886396201694690895436865437737),(269,11363757329598631878676),(271,1044949476652384391),(273,1720444885033271343),(275,14094708658023879335967),(277,238048428613685),(278,9408879935012090527912),(280,1153051262549614759),(281,927846537203146886),(282,9408979023552426246306),(291,32038895664264827462058000),(293,1035953271506542656),(296,106115490029728),(300,633901471001066607665733009607),(307,1387141674538803220),(308,1335399),(310,4501446954581060010003),(318,11363649242107862130708),(319,990891434898112646),(320,16980386007),(321,103366442524836),(322,9408708773487171616928),(326,5192905994554511962463921920819360),(328,123709488013469),(334,8412706195644597207197),(336,139103255052384),(338,628950013001435376944906879138),(339,1049456374747553926),(344,25233776741),(349,15237452002731508555814),(352,1148541614467727558),(353,1148524019999588512),(354,1071984270166909094),(355,3837215531546687299601),(358,9408884439711967797410),(363,1711436584052023325),(373,1148541614803345601),(374,262462633392378466706752110620),(376,869298643609600157),(377,140202833830081),(379,11806208965891655467037),(380,1139514621251829917),(383,139101174472756),(386,1139516819469754525),(387,981902929958592674),(388,15101288629),(390,9408978992213727133853),(392,2150170653798176453410861072367660),(393,1876131),(398,12953346088),(403,14093884496544365289527),(407,1720444882952609823),(409,314473646274736963223181254703),(412,869299742987010207),(413,1148524020670759074),(417,13208364209916567396422),(420,1148522920622260386),(421,9445881497455267430559),(422,869298643609600052),(423,9335056925524334592086),(424,572025879132864572),(425,864796144030818462),(426,16980385997),(427,1035950524204638342),(431,8301791526421677801502),(435,59380540940356),(436,1724948479962562591),(440,9335065932723589333078),(441,1153045214363517088),(442,11437445230550093045801),(443,3121256),(446,1153061707440578720),(448,4538191810197216223264),(454,1711436586065436741),(455,3837215530447175655441),(456,968354193227153462),(458,93394205601230858849075253),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(464,74357940935342691024519315),(466,127008962781399),(467,42540285907390561996526975170991423650),(472,8707894651364148945029),(476,1396185707835744309),(477,1468220762757849094),(485,1035945575865442438),(487,9408852910117939150934),(488,14020390286112150470763),(491,7707949544813748452698892367011962),(497,16980345047),(498,140752589529248),(500,923326993851793540),(502,14765449378),(503,932334193106534532),(505,140203236311206),(506,986377388634980484),(507,123705862897680),(508,119860593524899),(511,9076811512392852275335),(512,986391683225870493),(514,1612349146651205670),(516,58830784634918),(517,16376283341),(518,123160067760224),(519,125359358771287),(521,1148557008704037033),(522,130857387729111),(524,13208337187768711651407),(525,140203236565190),(526,123708817023136),(527,16980385949),(529,15101100189),(534,12282405028),(542,932352885542494341),(545,1396185707835744306),(549,1445725305683058743),(551,4686036004055584063548),(556,631415919036265032420110344324),(557,1783494729120989230),(558,9408839394919600980130),(563,1008886589873487959),(564,17114521807),(565,140202833854684),(566,1802436),(569,11806208975238309601309),(570,16846323932),(575,881451090740431394915221938217),(580,986376289995956364),(581,609138741132487128346504085672),(583,9298167931629485858972),(584,140204712845519),(588,14765711541),(589,421967749342159461738577318738276605116420),(592,9445746393866908999839),(596,262472305979671133941301526556),(598,572025879401398332),(599,17114603679),(607,88517128732700),(613,122408425186410819356295234),(614,1144031963700273247),(615,1157548262489571424),(616,1108013067185807526),(644,77380661294713593186762816),(650,1108007568822427783),(660,127008023117957),(661,15436906723),(665,1153045214363123871),(668,15369732306),(671,8781663607213365256334),(674,1387177408666705956),(677,633902075611568394063201288385),(678,1044961019712307332),(680,1153061708313116883),(683,9445881518900643741918),(684,1153045214363574432),(685,1148544913472233662),(686,623995531359238163929329189020),(690,1071984270166769830),(692,13208364209366676987945),(693,106115490029732),(700,1135012671898640540),(707,134705074331846),(709,15237582609869884022815),(714,123709890871459),(715,1157565308946088000),(716,933445177628094913627862581301),(717,77380661429848523801231567),(721,1639370194458083372),(722,2150098843603716459575852614696964),(724,138552894587004),(730,1135037413527748780),(732,314470321470415540720478142508),(734,1013431426019033128),(735,1648386740299874350),(741,14631444613),(746,9335178535360335151292),(747,8302025738897511932049),(748,9408947491206262562978),(749,609138438975003871658447847592),(751,68009198625297191075578015),(761,609138438975003871658649239729),(767,32039854985043497856811012),(771,995365345026703420),(772,1720444885033271358),(783,139103053660256),(801,468400752277356552),(802,9445881521098123124919),(803,11363649242107862032389),(808,139102583783488),(811,1711437685778645084),(814,1153045214095073440),(824,106115490029746),(834,1153061708313116862),(835,963869838073380998),(836,7261734061884462672133291944763462),(845,37389060891150720877375522711272226871),(847,77380661164109754017267869),(848,1787965337157812228),(849,1148557008704381135),(850,1751958533056086060),(851,4611978786491718869024),(852,3514711),(853,1544804497485185079),(855,3547445),(856,9445602263833815408807),(857,1035946124010438823),(858,16980295843),(859,3219733),(860,1153061707910340784),(861,123709958095008),(863,15385147558008279416877),(864,9408852893623519715490),(865,31133566403654604560826376),(866,93997782959210404992327709),(867,3547433),(868,106115020095621),(869,123156577312808),(870,16980385985),(871,1819512527466643500),(872,1842030525603495980),(873,1396185707433091110),(875,3416373),(876,37783433305389451108974621),(877,968354193092894783),(878,163284389765161),(879,77378373745327715944538272),(881,3137847),(884,3547447),(885,1711436584052072507),(888,1098979476296319037),(889,9371954918371362455710),(890,3547457),(892,572025879535616062),(893,1026940575633997924),(894,1108009217821393103),(897,3187015),(899,227052842532902),(900,14942340130748496445506),(901,12728730841903350251586),(902,126035128804232467466305562),(903,1878068121400131634),(905,68009198580256246999523472),(906,8264852992934283845665),(907,1876115),(908,8302016736099391078502),(909,12148088992),(911,1026938374059794518),(914,4685941404820822024209),(916,80273342496875),(918,756685010740740136),(919,17114833101),(920,14056855885013754445856),(921,3514721),(922,1026900988382969956),(924,3416421),(926,101165807419408),(928,3383655),(929,9334921801041160978591),(930,1052338497703708889209842769924),(931,2941239),(934,864771401797632064),(936,8412679160296561352741),(937,1134987379439861884),(938,1134987379305578550),(939,77378373745326616365777056),(940,1860053722890649650),(941,1143994578694602878),(942,963850593599782998),(943,819735405523927094),(946,11363757328498919055401),(947,11806479192864413949969),(948,120958561304708),(951,1035908187637710950),(952,1008886589873487968),(954,37783433354935644885319712),(959,1004372544281444414),(960,11437553318590417354790),(967,140752589668557),(973,4612172464368527114300),(981,11806488200064943783967),(987,32947139744644019507281964),(988,96718751479049957876768785),(993,139100570427549),(997,15503482966),(1002,101167217836179),(1003,711649014467035166),(1009,9445746390018014355616),(1012,9408974512256620175567),(1014,1148544912331382946),(1016,4612235510912603635741),(1017,1445725307562344510),(1018,128107534672053),(1019,4685909879623765975069),(1020,135802304004277),(1021,105565398270016),(1023,14020556928097073471548),(1028,1157564205609975989),(1030,11806488200064071442464),(1032,126459138875433),(1033,13134545706772720951337),(1034,125909316911319),(1035,77380550686333686760472748),(1036,1026943871617933408),(1038,140754468380829),(1044,468410099401359392),(1056,12282003542),(1067,238047958835238),(1072,77380550686333686760734924),(1075,38387231988294922868613149),(1076,14093884489946423107615),(1082,77378373745326614956474527),(1086,15503990919),(1088,1013430876330262687),(1089,1148557009711014095),(1091,13909308957866978517030),(1092,1134992872366907445),(1093,1950115267191676969),(1094,140202833338525),(1095,15369633928),(1096,15369773192),(1098,15369773189),(1099,77078356151936474907369655),(1100,108314177585284),(1105,886461786031288140784654999584),(1111,1139516821281816738),(1115,1139514621721690274),(1118,77078356052834191414673567),(1122,1148541615004549255),(1124,9408947493955041632418),(1127,11806208974138932191261),(1128,123159665098806),(1129,4686036001856560750623),(1130,1720444882952806462),(1132,5111711973284187490642955926216848),(1133,1148536116574019782),(1134,13909313462567795351590),(1135,3383607),(1136,14093884498192760234015),(1137,3416445),(1138,16980345042),(1139,15385147558008749203492),(1140,8560329699923728597126),(1141,115463853326540416284606519),(1143,170428463505461),(1145,3383679),(1146,127008693616775),(1147,38388006873161902185701407),(1148,8859074590),(1149,16376283269),(1150,2056325),(1151,127008694296791),(1152,9408979022452780179644),(1153,38388006873149807557795872),(1154,2576175536713955090868480648921148),(1155,106113677393950),(1156,140752589668572),(1157,15101075613),(1158,11806208974137992667153),(1159,140204176105638),(1160,16980386011),(1161,2287643992259098345492),(1162,1396172513025105961),(1163,101709120978984),(1164,250083535267882063511752671273),(1166,9445881522748867313852),(1167,14765670581),(1168,14093884498192558989367),(1169,38388006850631808615440413),(1170,1035953273654026336),(1171,2398346975799809400861),(1172,14765301893),(1173,8523125425466923597956),(1174,37781330218939061262123040),(1175,1148555359436914881),(1177,9408947485158948569250),(1178,140752589652128),(1179,6247244621162348395399592877989894),(1180,1153060609606779068),(1181,262470492037476332793191841836),(1182,103366442524819),(1184,968383332164452484),(1186,9445881489759491457183),(1187,3088693),(1188,116009349562505),(1189,1396151622304153631),(1190,139652406214782),(1191,963872030854643752),(1192,16980263069),(1193,101708449873960),(1194,127557107761288),(1196,15101116585),(1197,1679517),(1198,106115355779234),(1200,963858837386477632),(1201,8560158546095726952584),(1202,88521222914112),(1203,88521222914078),(1204,123709756670111),(1205,3449209),(1206,3088705),(1207,2629736),(1208,127557309087913),(1210,1720444883154198590),(1211,445705566861856298027951841309),(1212,140201625657503),(1213,140202833739935),(1214,9371806280889343991966),(1215,16376365203),(1216,9335092958717722132648),(1218,77380550686333686760734917),(1219,1148544911525945506),(1220,9224371956933029240979),(1221,8412544059460740776068),(1222,106115221397640),(1223,14429487134),(1224,9335151500565344010402),(1225,869295894495019144),(1226,19647332235249081842450464),(1228,14020088513049399828509),(1231,121509860581509),(1232,1711489367120257146),(1233,123708883902597),(1235,16980263108),(1236,4095636594410358423596),(1238,15570935944),(1239,274854729019115366590001463342),(1240,11806488217657465503775),(1241,9445881522749001547998),(1242,38388006895662307465281567),(1245,134154513055837),(1246,1387141674270367780),(1247,1035953269224841246),(1248,1396149973036736550),(1249,89464348029142593159110694),(1250,123708011643016),(1251,1135033565236396137),(1252,140752589668545),(1253,1396185707164516383),(1254,15101313217),(1255,77380034150470326601253037),(1256,140203236532443),(1257,140752589643969),(1258,140200551833772),(1259,140204712960220),(1261,140752992198832),(1263,9445602264933327036576),(1264,9297987763452651798652),(1265,8781663611061588770958),(1266,1098979476296319149),(1267,106113677393948),(1269,792721505079378056),(1270,572025879132880958),(1271,9408947493956786569375),(1272,1396151622304055327),(1273,9445881522749001547966),(1274,170427993727014),(1275,881482829618542753614930550825),(1276,38386863053417298511790111),(1277,14094467253),(1279,139102315258013),(1281,11437274089915827929119),(1282,123159731798112),(1283,12349415584),(1284,7084252354570109820981),(1286,139104060448956),(1287,126038633730647414276530217),(1289,16376324292),(1290,14093884496542821785631),(1291,1044962121035686024),(1292,1153052362061488304),(1293,14905446628856175190060),(1295,981897982156128310),(1296,114362498031749),(1297,515036253764817218455659315232),(1299,2576128490155799620174094575067180),(1300,140752589545631),(1302,103366442524832),(1303,139103657705574),(1304,38387896201692564555038751),(1305,127558449922184),(1306,125906363785349),(1307,9002839869819446362245),(1308,14093884498192089145375),(1309,92367298945064),(1311,9445746396066401747101),(1313,12349341829),(1314,9076843046387410083975),(1315,2576128491667288936085707345477676),(1317,1135026966690889852),(1318,1022420481855627428),(1320,124806919266468),(1321,15100780677),(1322,14430011573),(1323,77380661420849018577494191),(1324,127558852305022),(1325,127008962699430),(1327,38388006873161902521286687),(1329,10671390774),(1331,13208364209916567396390),(1332,1044962121102721159),(1333,117659959279749),(1334,1157548814124908680),(1335,123154161467422),(1336,1711437685778513980),(1337,9408879935012828684450),(1338,15101100201),(1339,127008694124680),(1341,633902376256405123706484179104),(1343,134155184332996),(1344,42540468463944062138338641748566548644),(1345,1135011022027219100),(1346,118208774717480),(1349,14093884498192089227295),(1350,9297978754048064987190),(1351,981897982156013608),(1352,93701196901652660139024439),(1354,14093884498192089202719),(1355,9408884439712974512304),(1356,1139537163991171100),(1357,8560329705973257527465),(1358,238048428613682),(1359,4686035992508094652447),(1361,77078356052853982623973535),(1362,1153061709319733421),(1363,1396185707164639263),(1364,127556637491333),(1365,468407350286786580),(1366,1724914395572043808),(1368,468410099535675424),(1369,3837215530447645442077),(1370,4685941404821627338783),(1373,9445881513402145570985),(1375,3837215534296405893149),(1376,1044935729736646788),(1379,8560253110688288637014),(1381,990891434696556676),(1382,100616589312040),(1390,13134568225872583925796),(1391,126035128867289459990429732),(1393,9445881522749001416894),(1394,1098981675722277045),(1395,1035953270835454006),(1396,1008926177124515936),(1397,14020088505352482988085),(1401,108202698242201285109932073),(1402,14093884489946423025695),(1403,140202162667727),(1404,981897982156210240),(1405,1396146124410396679),(1406,1144034165945630846),(1407,115464222261428487545389103),(1408,9408708775685859311775),(1410,208924121587772),(1411,127557308579973),(1412,14094344325),(1413,14765277343),(1415,127008492937426),(1416,995408230879887496),(1417,20771682440423528494610438377968091180),(1418,139101174423733),(1420,586853704731351957705168593062),(1422,9445746381771073061040),(1424,13134568226422474448964),(1425,1720444882952659003),(1426,65894242622850078675615876),(1428,1071986469256954001),(1430,140203236540631),(1431,134155184300228),(1432,13135104156977221902372),(1433,11806488233050628382752),(1434,108312969494662),(1436,1148555359436914878),(1437,1148557009576755388),(1439,9408947493956987895931),(1440,9298258014618626179228),(1441,11806479192865823432736),(1443,139099093852317),(1444,633902378433319108630298624204),(1447,6198808639032118452264),(1450,140204712566957),(1451,981902380337037398),(1452,9408947493957323702462),(1453,57178765844530),(1454,1860056471401144375),(1457,1071978770998018190),(1458,13208332683068297371689),(1459,57178765844533),(1460,15503966423),(1461,1044962121573073032),(1462,127008023117960),(1463,13134550211474074664996),(1465,1153051262079860905),(1466,1616826354777866278),(1467,756685010942083112),(1471,14429888645),(1475,127557309087877),(1476,123705863176220),(1477,1720444885033402462),(1478,9445881521099197178046),(1485,1396172513025081351),(1486,1148553160413692102),(1487,14020088513050138124341),(1489,108313439436965),(1490,1153045213557817503),(1491,15369691343),(1493,633902378359595182179548192902),(1494,92369648123944),(1496,633901773896676344572874629252),(1499,140204712665245),(1502,968366287855058984),(1503,13135149190774271000644),(1505,981897982155915292),(1506,101165808361605),(1509,1157564203729944616),(1511,12349341831),(1513,103366442524850),(1514,73753182900152591254454440),(1516,11363649248705133297709),(1522,140752589668512),(1524,2547816),(1525,1144040764491153513),(1526,9002898420463295701126),(1527,1153061707239112879),(1528,1153061706366836926),(1529,1013431976714690720),(1532,1802373),(1533,16577691858),(1538,135255434215631),(1539,1148545463832297679),(1540,604186074354943536044875022504),(1541,1044962122244219013),(1542,869299743725289634),(1543,9445881514501254799550),(1544,1153061707440578750),(1548,8523251547150365376678),(1549,1876178),(1550,1876183),(1553,1139548160517439645),(1556,16980386002),(1557,2398355985748178911264),(1560,11806353092076257116189),(1561,1108007568553951367),(1562,11806353092075787255839),(1565,13909417045358889328681),(1566,1387141674270367764),(1568,11363487112521276694548),(1569,16980304077),(1570,16980304029),(1572,1153045214430601409),(1574,572013781887410217),(1576,711647912471830561),(1577,9076843046387410395302),(1578,14020097521897922011165),(1579,14020088513049064284205),(1582,1013406682913554568),(1584,15503843494),(1587,74357719601440902302277839),(1588,4612154428526923341853),(1593,8560325195776425787526),(1594,139648648118398),(1595,109412279795844),(1596,1035927981732978822),(1600,1396151622304178207),(1603,105563787657280),(1605,9445881522749001294014),(1607,9408979015856448610466),(1609,9408979018605227597986),(1611,1044962120431427623),(1618,9445795942808659026095),(1620,127557309087879),(1622,1139516820879065248),(1626,1950128462002315317),(1628,126459139391593),(1631,126459139350633),(1632,1153060608063275196),(1635,1139532215585407016),(1636,16979828883),(1638,15504023716),(1639,67405252188283597323616392),(1643,1139516821281841314),(1645,7674732831760427630725),(1646,11437553313092724973609),(1648,122406174444905658178387972),(1650,16980566241),(1651,16980385952),(1654,11363649245956488470569),(1658,16980336836),(1659,12953395366),(1660,1153027620231151785),(1662,1144019320927789214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724502 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257406cc2ad0705 0x1bc15280c10c9a 0x114404040c18d32 0x8dc2f881010082) (w 0x15f42e2819d13b6 0x30412780d88103 0x32b2060c06f0d32 0x20612786990102)) (q (w 0x20ac44e875115b9 0x18e43b187390906 0x2bc65c8a2f0542 0x2d5a06cc8af0102) (w 0x11141e9848319ea 0xa842f585ef0876 0x676014889c8203 0x20ac33a85f90381))) (q (q (w 0x16dc0ce8483114e 0x1d8435788f30202 0xa8426686390eda 0x3642ce80a7015e) (w 0x1a6400880811972 0x22bc12782cb00de 0x122a040c1710182 0x17ac306861b055a)) (q (w 0x18842d389811812 0x5c413b80810b06 0x93c181806f0d32 0x33da037c0c1115e) (w 0x304457806f0322 0x220450f406f80fe 0x2062fc8b9e80ff 0x2b7a060c127036d)))) (q (q (q (w 0x3660af873908fe 0x9ea080c1150f2d 0xe8c54740818102 0x6de21785648323) (w 0x1592031c0630bd9 0x267a0e0c5c30792 0x23ec5fc8619180a 0xa9610885b4846f)) (q (w 0x2baa15fc2dd1879 0x173460742c991c6 0x8ec48c85a2866f 0x1c244d7874b03b6) (w 0x19dc24384030842 0x29c45828b9f1242 0x18f40c3877d0f12 0xb74132828f01b6))) (q (q (w 0x6cc57d805683b7 0xa3c06d86e90d5e 0x70a02bc15f04ca 0xc8c0ed41c388c2) (w 0x8ee5228a6883b7 0x2c920edc65303b5 0x2d3c41b433d801e 0xb8c3dd433f904a)) (q (w 0x81403a436590d6 0xc9a042c08b010a 0x5419e42058dc6 0x18f410283b8867b) (w 0xdb619086a6840b 0x1a9a1bfc4b912fd 0xeac63943af8646 0xf262628bf8876f))))) (q (q (q (q (w 0x239223fc4df151d 0x331c49c44878962 0xbf617e801c8917 0x14cc20e8ba5151d) (w 0xd7e1ad87cd06be 0x26ca249ca2d0039 0x18bc27b88db0856 0x12ec028848a8977)) (q (w 0xa4415862f08be 0x122e3f5868f0c92 0x2dda263c45f1681 0x144605183db015a) (w 0x1a840c6841908b5 0x2e6c0a583430a16 0x1dac37487410e66 0x26404d876d0ec2))) (q (q (w 0x32e42938aab0c72 0x209c1da83c31062 0x20bc1748265094a 0x1cb42038bf88833) (w 0x10640518511015a 0x295400e84c70c4e 0x1f3454781130746 0x141426484fb09e2)) (q (w 0x106641c883701c2 0xc5c22dc22b0ed9 0x180c65c86830c72 0x29545098c1d003a) (w 0x1cb2263cb690c5e 0x117c61980a30756 0x106434984c70c5e 0x117c57b88390916)))) (q (q (q (w 0x193c5a044199072 0x120c415448b8c2a 0xbb220cc4190a23 0xa54477865904d6) (w 0x1d04202818d1522 0x1d8c3b086e911c6 0x20bc65c86390eda 0xd6c419859d0b56)) (q (w 0xc5c3f5845d03e6 0x16dc49788310d06 0x1a4c317864f0cfe 0xa76296829c831b) (w 0x5d410a80eb0585 0xc043f5829d105e 0x1fac22e801d04ae 0x6343278465093a))) (q (q (w 0x3ae3d78bb7106e 0x116c31c80df1971 0x1a0c497831701d6 0x37e31786930c9e) (w 0xc04036813301f1 0x2bda036c7eb08ba 0x1b454785c70aa2 0x1b63d7869301be)) (q (w 0x37e2e384c3151d 0x12044e783cd098d 0x18bc34980df0aa2 0x12cc3f5845d04ae) (w 0x2a3a036c7af00da 0x1b427b84f112b6 0x267c5fc406d8f5e 0x3ae22f8af701bf)))))) (q (q (q (q (q (w 0x144441c841900d9 0x208c5fc8acc80db 0x1b4542851081f3 0x148c27585bc80db) (w 0x138428e418d8a42 0x63421f85bd151e 0x20b434a813f07ca 0x140a036c83900da)) (q (w 0x4fc4e689d307ae 0x1e0c4f688e30ada 0x3ec26d8a39066a 0x20ac51d863d06be) (w 0x208c34e806d0ce6 0x6440bf418d8022 0x14e44848cb909be 0x63434e845f0b7a))) (q (q (w 0x1e3c3bf883682ff 0x5fc036833506aa 0x12843e680111046 0x5fe0c6869d089a) (w 0x16f40bf847f1211 0x19720bfc18d0d3a 0x1a740c6817f027e 0x5fc288882c82ff)) (q (w 0x2b45c38bbc831b 0x15b421d818d077a 0x28ec1f1882a831b 0x23cc0368609106e) (w 0xcd407c41918ec2 0x20b4269849f0322 0x17fa07cc06d02fe 0x14dc29a802707fa)))) (q (q (q (w 0x724089859d0a16 0x2f2c26286230f5e 0x64441b863b0bea 0x209c304867912ea) (w 0x105c1ad87eb1066 0x1d8c39c84d30876 0x1dac399876111e6 0x5fc416818d0c72)) (q (w 0xcd4542402780da 0x20bc31c80f9004e 0x20b4241882b174e 0x9e0c6806d02fe) (w 0x3e63e680a90a21 0x9e0bf882d004e 0x2b40518bf90e59 0x1cb20c8c49f031b))) (q (q (w 0x208a0e4c0a3015a 0x39432b4215959a 0x238c31383a9102a 0x27b43c1856d1972) (w 0x2da4411833511c2 0x331c41b86f3015e 0x9c3398191031a 0x5fc41684d301f6)) (q (w 0x5fc416851100da 0x3962be82c4804f 0x6361c48cd70709 0x1c20c8cbf91759) (w 0x49420084890602 0x2a4415412587d6 0x20b401380f8853b 0x16f435d402782fe))))) (q (q (q (q (w 0x2a3a07cc82d025a 0x3e4271817f8402 0x2b3415c40f9905a 0x23cc47542c38192) (w 0xc8c3b687610dd2 0xbb665c8638858b 0x1ebc412833f157d 0xa46148801c8603)) (q (w 0x721afc4f9151d 0xa4461427384e6 0xace159801c870b 0x72128c2510039) (w 0xa2400e416982d2 0xa1e143801c8513 0x72177c2ef0039 0xa2c00e42fb85f6))) (q (q (w 0xa0e141801c8517 0x721ebc6250039 0x18a400e43eb8c56 0xad615a801c87fb) (w 0x720b6c16d0039 0x9bc00e42a98552 0xc5613b831484df 0x72187c277061d)) (q (w 0xbd400e427184e2 0x5d60ba801c85eb 0xae20bbc1770039 0x9dc0c042b984ee) (w 0xc2e185801c8303 0x7220cc91f0039 0x295400e447f93f6 0x12864f2801c8913)))) (q (q (q (w 0x72263c55d0039 0x28dc00e44e3916e 0x1476526801c8a23 0x2a0a29cca510039) (w 0x27fc00e454184ee 0x1526572801c8a8f 0x722aecacb0039 0x2c5400e457b8d0e)) (q (w 0x16465aa801c8b03 0x722d7c7d50039 0xa1400e45b39612 0x17163fa801c850b) (w 0x722e8c8090039 0x2dfc00e45d397da 0x126624c801c8bfb 0x720dac1b50039))) (q (q (w 0x262c00e45ff903a 0x188638d801c8c2b 0x72312c6c90039 0x1b0400e4629946a) (w 0x1936551801c8c57 0x7232ac8bd0039 0x1f0c00e46618ff2 0x19b6338801c8cd3)) (q (w 0x2c62338c27717a9 0x2c400e467584ee 0x19f6378801c8163 0x722efc5df0039) (w 0x15ac00e448f891e 0x1a1e5e9801c8ad7 0x72078c0f10039 0x9dc1e8468f927a))))))) (q (q (q (q (q (q (w 0xec61d8801c87a3 0x25da350c27711b1 0xc2400e46a784ee 0x236046801c8613) (w 0x72087c10f0039 0x34400e41ef83de 0x10b6216801c81a3 0x720b7c16f0039)) (q (w 0x51c00e427f84fe 0x30613b80c0803b 0xb0a0a3c2770a99 0x41c119427784ee) (w 0xb0e116889e8467 0x1d722a6c0111135 0x2dd42b446ad979e 0xbd414546bb8312))) (q (q (w 0x1cc462a42f584e2 0x238c04046bd894a 0x14c449640818dae 0x18f419182650eea) (w 0x15bc43886c185ba 0x1b241d7886e8d93 0x2fac34e810d138e 0x11ac484851b090e)) (q (w 0xfd425584df01e2 0x32fc1d183c5060e 0x2dac51983df15ce 0x11342b6845f1122) (w 0x1bc6273846a8d93 0x2f41478bf90721 0xebc43840b5816a 0x146c460869d021a)))) (q (q (q (w 0x137c22686f11212 0x22fc05a88ff10be 0x23fc22f8419090e 0x117c5fd86fc816b) (w 0x2f405a8718817b 0x9a41cb40b58402 0xffc23683ab016a 0x80422f846f0c02)) (q (w 0x137c049849c816b 0x180c37e80b50032 0x117c100846f0c02 0x2f61dd8af2816b) (w 0xebe34e825b16e5 0x1b2429f833503b9 0x2e401d80410fbe 0x217c23883ab0ede))) (q (q (w 0x2d425b88bf1182 0x5ec234844d0146 0x18dc1de84e50b0e 0xfba01dc45f0dfa) (w 0xef42c3845f11f6 0x139401d80ad04d2 0xba4244403b8146 0x18e43b188e30cb6)) (q (w 0xf6457e856d0c7a 0x2f0c1cc83970582 0x542ca800f1496 0x12e4051844d0076) (w 0x127c25b84ab096a 0x2bca01dc45f016a 0x1ba43a082930bf6 0x1ca05ac76d0ec2))))) (q (q (q (q (w 0x4ec17d82130762 0x15ac01a85390266 0x5dc312805f075a 0x239c3b1413b8566) (w 0x33b20bdc2e90c72 0x12ac57c41dd928e 0xe944374213896a 0x180430882888583)) (q (w 0x2d60c480b4874b 0x51a1d8ca431081 0x15cc56380c90056 0x18e42b6871f0aea) (w 0xb6c615402b9056 0x100c2d1414784ca 0xeee16e865b173e 0xffe143861d1835))) (q (q (w 0x121e43582b30c4e 0x123a24ec49f0831 0x25244e280451622 0x1c5c09d8c1b0eba) (w 0xbf417f83a901ba 0x21ac40182b3090e 0x6343a188748277 0xb6c3dd418d8d32)) (q (w 0x121e16e899485fb 0x80e4f982030bd5 0x9f44098025006d 0x200c142402584ca) (w 0xc5c22d802a806f 0xac3498a7a8057 0x1c7a01bc803006e 0xb0e41585730586)))) (q (q (q (w 0xd1401b802b0699 0x15b4540402b9006 0x844104802b16ce 0xdc1a6836f06d6) (w 0x200c18b8155068a 0x229c08e802b851e 0x84642b876c806f 0xb0c44f86390312)) (q (w 0x1a4c1c4824f130e 0x20ac015828f1006 0x200c1428037114e 0x7bc60d402b914e) (w 0xa1638b86ac806f 0x3ec142862914d5 0xdc0bb88f8850b 0xf742b6896e86d7))) (q (q (w 0x2ac42c8045119e 0xdbc0bb875c86df 0x306c07789490f76 0xdc1d4871701ba) (w 0xa1409d88030596 0xde1fe83ff06d6 0x2161f384410109 0x1db437481091351)) (q (w 0x77444e41098646 0x28642b685770c72 0x13d45808b570596 0x200c2ad89870b82) (w 0x4ee4bc83470d26 0x15cc0bbc2110c71 0x4ec44f81dd8312 0x7ec1a3811d1056)))))) (q (q (q (q (q (w 0xa3209dc8030256 0x216431882ad00f2 0x4ac1a3811d0276 0xb3203cc6931006) (w 0x5ea08ec8030afa 0x4ee2c485830ea2 0x1e40b38bf91081 0x2d5a108c6930d72)) (q (w 0x1914284864f029a 0x5c409d86b90422 0xde402888a5094a 0x442a686931006) (w 0x21ac09987bb0c62 0xab467c83a68277 0x227403088408423 0x15b42b9856f1056))) (q (q (w 0x227c15683790276 0xd04318811d0422 0x186401886b0d26 0x47403080050519) (w 0x1a4c40183410c62 0x1674338400590d6 0x238c13c86590ea2 0xb2c3b687630d5e)) (q (w 0x28645f88b5680c3 0x18431c856d152e 0x2294301863b0c9e 0x17040018b8d070e) (w 0x200c0ee889f130e 0x18641582650d26 0xc5c1a282c316b5 0xac13282b700c2)))) (q (q (q (w 0x2164339880303f6 0x6143a889368057 0xc5c1a28293045a 0x994415887b1142) (w 0x18ec4cc406190b2 0x1840018b8d114a 0x1ba435788e315f6 0x99431c876d0ec6)) (q (w 0x170442c882b0d26 0x78428e85da80c3 0x17ac40b82a5041a 0x56c01b87ed0afa) (w 0x18b42e080610566 0x25843498803130e 0x21ac01581330f76 0xa4c131866c80c3))) (q (q (w 0x1db43748383062e 0x152208ec2b30c72 0x4744ae88c90c02 0x47615986931006) (w 0x196c32f82171625 0x16dc08e82cb069a 0x1d0416b8a6716ca 0x221c3b1876111c6)) (q (w 0x229444e84a50c72 0x2284159815b006e 0x20ac0c4887b1006 0x18444f818902ee) (w 0xac09987bb12c2 0x18642c882b10d6 0x2e3450c864f16ad 0xd1412785c9077e))))) (q (q (q (q (w 0x1c7c161889f0836 0x20ac030856d0ae6 0x762030c86b0d26 0x323c2da820d00d2) (w 0x29cc55d857f1432 0xadc34988030b82 0x60c4fa411d84b6 0x1ba42c485eb0cea)) (q (w 0x22742b786390eda 0x5bc12d82b70d26 0x4ee435811d113e 0x59c31383a914fd) (w 0x5543428bf116ae 0x17ac2f88a190b56 0x1e4349813b0b0a 0x1e6435825b027e))) (q (q (w 0x33dc034804718e5 0x11e08e85850752 0x1d04202818319ed 0x22742b786390ec2) (w 0x227c03c85b7008e 0x21640158061023a 0x18e2002c86b000a 0x4bc2ef402b8e3e)) (q (w 0x28ec16e8350808f 0x18641588251072 0x218a03cc5f90cb1 0x223a08ec7b305d2) (w 0x4be38b83131292 0x4bc203843b0679 0x306c06e871708c2 0x4be25b82a081bb)))) (q (q (q (w 0x4ee00a843b043d 0xfe09d8445007d 0x4ee23184610679 0x5be27e860d16b1) (w 0x138a0bbc3490d01 0x3b20eec663194a 0x37465c40ed889a 0x10a42f2852083f7)) (q (w 0x22c66d8a2100b6 0x21609e8441010a 0x22e51c806d0601 0x2b345d688230f9a) (w 0x28ec31c876111e6 0x1d84479808a842f 0x212045ca3b0c72 0xa410b408580ca))) (q (q (w 0x2cfc32d42179056 0x254c15682db00c2 0x32414f829b122e 0x22c411821700b2) (w 0x1ec28d87cd093e 0x1ebc04284310866 0x18e43b188e30052 0x110401d882b1476)) (q (w 0x28e410a4061827a 0x10c43e688390262 0x12e403b85d709d6 0x1d84479813d00c2) (w 0xec4158a3b0c72 0x13c41c40618882 0x1ee3488c1080ef 0xd4425384a3144d)))))))) (q (q (q (q (q (q (q (w 0x90c18b807b1072 0xcfc08d809506c6 0x105c4138833104a 0x1bd401480270f5e) (w 0x20ac51d86390eda 0x18603087930076 0x21609c869d0395 0x2fca045c0610972)) (q (w 0x28543e684ed024e 0x1dc04ac8250c7a 0x23cc03084b90116 0x20ac51d86390ec2) (w 0x254c24940618076 0xd8c4e582cb05ba 0x1ba419481150306 0x1e243e685650dea))) (q (q (w 0x13b4217842903f6 0x13c41c8bf3012a 0xec4158a3b026a 0x209425c80610ada) (w 0x60c4e5821480ef 0x1e242b286e90262 0x10a441c8a8b03f6 0x13c3e6842f0862)) (q (w 0x110409b85d70a36 0x28ec41280770f26 0x1842b6803b1056 0x1de25c80850972) (w 0x248c19482391445 0x21409687cc810b 0x212045ca3b021a 0x146c27687cd0222)))) (q (q (q (w 0x9c412833f0116 0x28ec21f804f1072 0x1ebc01d882b0052 0x29c0cf408b80ee) (w 0x297c4f187cd00fa 0x261401e88390a1a 0x3184412833f0fd2 0x3741df81e714ee)) (q (w 0x20ac51d8029004e 0x127c03b856d0076 0x7ec2e1843f0116 0x194350403d80c2) (w 0x3cc07a8277041e 0x64428184970612 0x294c21181350a36 0xec4158029089a))) (q (q (w 0x19cc013803d0b7a 0x444226808480c3 0x1ebc01d882b1476 0xf428280f880ef) (w 0xa419f80770f9a 0x2094030803b1056 0x13840bf4061804e 0x16f4030883908d6)) (q (w 0x186365803d807a 0x1bd403bc8cf1509 0x1f6030882b0eda 0x18e429880dd105d) (w 0x129416e88e700fa 0x1da03ec03d105a 0x2a43e6807d0dde 0xf441684a515d6))))) (q (q (q (q (w 0x209416e80611056 0x14541fa406d80da 0x12cc278864f1312 0x2bdc4ad80eb151e) (w 0x20ac317845f0fd6 0x1b43d7807780c2 0x13cc1af406d9072 0x216269832e80fb)) (q (w 0x20940d580a90f99 0xf4416806d004e 0x1cb2036c0611056 0x117c05680a30b66) (w 0x1b4030882b0117 0x20ac5b482ec80db 0x72204ac0dd00c2 0x142c21b82ed0a52))) (q (q (w 0x209408f80950992 0x20b4252802701ba 0x25ac030882b007a 0x1b43bd87330ef2) (w 0x209419487cc81f3 0x256c013860900fa 0x1dc04a88390992 0x1dcc47980611056)) (q (w 0x1ebc036877912d6 0x18414e406d81f2 0x1f343fb808a80ef 0x1ebc234883900ee) (w 0xf441684c5198e 0x1b441b80611056 0x20dc1f18027104a 0x9e030882b00da)))) (q (q (q (w 0x2ab201ec321028d 0x1afa030ca8b0652 0x4ac0c6406d8bf2 0x1d3c2df803880ef) (w 0x2efc33740398e0a 0x1203ec63b0bea 0xadc013408b86b6 0x3e62138c66812b)) (q (w 0x4c621689290ed1 0x23ba01ec1110079 0xc8c2cc41378656 0x5fe15b89628273) (w 0x196a060c1f30181 0x229a0c6c49f05d2 0x1a3433340038006 0xf3c23541918c92))) (q (q (w 0xd8a0e4c4b70e5e 0x21ac19182cb0896 0x301451741cb8d9a 0x192c1cf8b5706ce) (w 0x19ac0dd859d0c16 0x13240e58a0d1982 0x24d41aa8909021a 0x1a5c31184b7113a)) (q (w 0x37442c81c9114e 0x17a421589588377 0x7262c4843f0d2e 0x167429a839f14e9) (w 0x18e43b187390392 0x21620e4c0dd113a 0x229c54d81830f02 0x1a8c1df85c30aca)))))) (q (q (q (q (q (w 0x17ec2928527145e 0x1db437485890392 0x21ac06e889d0c72 0xf2c4b841c98d9a) (w 0x322c20980ab0b12 0x229c42c80270c62 0x1eac467890d062e 0x113434b82db08e6)) (q (w 0x1e74086841f0f76 0x72e09687d9027a 0x174a0f3c2b1145d 0xac1658a75056a) (w 0xf5c0fb88a70f56 0x43409687d90396 0x79c43e86ef0d2e 0x339c06e889d0ec6))) (q (q (w 0x1db437a81ca8057 0x7dc0c881e707ae 0xdc45ab81cf0b5a 0x244406e889d0d2e) (w 0xb1c0e480268323 0x28bc42c879d0ade 0x13ac351863102f2 0x25ec3ec81911106)) (q (w 0x113406e889d0d2e 0x55c0cb81ba82f3 0x16dc2f4859d0a7a 0x19e433d839f0bea) (w 0x1c7c4798a2f14ea 0x2ad4376856d0ade 0x37444e88030f56 0x1324086802b0e72)))) (q (q (q (w 0xca422686970a32 0x229c0e7812d0fb2 0xf5c335402b82f2 0x192c01582cb05b6) (w 0x73c28c812d0a06 0x1eec226869706e2 0x219a015c179083e 0x4bc0dd81310ade)) (q (w 0x18640888c05145e 0xac5148c290fb2 0x1eec0bc88a719ca 0x1a5c06e889d083e) (w 0x1912015c8030a0a 0x14453417982ce 0x4ac31288f88323 0x1d8447988e10fb2))) (q (q (w 0x216445388a50c72 0x1c7c0b8800502b6 0x21ac1598037036a 0x34447c40058a0a) (w 0xd6c002415b8192 0x15ec3108614800b 0x56c5e780d101f6 0x1444d8961138a)) (q (w 0x16159835b006e 0x12240a980a3072d 0x56e0ec8026806f 0x65e1eb82ff050d) (w 0xa1a087c10f0d01 0x9a0e4c6050c36 0x234c3e341cb84b6 0x203a0e7c7a90f66))))) (q (q (q (q (w 0x9cc14441d984d2 0xdc2fe800483e7 0x24aa002c005015a 0x1d1c57940378f96) (w 0x7ee095825083ef 0x83e3018617050d 0xcec0f88a570705 0x216c35d88aa842b)) (q (w 0x87e2418004842f 0x98c2db85c1042e 0x103c4ae8383062e 0x8540ba8169004e) (w 0x198410782710d26 0x18ac336826f0566 0x5d6002856b029e 0x17ac2f783d30161))) (q (q (w 0x257410a820d02ea 0xacc10786610d26 0x19b4138856b029e 0xacc13786868163) (w 0x1e241318a9c82eb 0x136c19a86790cda 0x22cc3ed885b0c7a 0x7ec0028175043e)) (q (w 0x16cc5d841758162 0x9c41ac86b119ee 0x16040cb83830c3a 0x2341eb8699003a) (w 0xacc10781fb02ea 0x76058856b029e 0x1a7436f82710cd9 0xacc2b5801d027e)))) (q (q (q (w 0xacc2d780be803b 0x11a058c00508ee 0x2f3c15980b102a6 0x11e159813f140e) (w 0xd342e480dd102d 0x2c600e82ff05f6 0x5d61348a59101d 0xbbc0ba895d0161)) (q (w 0x1062058c673003a 0x2fc40b384ff092a 0x150c1d2810e82cf 0x5640b385ef0b6a) (w 0xd3419d85c917de 0xbfc17d800508ee 0x25140588047003a 0x74177895d0566))) (q (q (w 0x2e8c0f740b182a6 0x43e1f5846d08de 0x54c1a6833913bd 0x7417d82b30256) (w 0x6d424f810e82a7 0x216c3ed810f91ee 0xacc00284831166 0xbfc04682fb0596)) (q (w 0x7402381530162 0x14159810e8163 0xbfc04682fb0596 0x11c3ed885b003a) (w 0x120c0588047099e 0x290c3b84005800a 0xacc0da80a50b5e 0x7400280b106f6))))))) (q (q (q (q (q (q (w 0x160b88047043e 0x1af200ec053004d 0x12f4624404789a6 0x2c606e885c80a7) (w 0x43e05180ad0721 0x9a0a9c1d5004d 0x6a0acc1831326 0x140434f89f50d8a)) (q (w 0x9c0c48a130b0e 0xf6c2c485e30bce 0xfbc1cc83f507ba 0xdc0ec876f072e) (w 0xec05180ad0e6a 0x2a423b800501ba 0x11dc051803682cf 0x5c6034817e806f))) (q (q (w 0x20642ed815f1661 0x1b8439c8171004e 0x1674106800511de 0x1704296857d0bd6) (w 0x201c4c386930c5a 0x216c1a28155062e 0x29cc11641558682 0xd141a081551152)) (q (w 0x2fc45744155900e 0x201c4c38a19152e 0x18b40aa86810c9e 0x5562be86930b82) (w 0x2f20b8c0dd1249 0x2ba205ec52716ca 0x26a20bac4f909e6 0x65e193817f8842)))) (q (q (q (w 0x2ac00d88990845 0x75606881b58142 0x7ee08f81190f51 0x1f5c08d80590f19) (w 0x1643c5420f8f52 0x83c08881150036 0x4345e780c90142 0x75202cc0a70552)) (q (w 0x3841ad81ed0552 0xaa408680c900b2 0x1dc408c87d680b3 0x83e628871483ab) (w 0x2ac05081d5178a 0x164154810d014e 0x75601487ba80b3 0x216210ac03b1165))) (q (q (w 0x14cc67e42178052 0x87e255813f05d6 0x8b61cb839b134d 0x90e1cb857703b1) (w 0x14843f181b70b29 0x90c0ec813f0a46 0x113434e839702a2 0x1db402b8004836f)) (q (w 0x15d400886390ebe 0x242c1d7801b004e 0x1b340db87350b6a 0xe8c1cb81e30e52) (w 0x7620dbc39703da 0x119a0f1c3970f96 0x7620dbc1e3036e 0x33d41fc41e38afa))))) (q (q (q (q (w 0x6dc0ec86b50382 0x2cbc35a415182a2 0x188c0f181510982 0x1d4c1168753036e) (w 0x7062c4802682a3 0xf3a0ecc0410465 0x13a40ba41e389ce 0x8b605186da82eb)) (q (w 0x342119c59307a1 0x53c13f40c5818a 0x53e318817681a3 0x19f20bbc58d0f6d) (w 0x16ec199424385ba 0x2461c9809084a3 0x1a9a12dc58f135d 0x44443340e181c2))) (q (q (w 0x20616e808084d3 0x2bfa13bc13b08fd 0x1a2c101427f8c7a 0x77633281dc8407) (w 0x542000c15d0001 0x36407f415d8d36 0x94e129802681b3 0x9a12ac255004d)) (q (w 0x5a4013416b82d6 0x926124802682d3 0x9a142c57f004d 0x974013428d8556) (w 0x936126802684bb 0x9a034c069004d 0x5b4013405d80ba 0xa6e157802682db)))) (q (q (q (w 0x9a0cac195004d 0x664013419b8336 0xa7615a80268333 0x9a0e8c1d1004d) (w 0x74c01341d783ae 0x67e0d3819e804f 0x5f20d1c1a70345 0x69c130417d834e)) (q (w 0x69e0d382b883a7 0x75a084c26b0211 0x1a41ee42618396 0x21ba155c1c1053f) (w 0x18b45ce42af81ba 0xd0434982108563 0xb743af874d0c62 0x3fc3a080250596))) (q (q (w 0x1d8436386af0e72 0x15bc31c876d0ec6 0x37439a847f0556 0xe740db82b10ede) (w 0x8461cc839b02a2 0x7b2159c9bb11cd 0xe6415542b5863a 0x1bca155c1b7056a)) (q (w 0x2cb43198c050152 0x222c3b7846d16d2 0x6dc01d86390eda 0x1d741c882ab073a) (w 0x15d406e8734856f 0xade15582b70573 0x2baa161c0ff02a1 0x55c2a7859d1376)))))) (q (q (q (q (q (w 0xb0c39a86270566 0xe6c31c876311c6 0x6dc3a681ed05ba 0xaac15c8151073a) (w 0x24d424f817a8567 0x108c09f869d0036 0xacc15c81b702a2 0xaac06e873502be)) (q (w 0x1a1a00dc2b708ce 0x9da0a8c26f0552 0x140f683e907de 0x1d6a00dc1b70036) (w 0x15820aec15d09ce 0xe742e08a590732 0x5f20dbc2850eb6 0xa3413041ed8942))) (q (q (w 0x29c12e814284ef 0x75c51980c9133e 0x9dc1d5829b17f2 0xace2268b6a8557) (w 0x54c60c816b1819 0xfac145428d851a 0xade12a815a8517 0xae612a824d03e1)) (q (w 0xf7a161c009076d 0x2712166c0690382 0xb40da42eb80ba 0xab409f84230192) (w 0x32400e801a85db 0x2bc553885a85df 0x3da17fcbe905f7 0x21b423987bd05f2)))) (q (q (q (w 0x15840ca86051322 0x19ec2ba85b701ca 0x19e431e88b105fe 0x125c19a86ed0f12) (w 0x237c37484c90de6 0xbec24088a910b6 0x11941d68031015e 0x17c21d85cb07ba)) (q (w 0x201c07d86730a52 0x28142be83c30c66 0x256c0e18ae88063 0x12cc22c40e587d6) (w 0x3de23480df0112 0x201c07b846915d1 0x3d42e782f085f3 0x60c43689650ac6))) (q (q (w 0x99440389f51296 0xbee0aa886c85e3 0xb745cf85311379 0x17dc31c815510da) (w 0x238c354876108f6 0x1b8437388df0dae 0x1324050885b05e2 0x8441e580d51312)) (q (w 0x201c1da83cd008a 0x22c444d80dd1152 0x39406f82f90542 0x1f6c259846d0c9e) (w 0x70c3028601037e 0x3d2108c95b15d2 0x3d616582dd12ca 0x4dc4de8165031d))))) (q (q (q (q (w 0x16843b686e90d5e 0x22ac49283670c72 0x28442d80f50562 0x22b443f808f01aa) (w 0x280c42d40d59152 0x25414d818310da 0xae40e0815b004e 0x22ac4fb8b6f02ae)) (q (w 0x159a15cc8a9100e 0xa6c0ad42f18336 0x20a4640823910b6 0x1c4079810d12ca) (w 0x3d416681c108a2 0x2dbc0f280d702ae 0xac445589f70572 0x1db43b186e90e72))) (q (q (w 0x1dc402a88a90c72 0x11b41cf821101aa 0x6fc3ed81c30c0a 0x22c40728ae90966) (w 0x3744ad82f90542 0xbc4492407181be 0x1dc4038856d0aea 0x374454821101aa)) (q (w 0x37c17c82a11162 0x18040df87db01ca 0x11b41cf81c30c0a 0x1c64ad8ae90966) (w 0x259406ac0950191 0x28400d40d790da 0xdb442d80e58156 0x3ce064810d12ce)))) (q (q (q (w 0x18e42b68a171249 0xdb446f820f0ec2 0x6a0f2c0fb1902 0x29ba108c0a5013e) (w 0x3cc14d885b03ca 0x31ca06bc06901ae 0xeac06181c1077e 0x37403480d70012)) (q (w 0x35e1f882a11162 0x19e2ba82dd00cd 0xab43ab40f385f6 0x1d0401282cb10b6) (w 0x1b1c357873901fe 0x18e43b687630ec2 0x19c4368575100e 0x259407988ab0d26))) (q (q (w 0x22a406b806710da 0xbe415088b101ba 0x2ea06bc07112b6 0x11e414c82bb0352) (w 0x6245798569110e 0x1d043b686e90a4e 0x27c3ed40bb8ec2 0x60c65489f10036)) (q (w 0x18b41f9857d046e 0x1ba405d88ab077e 0x22b42ba86390eda 0x226c06e88a90ce6) (w 0x256c17c83eb082e 0x1443680710876 0x3bc2ae41e581ae 0x3241e083ab0ba6))))))))) (q (q (q (q (q (q (q (q (w 0xa740e082cd07c2 0x8de21d83eb00d2 0x5f406880ef0a21 0x54413782090156) (w 0x79442d842d0552 0x1c406e8807046e 0x18e2038c0d707d6 0x216c2b9818911ba)) (q (w 0xed41e180af1156 0xc8455840d78112 0x8de0c4870683cb 0x165c48084bb0c3d) (w 0xb6c458886d0c46 0xac622f82cb05d2 0x38415cc0af10b5 0x1ef417d88b10577))) (q (q (w 0x11ba178c0a90fb6 0x310c57442f98c3e 0x15d423480d705e2 0x22c2178c0dd1152) (w 0x22a417882a101e6 0xf2c1ec42f181ba 0x2ba41d18445007e 0x1b0c44c885a807f)) (q (w 0x2e1c1ef839f0092 0x22ac454880707b2 0x15c560885a85ff 0xeac1ea89f70e7e) (w 0x15c44568807073e 0xc0606e88a91156 0xc5c42d86c511dd 0x180424686830c8a)))) (q (q (q (w 0xbfc180847108da 0x21b4349815f0796 0xfc327846100ce 0x37445488b11156) (w 0x33b411b86d4807f 0x154560423784ca 0x26403803f0012 0xd040048bf10b35)) (q (w 0x21b4349823710b6 0x22ac06e88a900ce 0x1ef445882e905e2 0x1172004c2a100e2) (w 0x11140a682ff08fa 0x22c4033886d0d26 0x11a406b8ae91886 0x22a40af82f10012))) (q (q (w 0x26038880701ba 0x2bec36a87410179 0xae41328ced0d8a 0x15b424287210e06) (w 0x22a201fc8ab08ee 0x2401f80bd81ba 0xfe03887bd0562 0x22c401f82bb05f5)) (q (w 0x242b680710f7a 0xbe201fc0a90fb6 0x117c01f86230922 0x536301848a807f) (w 0x10340a6820b02f1 0x18c415685d9128a 0x22ac349823710b6 0x22a403380f310da))))) (q (q (q (q (w 0xa8445880dd05d2 0x1c43de8807007e 0x171404440098012 0xfe1f5845f1682) (w 0x131c2bc81a30545 0xaa413781510156 0x2261f580050c62 0x22442d8b650175)) (q (w 0x1d843a0857d1156 0xa8406e88a90c72 0x1c433988ad1136 0x187a05dc56d0012) (w 0x126401f80f38922 0xfe03880090176 0x3cc22f80d71681 0x216a05dc3eb0932))) (q (q (w 0x22ac044852715e6 0xa8431c87610e82 0x2ce206bc5750176 0x193c2468361062e) (w 0x2ba409d84190472 0x35c2e08a170bda 0xe8c1da879b0b3a 0x11441f083df073e)) (q (w 0x1bd43b3879f00ca 0x22a42ba86390eda 0xa8445880dd05c6 0x14436803f0176) (w 0x2603887bd0012 0x70401fc2c30421 0x2a42a9800900d2 0x40c59c40bb8fb6)))) (q (q (q (w 0x35e30180c9020a 0x3ce1e3819b0ac9 0x186447d809f036d 0x18b4339890f0ac6) (w 0x4ea081c5c101e6 0x23ec10583e1088a 0x27c0db8b0b0756 0x3cc316867300d2)) (q (w 0x7644f541058b82 0x121c086811b0f3e 0x26b457489ef062e 0xfac06b8c050be6) (w 0x40c0c181050c0a 0xa8445880a710b6 0x201c2e080690152 0x18b43ed80710f7a))) (q (q (w 0x2ec45580090ada 0x60c42b83ea81af 0x216c3b68103020a 0x35c14280a70c72) (w 0x2ec45580a90542 0x2403888070fb6 0xa9412e8b288177 0x123c06485d30286)) (q (w 0x26b406e829d07d6 0x28463b40d780d2 0x6641f98c610556 0x3cc06b803d10b6) (w 0x1ef440382850b82 0xa8403480fb06b6 0x35e1618ac0807b 0x10b2079c069100e)))))) (q (q (q (q (q (w 0x704079410582da 0xf44928abf10b6 0x1ef415088b105c6 0x187c458403d81ba) (w 0x28141908bf918d2 0x249423480af10b6 0xeac14f40f381ba 0x3cc14283c3140a)) (q (w 0x2ec00487bd007a 0x1d1c4e0403d80e2 0xd042db885b14ce 0x8341c185eb062e) (w 0x56c0c081830412 0x22ac49282c303ae 0x55434981cb0382 0x1406e80691152))) (q (q (w 0xf44368009012a 0xd041a286b28177 0xf140d240f382aa 0x13c457480af12aa) (w 0x144104854108ba 0x75c0ad80f30706 0x201c03481c10d72 0x72c0aa862f000a)) (q (w 0x692028c0950d26 0x1c402840438086 0x2ec01e886d0012 0x11bc4d082868013) (w 0x2a43ed403d87d6 0x24459803100a3 0x56a038c86d000a 0x17c55440bb8396)))) (q (q (q (w 0x7c3a240f3940a 0xcd41ba89130dca 0x22a40af86dd00a2 0x15b40e085830312) (w 0x2bc42d80091166 0x1c4455886d000a 0x5360fb8374803f 0x60c14987470295)) (q (w 0x53404a81cb03ae 0x14132856f0a4e 0x21b4057885b017a 0x3cc1da80711156) (w 0x2d431c414b803e 0x216c0a580690ae6 0xed403888ab015e 0x14200fc01f01e6))) (q (q (w 0x2bc42d801f066a 0x2ba200fc0091166 0x1f6c455812518c2 0x182442d83351116) (w 0x1ef4523895b0142 0x1514174859f0306 0x3fc06c88f3035e 0x90411e86c70d5e)) (q (w 0x190c3b687630ec2 0x57c3cf87710c72 0x19402a805f0aea 0x22b443f804900d2) (w 0xa8445888b3000a 0x226c06e88a90012 0x267a024c86d003e 0x2fe43de88ab18c2))))) (q (q (q (q (w 0x6c02b80250306 0x27c052809513ea 0x37445488ad0192 0x1abc36386e9000a) (w 0x1d8c3b087390e82 0x1f6c02486390eda 0x22c444d8a9f120e 0x24459801f0542)) (q (w 0x352012c86d000a 0x2a7c48380250aea 0x22c400280091166 0x226c06e88a90542) (w 0x96024886d003e 0x15d4492819904ed 0xa32028c8a90ada 0x9240c081f104ea))) (q (q (w 0x6640eb815304a6 0x70406b4057850a 0xab4002880700ae 0x374024802510b6) (w 0x322038c86d003e 0x1d8c07f82e913ce 0xab402880710c72 0x22a4024802510b6)) (q (w 0x7c15080dd1162 0xfb200fc86d000a 0xb744038351093e 0x2445980291162) (w 0x9741074025803e 0x6643ed81d700c2 0x942b68925014e 0x22c416e80670536)))) (q (q (q (w 0x22a400488b30052 0x2bc44d4025803e 0x41400d4025804a 0x22c2024c0a10156) (w 0x226c15087db1516 0x2445980af014e 0x18e43b088f3003e 0x22a401280490aea)) (q (w 0xc1c0f4402581ba 0xa0a024c80715d2 0x27e401882cb053a 0x132447487db041e) (w 0x119458780ad0152 0x2db422884450092 0x22cc2b68575124a 0x9442d801f0012))) (q (q (w 0xa62018c0dd1152 0x1ba419182c5192e 0x7c00488b30eda 0xc431c857d0786) (w 0x5ca024c02510b6 0xa740648283021a 0x32d43b6405182da 0x216c052c63900e3)) (q (w 0x24459801f004a 0x2d461d8050816b 0x18e419180491156 0x7c012885b0062) (w 0xc650280091166 0x291c2cf838d0a69 0x7e42fd826b0442 0x1ce447184430532))))))) (q (q (q (q (q (q (w 0x1db43b186f50dd2 0xc8c31c89ed0df2 0x4ec24e40498c7a 0x60c1218c611206) (w 0xc8c221829904c6 0xb8c25f405187d6 0x1bb43c483631472 0x43402888df0dd2)) (q (w 0x146191829d0192 0x14c45cf8cb50ef9 0x1441ca82dd137a 0x15d4492856f135a) (w 0x22c431e80490ada 0x22a4018889b0542 0x9442d832301ba 0x2445988ad10fe))) (q (q (w 0x28c3b84025803e 0x92018c02500be 0xa84018c03100aa 0xaa40f6842c80a3) (w 0x19c02f83eb04de 0x2f42968025003e 0x12205ac0511162 0x22c405a885b0aea)) (q (w 0x22b443f80bd00a2 0x226c00f80091166 0x1a4012401f8062 0x54a00fc01f004b) (w 0x99a018c15b18f2 0x6a4188404985aa 0x16e433b83431716 0x14da028c63d0a4e)))) (q (q (q (w 0x91a05ac5a102c6 0x16944e181af0096 0xb9416989370132 0x33b40af827d0366) (w 0x99435786470d8e 0x2f60b580268097 0x92c0e5805d08ba 0x2f206ac56d1022)) (q (w 0x1740e0845d0396 0x35e1048180817b 0x27d407586c50f89 0x271a075c1890b52) (w 0x4ac67e40f381ba 0x496181838b0706 0x25403488fb02cd 0x654629414b88be))) (q (q (w 0x6400d414d850a 0x6a007c00f002a 0x155a00ac895015a 0x8a40e940198c02) (w 0x25409f838a82a7 0x58e04a8b1c82ab 0xc5410f837d001d 0x5540b183e5057a)) (q (w 0x25409f82b50d3e 0x3a0b3c1cb000a 0x5ae09f83e505e6 0x5ce25584e10a3d) (w 0x17ba0bcc43f001d 0xdd20d1c4490b62 0x218c3f281a5866a 0x3a0d4c8cb117e))))) (q (q (q (q (w 0xbac17741b787ca 0x74e09f80a1055a 0x6de32e8559036d 0x76629984ed001d) (w 0x197451f8053001d 0x25f40b14053827e 0x2540aa81d303a2 0xf940ec82850396)) (q (w 0x5aa0b1c13f1392 0x13ac007416b89d6 0xf9422681730a42 0x7a6270800e83a3) (w 0xdcc2918411001d 0x10bc28141ed8cba 0x14841b9886103b2 0x17400d41f7883a))) (q (q (w 0x8cc461401d803a 0x1240bb80808413 0x1a414d80c88093 0x338450d4081826a) (w 0xb6c6188c410c8e 0x5a60b482b6841b 0x1a414e81350191 0x1a404a89c4841f)) (q (w 0x324c101891c843f 0x80e2e0862d0d16 0x53c0f182550345 0x6642b186130cfe) (w 0x1a4414285c10c5a 0x32404f801c829f 0x9340ca81d68347 0x4445594195850a)))) (q (q (q (w 0x9940d989368443 0x6ce31c876d0d5e 0x214a114c4f5001d 0x9943b24237800a) (w 0x906002886e847b 0x3a0c3c2dd030d 0x124411a82478962 0x1ef211ac62f0e5e)) (q (w 0x4c00d40e181c2 0xc1a006c017001a 0x4e00680f712b6 0x1f943e28889157d) (w 0x79200bc86310ee 0x1ecc3d482dd03f6 0x2afc3ef40f78f6a 0x1d0432d868910be))) (q (q (w 0x1d8c3b0831711c6 0xba40fd86391562 0xb5c0c741e5894a 0x1d8c37488e30d7e) (w 0x18e404d80990eda 0x21cc43882651556 0xba425281e510a6 0x1f6a04dc0db01ee)) (q (w 0x26c42d886d01c2 0x4c054809b802e 0x117c3178481076a 0x2502070c00d046a) (w 0x120402180bd0146 0x18bc070893303c2 0x2f65b4800d08be 0x106413983a11681)))))) (q (q (q (q (q (w 0x120429589410026 0x117c31780dd0bfa 0x38600683eb046a 0xdb205ecb69017a) (w 0x92c4df8ae70232 0x5c411a80f301ba 0x6a07bc00d017a 0x10c06a81e58146)) (q (w 0x24cc0f080dd1866 0x117c31780f706b6 0x2a4070800d017a 0x10e01d80af16d2) (w 0x23bc42f834310b9 0x6434185b7062e 0x6c34988fb0c06 0x1d0405480a30136))) (q (q (w 0x18e43b687610dd2 0x120440883b50026 0x18bc5b480dd1866 0x3411a804308be) (w 0x1efc03387b48027 0x4e05780128033 0x4e0098b6901c1 0x4a021c9d1001d)) (q (w 0x117c20540138076 0x1a44d6409b87d6 0x14c416440bd8382 0x2f400740d58dde) (w 0x4c27b84f101c3 0x15d4057801681ef 0x256c62180dd1172 0x13dc278800f09f6)))) (q (q (q (w 0xb7450440178026 0x1d8c0bb82c8846b 0x18e4192831b047e 0x19c3ee8ab11052) (w 0xfec27d8019094a 0x3c4ad823501ba 0x5c00984f709e2 0x7ae1e181ea8033)) (q (w 0x1ed40af84a502f5 0x3c4ad8019055e 0x5c00984f709e2 0x204422281ea802f) (w 0x3c1d180dd002e 0x3dc00984f709e2 0x22fc0758862802f 0x37445c87ed015e))) (q (q (w 0x3c00b872f01ee 0x3400984f709e2 0x22d4445885c8033 0x18e43b1876d01fe) (w 0x1efc10c87c081d7 0xb9c17482d5023a 0x18e43b0874101d6 0x3744ad87ed015e)) (q (w 0x5c39780f70032 0x4c27b84f1001e 0x1fb44084019801a 0x13c4007801901ba) (w 0x5c07b801309ee 0x11f41ed4017801a 0x256c08b8065088e 0x13c400784fb0746))))) (q (q (q (q (w 0x26c00b801309ee 0x4c27b84f1001e 0x2600984e70012 0x4e006809500ed) (w 0xd8a00bc21d1351 0x10c466740198fe6 0x4fc34e81b680ef 0x14e34e80528137)) (q (w 0x3ae26184b3001d 0xeac1f883bd0185 0xf8202ec0df00ba 0x340f840f78a26) (w 0x5ee00684e2822f 0xe6a0dbc00d1581 0x3444c41eb801a 0x866006864c83e3))) (q (q (w 0xc3210ec00d0ca9 0x345a34235801a 0x9360068b0a8493 0x1da2129c00d0609) (w 0x343894255801a 0x9ae006894884cf 0x71a026c00d0099 0x340ee41c7801a)) (q (w 0x6d600681b483bb 0x4c2139c00d0695 0x341764131801a 0x80e006820284eb) (w 0x53a02bc00d00ad 0x44c023400d801a 0x10ec1de82cc808f 0x53e25a800e8227)))) (q (q (q (w 0x9de42f81db117d 0x7da13ec60308e9 0x1a7422680dd03a2 0x8d611a8b3a83ef) (w 0x602141c4b908d5 0x952092c12514d6 0x8d20c0c4c50792 0x19043f84235898a)) (q (w 0x956384893b1436 0x288410582a700b5 0x82e2288bf90756 0x1c32143c69503a1) (w 0x72067c4d7019e 0x444030428d8142 0xa9609f82868527 0x22d2153c0dd1171))) (q (q (w 0x37445d42b181ba 0x171c10389d4856b 0x28bc45f420780f6 0x7560ea87c4856f) (w 0xae645286cd10d5 0x9ea15dc0291195 0x24432407980f2 0x2444f42bd90b2)) (q (w 0x243f342c59182 0x2443542c98fb2 0x2445942d390f2 0x11240bc42d59136) (w 0x228400488c682f3 0x85e10b886285af 0x1e2172c65110ed 0xa5203cc2e703fa)))))))) (q (q (q (q (q (q (w 0x91a0fec265065a 0x14bc38742478982 0x1db4357876304f2 0xae615c889a85cf) (w 0xbb645d80091139 0x1be435806f10b1 0x5be60385cd02dd 0x22e2101c57d0405)) (q (w 0x26f46768157199a 0xbc61c288a085df 0x78a10ac0090429 0x1a3422685190e5e) (w 0xa84014812f114e 0xf940ec41e3842a 0x243dd42a197ca 0x6fc00742f38f8e))) (q (q (w 0x1abc03c42f982de 0x1e63b188e30eda 0x1b6471806d18ad 0x9f409d80d3001d) (w 0x34e25c82011102 0xbee1c6859f1641 0x34a17fc03b10b1 0x13c0f440d3824e)) (q (w 0x12e406987e70506 0x12ac235404f8402 0x1ea43f484ef001e 0x70406e804f0f8e) (w 0x12ac0a741278402 0x70406e846b0fd2 0x15d41608870829f 0x1e402441e98ae6)))) (q (q (q (w 0x1263b686af0ec6 0x1e63ee80d30f7d 0xeac05c80b30035 0x2ce311845f08e2) (w 0x60c57a86e31381 0xcd420a8a5b0b6e 0x23d41d5801a8173 0xa0e0e0801d1466)) (q (w 0xaaa0fbc90703ed 0x18d4034884109a2 0xb062b682ab8332 0xc06455803b113d) (w 0x249c04e42c18582 0x1c8c0b288f90d6e 0xe54242827904f6 0x3c4e888a70646))) (q (q (w 0xeac1df808f05ba 0x29dc141826510d6 0x227442c821f1466 0x1a4160856d003e) (w 0x1bcc5fc409d817a 0xacc089803702ea 0x1a400480ad16d2 0x6ec04e88a48227)) (q (w 0x15b405e8113003e 0xac15c409d8582 0x3172015c01f114a 0x274180411384ba) (w 0x26c438409d81ba 0xefc21c83de8137 0x28c00e898c82cb 0x229c13487d882eb))))) (q (q (q (q (w 0x20400680a70f76 0x382006c21f10d6 0x18e409c88a713a2 0x594435800d10b2) (w 0xa140668069043e 0x35c0b1400d913e 0x72c34e82eb02aa 0xaa070c09501af)) (q (w 0x3604e801f001a 0x55614280690565 0x58e43186cd10a5 0x217a0aac1550019) (w 0xb1404e80af014a 0x7c00681550136 0x26e04a8174801b 0x27604a82eb1299))) (q (q (w 0x20c03081130201 0x5340f889690fa2 0x12ac23786010c0a 0xefc0058463001e) (w 0x29dc05e82831466 0xa14034887d089a 0x2e006801f05ba 0x218c080c0a10505)) (q (w 0x34014801f0016 0x556080801e8017 0x7c0aa80d710a5 0x2e00589170ce6) (w 0x14c45cf822b0ef9 0x27c14140d78fba 0x18e44de80d7013f 0x4e416e8a9f072a)))) (q (q (q (w 0x3400f80cd0c7a 0x1e2446a40d78646 0xee4355847b0dd2 0x29dc1da809f0196) (w 0xa4339847700d2 0x3400f80d70646 0x87c04f87d28197 0x10740ec89c881af)) (q (w 0x35a09cc13f0d3a 0x32c0708877153e 0xa40058673003e 0x2f4430400b801a) (w 0x219434885c1089a 0x44a065c2850202 0x4540a687a70106 0x11bc1b686010c0a))) (q (q (w 0x274425582bb0fce 0x2f41df800f0276 0x20e034887d14ee 0x32c041809f003d) (w 0x3400f800b0052 0x2fe41d580f68107 0x32e34a8166813f 0x2f443c83bf0085)) (q (w 0x20c034821f14ee 0x2e06e801f0016 0x10e0cd80450acd 0xf7c10388c50795) (w 0x70405e8691029e 0x2304022c069089a 0x2043ef87c10526 0xb7400f8a2f014e)))))) (q (q (q (q (q (w 0x3423b800b056e 0x2a7c10887de8103 0x20e42f8477056e 0x23040a788c506ad) (w 0x2f41ef82c30106 0x2c517844d0382 0x1a4006801f08ee 0x32c46040818102)) (q (w 0x217c10887df153e 0x21c404a82eb03a6 0x2c51782b70102 0x2e0068477003e) (w 0x3614282ab10b1 0x2b414f83ab006d 0x20614280690786 0x154c0058483001a))) (q (q (w 0x20e241800a801b 0x141c22740cb8aa6 0x23ba06bc6c10a62 0xc5c61886ed11be) (w 0x154c00582db0006 0x4ea001c081001a 0x256c4a88619180e 0x229c142800305e6)) (q (w 0x27bc00740038102 0x60c243831702de 0x18b4142800d0206 0x2c08f85c1017a) (w 0x3540c940e18aa6 0xb241908473157e 0x154c00584a501c2 0x229416e88a704ca)))) (q (q (q (w 0x20406e889d0006 0xefc5b140d5801a 0x6fc5ab81070216 0x30aa070c5c105f2) (w 0x38416481190642 0xb7405e80d505e6 0x2c4538003114a 0x20400682650aa6)) (q (w 0x154c0058483050a 0xc8c08f81468007 0x7ac07c823a81ab 0xf2430786190276) (w 0x7544ad89511992 0x35c31c40e1914a 0xb742cc839504f2 0x33444e80d501c2))) (q (q (w 0x37413285530016 0xc19182850102 0x154c0058483001a 0xc04081908007) (w 0xbc0ad400d8196 0xc040886a81af 0x55c05d40e18196 0xa144c687bb0db2)) (q (w 0x38404a808100d2 0x342a9800b0c7a 0x56a005c2650196 0x72c34c8013024a) (w 0x4ac0644013812a 0xa1400988a48177 0x38406e808100d2 0x34339828f0016))))) (w 0xb8196 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287809437951800097018229366759442),(1,126997955518504),(2,1581108),(3,1823994134176776196),(4,2089175),(5,126997284429864),(7,14631420108),(8,15101075639),(10,125909182636178),(11,4095636594410358448172),(12,38387896201692564689485856),(13,9798992004),(14,9799016488),(15,1835104),(16,178125984538633),(18,15033172008),(19,8560081975006121230376),(20,2072663),(21,117656066457686),(23,17047003262),(24,574473698252265853157117050920),(27,1040449720550473860),(28,7951590967784583843016944327966766),(29,1843415),(30,114855701324660925969416244),(31,1044961571749748872),(33,9076843046387410067496),(34,77078319195397383217668136),(35,38388006895676051561898013),(36,933444572242730808486924763156),(37,71946615464798614681546340457928531997),(38,12483698833),(39,123705595248670),(40,34897343597550057887119129673395410492580658888748),(41,123709488111773),(43,571997214042835696264117919784),(44,100609676443681),(45,127557309071505),(46,118208037167144),(48,38388006850631809420754975),(49,623993719446414914264226988207),(51,563005483121025065),(52,1122344),(53,8412431456273702166628),(54,1878069770264682541),(55,9372085517803693015094),(56,1697926882869567541),(59,8228180198765087563912),(60,1026944416809730076),(61,140202833731774),(62,7221164290312465483973489165377604),(63,557139516642199178836859674678),(64,15503908904),(65,56080931921960),(66,1720444883153936415),(68,77078319195374289580097577),(69,140202095419478),(70,16912449588),(72,32040039488516880866050069),(74,12953526312),(75,906280312266833333302367469606),(77,118210453282856),(78,9371959417571063611432),(79,1157552662683648133),(82,572014331643224117),(88,12214632502),(89,16980304031),(90,107599010100150317097590829),(91,115465919361883271307444302),(92,571997517085690586701435936799),(93,106115221414024),(94,1679400),(96,5111724359635903712645982817001517),(97,981893583572369541),(98,9195003956),(99,17046683745),(101,126999431913512),(102,67),(103,1032479775090480891390486372381),(104,120957353115700),(105,15100797085),(106,4685909879623900373021),(107,76775349663538251413045288),(108,126035128867289459990110249),(109,1491011),(110,229),(111,13825712261),(114,1499268),(116,3837341632337058996253),(117,14832746653),(118,123709957603485),(120,14765154356),(121,138553901154409),(122,66496713050066817942790197),(126,28412044404934395033804826),(127,126035128849273409461723177),(130,100614239846440),(132,62642445442230089445897110915517874217),(135,14429487158),(139,12483674284),(142,9297978754047796494389),(147,9298172392337689526300),(151,139103053725792),(152,14765449268),(155,1396148323769294879),(156,15101075615),(157,14161658060),(160,4686036004056255078429),(162,77380624464302782478155950),(164,16376324229),(165,1098996519530848296),(167,1148556458545889320),(168,12617965620),(169,7084346956006177234985),(172,869295892279394343),(173,8560118009300698333224),(174,557140423225622190197937340471),(177,1013409980038512694),(180,8560118007649551155240),(181,1153061707440709825),(182,90718635196456),(184,126458870440032),(185,9445881507354026573984),(187,4021840609816753848364),(188,15101280465),(189,139100905914420),(190,1026915284114505769),(191,4095636603756207259692),(192,16980041885),(195,130870831952070099880812585),(197,13208332683068834127879),(198,14020520860264572559389),(199,51509735027119074660969479674926350340),(200,117656200593472),(202,1040432680737505320),(203,63473212966837597392507728418763554860),(204,127005875298344),(206,139103523487844),(207,819750800901324841),(208,1711437685778645052),(209,101165808476200),(210,93696436957029485011869727),(211,864792845494951977),(212,6288175926842787762340842975961129),(213,4686035998006323879967),(216,126035202730826948493983789),(217,2150192929464553828238399742648326),(218,123707340128284),(219,127555630858372),(220,16980304068),(221,1139534415145648214),(222,14020088513049668362285),(224,1908776),(225,16376357021),(226,38388006895667805359087654),(227,134155519590557),(228,124807187726388),(229,12953460776),(230,7637744768021773295752),(231,628928551911639402836749172764),(232,140754602959008),(233,123708011634728),(234,117658214170652),(235,8560118009300832550952),(237,38388006918185803495940137),(238,76473118375285377283366964),(239,1769972931565568044),(241,16979574880),(242,14429503620),(243,1693492563549012069),(244,8302003212649346105385),(246,9445800442560465469600),(247,116010826104884),(249,1098979475155214388),(251,76170886938399416093769758),(252,114859759342613973703311405),(253,711654509541597217),(254,1396185707433091125),(255,17047486590),(256,1843405),(257,1148557009576845495),(258,4686036005153149476917),(260,1711506409751666741),(261,76170591740922751781748869),(262,29233467205675139125519345512777542979269526003718),(263,123705594642472),(264,1302660),(265,1013431426019229760),(266,14429438048),(267,117659959001142),(268,9408979010358151995444),(269,11363757329598631878676),(270,9408979010355736076340),(271,15101075496),(272,3837215530447645433885),(273,1720444885033271343),(275,14094708658023879335967),(276,1148540514352070815),(278,118206359396415),(280,1153051262549614759),(281,1711473419906539573),(282,1148557009576452253),(283,100059853537332),(285,9076843046387410665607),(286,11363757329598632009769),(288,125351036977204),(289,9002839868166621372477),(291,16980353230),(292,16979845277),(293,1035953271506542656),(294,1802399),(296,38387896246749454301323311),(297,139101174227101),(298,1393940870750453483152542626525872306040176669),(300,633901471001066607665733009607),(301,33551455035463848864268334),(302,11879456808),(304,8560158546095525396520),(307,8301904123566436360336),(308,4685941404821157568541),(309,14161166473),(310,4501446954581060010003),(311,12282388532),(312,12550823988),(313,1153061706232332447),(314,1013416031312650268),(315,623991299749646355789112582185),(318,2056412),(319,115464222261430136812830767),(320,16980386007),(322,15638257704),(323,140202833617056),(324,1098979476094877748),(325,103366039732276),(326,12282044456),(328,123709487816756),(329,38388006850631809420746781),(333,12416639016),(334,12415565864),(336,140752589160607),(338,17114603713),(339,16912449636),(340,12416639028),(343,12885721152),(344,15435874404),(346,17046683748),(347,126458199507046),(348,963838496421363776),(349,139646433460311),(350,100064014549046),(351,11363757335096324431892),(353,1044961571749560453),(354,126452293746774),(355,3837215531546687299601),(356,86869875015710),(358,13960265768),(361,105561572687936),(362,123153758814294),(363,8456593494),(370,117660630089792),(371,933443665880520090178818580530),(373,1013416031379562536),(374,125352782102614),(375,762647235049384212372514054185),(376,14362312811),(377,85770363387932),(378,1098981124422737972),(379,11806208965891655467037),(381,940942028867070225683328049229),(382,7895909072372920459317),(383,123707272642614),(388,15101288500),(389,139100905775156),(391,7084401006900166230069),(407,1720444882952609823),(411,9445881510652964102334),(423,9335056925524334592086),(424,572025879132864572),(425,864796144030818462),(427,1035950524204638342),(434,7896071240446439505981),(435,59380540940356),(436,1724948479962562591),(443,3121256),(446,1153061707440578720),(447,134155519369363),(448,4538191810197216223264),(455,3837215530447175655441),(456,968354193227153462),(466,135802035404852),(472,101167351988310),(476,1396185707835744309),(477,940944446718709452740103675948),(484,16979828869),(498,140752589529248),(501,2007092),(507,123705862897680),(512,986391683225870493),(514,1612349146651205670),(516,58830784634918),(524,14765670452),(529,15101100189),(534,12282265652),(542,932352885542494341),(566,1802436),(575,14094467124),(589,421967749342159461738577318738276605116420),(592,1098979476094951476),(596,262472305979671133941301526556),(598,572025879401398332),(599,17114603679),(607,88517128732700),(611,623995531359238163929127682100),(613,122408425186410819356295234),(614,1144031963700273247),(648,9002839868168970739764),(660,127008023117957),(661,15436906723),(668,124806919127092),(675,139102315061300),(677,633902075611568394063201288385),(678,963876435411075158),(680,1153061708313116883),(709,15237582609869884022815),(712,140204712501300),(729,14093951028),(730,1135037413527748780),(741,14631444613),(744,1157564205609975860),(745,9002898420463295316020),(746,9335178535360335151292),(766,14429495348),(767,140754468184116),(771,995365345026703420),(803,11363649242107862032389),(808,139102583783488),(811,1711437685778645084),(816,135802304004148),(820,139100570230836),(835,103366442500148),(839,103366442246196),(850,1751958533056086060),(855,3547445),(867,3547433),(870,16980385985),(871,1819512527466643500),(872,1842030525603495980),(873,1396185707433091110),(875,3416373),(884,3547447),(885,1711436584052072507),(889,9371954918371362455710),(890,3547457),(892,572025879535616062),(893,1026940575633997924),(901,12728730841903350251586),(914,4685941404820822024209),(919,17114833101),(924,3416421),(926,101165807419408),(928,3383655),(938,1134987379305578550),(940,1860053722890649650),(947,11806479192864413949969),(954,37783433354935644885319712),(960,11437553318590417354790),(988,96718751479049957876768785),(1012,9408974512256620175567),(1016,4612235510912603635741),(1019,4685909879623765975069),(1021,105565398270016),(1023,14020556928097073471548),(1030,11806488200064071442464),(1032,126459138875433),(1033,13134545706772720951337),(1044,468410099401359392),(1056,12282003542),(1076,14093884489946423107615),(1086,15503990919),(1091,13909308957866978517030),(1092,1134992872366907445),(1093,1950115267191676969),(1094,140202833338525),(1099,77078356151936474907369655),(1105,886461786031288140784654999584),(1122,1148541615004549255),(1128,123159665098806),(1129,4686036001856560750623),(1136,14093884498192760234015),(1137,3416445),(1143,170428463505461),(1145,3383679),(1147,38388006873161902185701407),(1148,8859074590),(1149,16376283269),(1150,2056325),(1153,38388006873149807557795872),(1154,2576175536713955090868480648921148),(1157,15101075613),(1158,11806208974137992667153),(1161,2287643992259098345492),(1162,1396172513025105961),(1163,101709120978984),(1168,14093884498192558989367),(1178,140752589652128),(1189,1396151622304153631),(1191,963872030854643752),(1192,16980263069),(1197,1679517),(1204,123709756670111),(1206,3088705),(1222,106115221397640),(1223,14429487134),(1233,123708883902597),(1236,4095636594410358423596),(1238,15570935944),(1240,11806488217657465503775),(1242,38388006895662307465281567),(1246,1387141674270367780),(1247,1035953269224841246),(1248,1396149973036736550),(1252,140752589668545),(1254,15101313217),(1258,140200551833772),(1259,140204712960220),(1264,9297987763452651798652),(1265,8781663611061588770958),(1270,572025879132880958),(1272,1396151622304055327),(1273,9445881522749001547966),(1276,38386863053417298511790111),(1287,126038633730647414276530217),(1290,14093884496542821785631),(1300,140752589545631),(1304,38387896201692564555038751),(1308,14093884498192089145375),(1313,12349341829),(1321,15100780677),(1329,10671390774),(1333,117659959279749),(1334,1157548814124908680),(1349,14093884498192089227295),(1350,9297978754048064987190),(1354,14093884498192089202719),(1356,1139537163991171100),(1359,4686035992508094652447),(1362,1153061709319733421),(1363,1396185707164639263),(1365,468407350286786580),(1368,468410099535675424),(1370,4685941404821627338783),(1375,3837215534296405893149),(1393,9445881522749001416894),(1395,1035953270835454006),(1405,1396146124410396679),(1411,127557308579973),(1425,1720444882952659003),(1433,11806488233050628382752),(1434,108312969494662),(1441,11806479192865823432736),(1444,633902378433319108630298624204),(1451,981902380337037398),(1454,1860056471401144375),(1458,13208332683068297371689),(1460,15503966423),(1463,13134550211474074664996),(1475,127557309087877),(1476,123705863176220),(1477,1720444885033402462),(1485,1396172513025081351),(1493,633902378359595182179548192902),(1511,12349341831),(1516,11363649248705133297709),(1525,1144040764491153513),(1532,1802373),(1538,135255434215631),(1541,1044962122244219013),(1548,8523251547150365376678),(1553,1139548160517439645),(1560,11806353092076257116189),(1562,11806353092075787255839),(1565,13909417045358889328681),(1570,16980304029),(1574,572013781887410217),(1578,14020097521897922011165),(1584,15503843494),(1588,4612154428526923341853),(1594,139648648118398),(1600,1396151622304178207),(1603,105563787657280),(1605,9445881522749001294014),(1620,127557309087879),(1646,11437553313092724973609),(1654,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724502 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3643580af10a5 0x204034805710b1 0x2c48b800d01ba 0x2222001c0030196) (w 0xd6c0c8400b911a 0x4e25787d2801b 0x1a440e8405790f2 0x2640c740819712)) (q (w 0x4dc040821b0c8e 0x1abc39c80b500ae 0x149c3b687630dd2 0x21e412582af0c72) (w 0x37413280cd10e6 0x1b4375818e80af 0x26447180cd01d2 0x126a036c2dd1556))) (q (q (w 0x1b44148b4303ea 0x82401181270132 0x1abc4718c81137a 0x1db43b186f50dd2) (w 0x99406686391556 0xa4041805705ba 0x138437d40238006 0x15bc0a780bd0fd2)) (q (w 0x7c011856d17d6 0x20c06e80030906 0x126c47740238052 0x1f1455586470132) (w 0x120c00f888d0016 0x1abc6408bd90fca 0xa9c31c876d0dd2 0x3cc17888771196)))) (q (q (q (w 0xc06680830046 0x7a005c02904ca 0x120c0058023843e 0xd8419088f88017) (w 0xb0c0c180270472 0x26f40ab81c1052e 0x1ba437a806905ba 0x1db4357826510d6)) (q (w 0x374176856f0c72 0x9e001800b058a 0x9945ec80cd0419 0x2ac4165807c80af) (w 0xe7c08c83210eb2 0x254423687d908aa 0x15c0ea84c50492 0x9c45281e30c46))) (q (q (w 0x1abc37a88a110d6 0x1ba45cd87630e72 0x18e43b085270eda 0x99406e82ed0ade) (w 0x34001800b058a 0xa34064400b8016 0x120c022801e801b 0x2c001887910a6)) (q (w 0xd5c1ef40278052 0x7c0a7844d118a 0x21940e080bd0906 0x1a4014800b0006) (w 0x70402280d680af 0x20a411c829b00d2 0x3408682dd0052 0x9c241801f0536))))) (q (q (q (q (w 0x2faa013c0570006 0x120c00f8027008a 0x374014800300ae 0x1a416181b6804f) (w 0x9c10b80458382 0x2342013c00b0006 0x7a02bc865054a 0x15c0e9806d8906)) (q (w 0x8d2013c0270016 0x14ac44b40578c46 0x4ec4eb8aa5061e 0x27cc645834f0baa) (w 0xb6c618831715c6 0x1cbc34580570f76 0x1924311886b0c62 0x1f6001804480af))) (q (q (w 0x2e005802710b2 0x136426a80e90951 0x27b4558858d0806 0xb7406684ad06a2) (w 0x70404f40278646 0x1f4c09682a10422 0x2a7c2418069004e 0x15b401f89be804f)) (q (w 0x7c0348a9f004e 0xc00580dd0906 0x4b44b4807e804f 0x127c4798a8b0fa2) (w 0xd4405e844d0ec2 0x214c57382dd0c72 0xc241801f004e 0x8a013c0dd0016)))) (q (q (q (w 0x21da011c0270906 0x18e43b686e90772 0x2ea013c029042e 0x2a9c3f28027012a) (w 0x85c31c876d0dd2 0xc034802301e6 0x8e03e80290016 0x167c17384210121)) (q (w 0x12b455589ed0df2 0x37444e856f0c72 0x18f445082650646 0x29c3ec402785ba) (w 0x15bc03ecab5007f 0x374006889d021a 0xb7401388590536 0xc011889f0016))) (q (q (w 0x167c04882e6801b 0x18e446984dd1556 0x15bc3ec82e90282 0x263444e80bb0f76) (w 0x228413280dd00d2 0x2c31e8003113e 0x8c006886b012a 0x340228858801b)) (q (w 0x292006c0030046 0x227444f800b0ade 0x9e001802301ba 0x2ec3ec84cd044d) (w 0x9c43582b9012a 0x1db43b086e911e6 0x374034889d03ce 0x2294001800b0ce6)))))) (q (q (q (q (q (w 0xfa013c023001a 0x6043dd800b04d2 0x340138217114a 0x227c06e889d0ade) (w 0x9c03780030046 0x19cc011800d114a 0x24063400b8016 0x1f4a006c00b042a)) (q (w 0x1d8447988e10152 0x23ec4c7402390a6 0x89a013c45f0c46 0x21dc013803f89a6) (w 0x1db437488530046 0x2c31c876111e6 0x1745314023801a 0x31540d587b30fa2))) (q (q (w 0x238c3b686e90772 0x3431c80230ec6 0x1c401140278016 0x1f42022c00d0c72) (w 0x31143d987f70166 0x8c013804510c6 0x7a006c00d0016 0x36005800d0076)) (q (w 0x3cc06e89510f7d 0x15bc005800308be 0x9e54c88be8047 0x35401380d50045) (w 0x9e006800b0006 0x96005803b0049 0x3745734027804e 0x9c001800d008b)))) (q (q (q (w 0x21c42b782ae804f 0x34013800300bb 0x1c62aa8204804f 0x6ac03880a90fbd) (w 0x34001800b038a 0xc0228025004e 0x34001805d001a 0x9406e8bea804b)) (q (w 0x2c0048003001a 0xcd40ac89c0801b 0x18e43b686e9012a 0x188c0a5402580d2) (w 0x943f280278016 0x22fa022c00b0152 0x1140064027804e 0x3f40718022808b))) (q (q (w 0x1b5c06489bd021a 0x55c4e089130dc2 0x72c0eb815b0306 0x1a42b68265012a) (w 0x2a011c4d3066a 0x8c013405d8136 0x8c40eb40238006 0x169c0e58699028a)) (q (w 0x2a401187e5137e 0x2c004800300d2 0x34022856d012a 0x2a402e87a88047) (w 0x238c4798c5511c2 0x9e00587630ec2 0x2544da818304c1 0x9c31c856d04ca))))) (q (q (q (q (w 0x11406e89be808b 0x9c31c80690152 0x3401180030016 0xbc0e080308047) (w 0x3404a8069015a 0xc00580090046 0x2a410f87da8047 0x5c2012c00b004a)) (q (w 0xe0128003043e 0x8c001809d05a9 0x34005800908ee 0x188c47d810e8007) (w 0x8e005800308be 0x10dc0e08b07021d 0x2a43d987d1008e 0x2194006806900ba))) (q (q (w 0x8c431800b0012 0x28c1c840238006 0x3404a80ad05d6 0x2c001802310b6) (w 0x214a001c00b015e 0x2e0018871122a 0x6ac3d983c90351 0x1ba41dc87d104d2)) (q (w 0xc00486390eda 0x28c056801b0152 0x230448a82bc801b 0x1ba423b800b001a) (w 0xc00486390eda 0xf6c21286f28017 0xf0c5b483ab17f2 0x2a400d800b001b)))) (q (q (q (w 0x2e00480a3015a 0x2c02f805503c9 0x2e01d80af003e 0x2a9a011c38f0005) (w 0x9631c876d0dd2 0xc2b982771181 0x9e0058009001a 0x9e01386230291)) (q (w 0x15b460580151021 0x28c00d80270006 0x79200ac00b015a 0x2b400a802780be) (w 0x302c01b40158152 0x15d41584031804e 0x2bc00a40378ae6 0x2bc05c8852802b))) (q (q (w 0x21bc00488790fa6 0x21b42b988710aea 0x54001800b03d2 0x6943ed400b8152) (w 0xc16a88ab10b6 0x1db44458002802b 0xf6c02f822c808b 0x3ac4f683bd0876)) (q (w 0x117c4a8846d0352 0x2431c876d0dd2 0x11e3e884d30006 0x1ecc62a81b90351) (w 0x2174409839f008e 0x1db437480dd008a 0x18e43b188e30e72 0xaf2022c0030012))))))) (q (q (q (q (q (q (w 0x11dc02280479116 0x11600186390eda 0x1f7c460803f10bd 0x1ba423b8015008a) (w 0x18e43b088f30eda 0x3400d40158012 0x3605680270146 0x73a00ac009002a)) (q (w 0x1a742648935031a 0x1d8c4718053139a 0x5409f80090c72 0x6a4013c63d0016) (w 0x2431c876d0dd2 0x2c00a86cd0006 0xfc02388c0807f 0x2431c876d08ee))) (q (q (w 0x14a40ae403f8006 0x28c00589cd10fa 0x5401f8045889a 0x11c0138162808f) (w 0x9e00a800b06b6 0xfc01380450579 0x560578477002a 0x240068003006e)) (q (w 0x152c43e8030801b 0x1a7422684e503da 0x15b4006813f139a 0x2a40058009002a) (w 0x3602587a88017 0x2c3ec80290fc9 0xc44582b6802b 0xb92013c76d0016)))) (q (q (q (w 0x1ba464040318016 0x33b201bc6390eda 0x229444e824905fa 0xfe06e800b0006) (w 0x22240918a4313c1 0x9c01f802905de 0x543b686af0006 0x85c0d38031006e)) (q (w 0x9e001800b0c72 0x94018c4830321 0x672012c35b0016 0x1eec025803781ba) (w 0x5417880cd04a6 0x120c452876d004a 0x2c001863906b6 0x96013800b042e))) (q (q (w 0x7c55381390029 0xfe31c876d0dd2 0xae401f82a50575 0x9c1ad8025003e) (w 0x2272012c00b042e 0xb74676802781ba 0x1abc001800b10d6 0x9431c84830eda)) (q (w 0xfe005850511a2 0xb421187ff0f7d 0x12fc5e780c90036 0x55c000808f0132) (w 0x19c18f8319137a 0x61c4a582dd057e 0x238c3b686af0dd2 0x7c00186390ec6))))) (q (q (q (q (w 0x17c643402d84ca 0x2a9c3e9812d0192 0x24c07a8cec808b 0x2f3c31380bf10de) (w 0x1ed45c484b9038e 0x2c00f8003034e 0x6cc04c8000808f 0x4dc19880470436)) (q (w 0x1abc06680fb11de 0x1db4374826515f6 0x238c119803f005a 0xc0d386390ec6) (w 0x11443c8013004a 0x69c3b686e9005a 0x18e43b188e30466 0xfc00f80250006))) (q (q (w 0x214c03380b08003 0x601280030002 0x23cc00588e10321 0x2da009c6390ec2) (w 0x10042658b57082e 0x33b406c82cb0b3e 0x3744ad889d1116 0x18f43b088f3019a)) (q (w 0x77c3a786cf0f76 0x1d8c4718c5503fa 0x2c45086e919ba 0x18e43b686af047a) (w 0x2c00987d90006 0x4c3ec812b0322 0x4e241835b0016 0x32016c0dd0fb9)))) (q (q (q (w 0x33409c802d1216 0xd6c00186390eda 0x1ba45538013003e 0x1f82006c6390eda) (w 0x4c00f800d0272 0x18e43b686e9154e 0xfe06e8078801b 0x1a744e4816b0569)) (q (w 0x99c14387c6808b 0xe1c12f8257049e 0x1a74676804b0596 0x3344778317008a) (w 0x18e43b686af0dd2 0x7c09f835b0006 0x94000800d0026 0x11414388c6808b))) (q (q (w 0x34009801f027e 0x2344006c0250002 0x47407f40138016 0x1d8c00980b11216) (w 0x9432980030c72 0xaa000c00d0002 0x204c00b400d8016 0x26c416c839f082e)) (q (w 0x11b409d808510d2 0x25444ad8015141e 0x1db437a8249098a 0x1d8447987630e72) (w 0x52009c0030c72 0x1eec012c269014e 0x4147806f0026 0x674339800b114a)))))) (q (q (q (q (q (w 0x2c00f88a501ba 0x15c4b681e68027 0x188c06e8203033a 0x4c453800b0116) (w 0x2c00f88a50002 0x4c282800c8027 0x9140908828801b 0x4e00682dd0006)) (q (w 0x1161d5843d01bd 0x4009879d1082 0xec2009c00b0f76 0x21ac0008133055a) (w 0x7c00580130f76 0x108c1d988408027 0x12e0338002808f 0x3402580471139))) (q (q (w 0x14142a6886b0f76 0x4e00580010026 0xc06e80671139 0x3152023c00d0016) (w 0x4c006819106ee 0x2c000886b0a9a 0x1143aa400d808e 0x32009c28f0142)) (q (w 0x1c9415d404580da 0x34c49a80150d22 0x91425c8135001a 0x3401487a50006) (w 0xa400080450026 0x4e00581d5001a 0xdf41f28173001d 0x243401f40158d22)))) (q (q (q (w 0x18e43b686f50f42 0xc03380dd05ba 0x30201fc0450026 0x1f74201817700d6) (w 0x28541a8827f1646 0x22ec264863d0342 0xfc22980150a36 0x3743df81350972)) (q (w 0x1d8c471876d0dea 0xa431c876111e6 0x11403382dd06b6 0x4e0098003001a) (w 0x6a01fca530369 0x28406480ab00be 0x125c2814047855a 0x3b431a8c05002a))) (q (q (w 0x3d44388525089a 0x3fc40980d30a76 0x1ce400582af02be 0x141400186390ec6) (w 0x108c1cf84b91712 0x114000827510ee 0x12e00680290026 0x1145c480470f69)) (q (w 0x4e02580010026 0x4f400a80250575 0x21dc011844d0f4a 0x44009800d0052) (w 0x5da011c0450002 0x12407382f71666 0x5041a8827f094e 0x1d84479876d0dea))))) (q (q (q (q (w 0x9617480030c72 0x1384023c201001d 0x1d241dd863b0d06 0xc9411f86a500f6) (w 0x31a4110831b062e 0x82434884af005a 0xad4318802911c6 0x3fc00882af004a)) (q (w 0x4c01182e9008a 0xc00686390ec6 0x114c00a40018002 0x2c01b400d827a) (w 0x4e00180010aea 0x42ba800b004d 0x9624180238006 0xaba013c6911691))) (q (q (w 0xad40ed8a9f03ee 0x20442268201004e 0xa9c2b9856d01ba 0xc00085750026) (w 0x2c012801f0046 0xa4c01f87be8017 0xb41008027056a 0x374408844d014e)) (q (w 0x2c400882af05ba 0x8c012801f0016 0x15d42b68013054e 0x792000c0030002) (w 0xc2c6114003815a 0x1874145400b8002 0x4e000830b0a8e 0x2e262827d0015)))) (q (q (q (w 0x6b413181570515 0x5c4d481850f02 0x24140fc82cb05a2 0x1bd437486c711c6) (w 0x163c3b687631876 0xa3c06d86f90c72 0x5e00083230c7a 0x8e22b84a3019d)) (q (w 0x2482012c00103e5 0x18f44068b33032e 0xb62538656804f 0x106401bca8d0c0d) (w 0x43298237057a 0x1162698a30807f 0x12600084b90831 0x12e000800510d5))) (q (q (w 0x8944f1850d0be1 0xefc630819f045e 0x14e2e1843f10fa 0xfaa02ac0010511) (w 0x413740578002 0x17e000827080bb 0x253a033c0010831 0x423f406b8002)) (q (w 0x1c600084a080df 0x5ea03cc001098d 0x4288407f8002 0x20e00085388103) (w 0x16ca042c0010b21 0x42e8408b8002 0x24600085d2811f 0x17fa049c0010bf9)))))))) (q (q (q (q (q (q (q (w 0x400240958002 0x2660008218800b 0x198204dc0010439 0x4148409d8002) (w 0x2860008686813f 0x1a3a051c00101e1 0x404640a58002 0x2b600081ee811b)) (q (w 0x312058c0010859 0x406840b38002 0x2de0008668816b 0xaa205cc0010611) (w 0x417a40bb8002 0x30600081dc817f 0xa72062c0010749 0x40e440c78002))) (q (q (w 0x33e000816c8197 0x4c202cc00100b1 0x40a840d18002 0x35e000820e81ab) (w 0xf206cc00102d1 0x4044403d8002 0x36e000828a8113 0x90206fc0010209)) (q (w 0x411b40e18002 0x38e1b48a948003 0x5fa073ca430421 0x27b437c82d105c2) (w 0xd9c44e40e9920a 0x17841cf823b113e 0x186422f859d0bba 0x2c23680b50c1e)))) (q (q (q (w 0x131404a801312a2 0x24c001400b81ba 0x4e00e81d68007 0x3a049c2cb06a1) (w 0x2740658095980a 0x1ac05e889f0386 0x15d42b787bb0596 0x18f44f687f1008a)) (q (w 0x37408c889d00ae 0x18e45ae8760808b 0x27606e889d0aea 0x16c02080a51669) (w 0x114404382cb02b6 0x50c03a89f904ba 0x2f406480d914d6 0x27403580690382))) (q (q (w 0x464022808d0016 0x21ac3ec84cd0646 0x7c339800310b2 0xf841d582108007) (w 0x2e032857d08a2 0x1bd444f87b90f3a 0x15d431c876d1876 0x37444e806b0083)) (q (w 0x33c1d58034808b 0x48c094821100e6 0x70405e80e701b2 0x114020803580d2) (w 0x3740548859113a 0x104054886a8083 0x2bc001c01f0006 0xd601a87d88083))))) (q (q (q (q (w 0x1f2022c0df1081 0x35416580450aea 0x10406e889d00b2 0x2bc43540418006) (w 0xe00280030082 0x28c09d83c10035 0x2f45fc82cd00ce 0x16e12c800e8083)) (q (w 0x282001c4830005 0x36403f811700be 0x306202fc285032a 0x1f0402e819900f2) (w 0x37c072406b8f66 0x36c0f0817c80e7 0x1d665480c1033e 0x91c63083bf0876))) (q (q (w 0x183c308846f0116 0xe8c04a407981ba 0x19c236861908c2 0x186c5c3807480cf) (w 0x31841df8c050876 0x37403c8067048e 0x1e6014808c80eb 0x22e203ec07102f9)) (q (w 0x7a03fc0dd033a 0x227414080038006 0x21e06e88b901ba 0x21e043847700fd) (w 0x374001803b1139 0x27601d8002812b 0x1f7405ac12d0345 0x71c3df82e30526)))) (q (q (q (w 0xc0708057018e 0x318402340bd81ba 0xc05c80e30306 0x93402986fa808f) (w 0x37405c857d0402 0x313445a80470fba 0x2f4070828f0646 0x37404380950006)) (q (w 0x29c03087dc808f 0x17402c80bb0486 0x15c043804710ba 0x11e06e809501c2) (w 0xbea02cc2810375 0xec3dd40618ade 0x13743858484810f 0x6425384a30b1a))) (q (q (w 0xb8c08889030eea 0xc8c0668505010e 0x6600180d70c7a 0xc063803b0069) (w 0xa3c02c808d0032 0x4243c040198006 0x1be4210818904a2 0x1db4374832313da)) (q (w 0x18e43b188e3037a 0xd6023863d0aea 0x1e040ab826301b5 0xd741658185035a) (w 0xd4013890501d2 0x1b1c47188f3037a 0x1d842c786f50dd2 0x18e437c876d0ec6)))))) (q (q (q (q (q (w 0x23431e80190aea 0xc147832300b2 0xaa00cc047019a 0x9e282808d0502) (w 0xd642c845f007d 0xfe001804505fd 0xd642c809f0069 0x2ec06882430c0d)) (q (w 0xfc2ba803500ba 0xc02b8019004e 0x2740254019808e 0xefc00740198032) (w 0xd602b81c6804f 0x1cf201fc0c70006 0xb8c558810d0236 0x162c01487a90fca))) (q (q (w 0x6431c87610646 0x1f445458216808b 0x127c049404b88ee 0xa406880d5011a) (w 0x1d8447980450096 0x2d4022c0190c72 0xfe0638003007e 0x28e400080df0ff5)) (q (w 0x194404680b50fa6 0xfc23b8003000a 0x6431c876111e6 0x804013403f818e) (w 0x26fc013c44d059a 0x1f02043c0dd0172 0xa4c307849f00ce 0x98c121803d11ee)))) (q (q (q (w 0x1e243b986e91296 0x18f40438a8b0b16 0xd402b8029011a 0xb8c149403d8006) (w 0xa4043808d00d6 0xc01a835b00ae 0xf600180b5007a 0xf412580b9004d)) (q (w 0x31c01f856f000a 0x37400c80470006 0xf603c8018804f 0x23cc49084d9002d) (w 0x11c2ba86390ec2 0xdc12640178032 0x12c001865301a6 0x18e43b088f3002e))) (q (q (w 0x2ec02380190aea 0x11200bc027007a 0x39a01ac003006a 0x5c01a8037825a) (w 0x11c01385750006 0xd600287d2802f 0x5840d7802116dd 0x1b443678701000e)) (q (w 0x6c4204826d0da6 0x62c12880610312 0x1db436386e90a4e 0x1d043b188e30e72) (w 0x11c2ba86390ec2 0x1ed2003c63d0032 0x14c0074021800a 0x21c4100857d049a))))) (q (q (q (q (w 0xb201fc0050172 0x14439402d8b3e 0xd4003803e808b 0x23cc00180011472) (w 0x9c2ba86390ec2 0x33401e8019008e 0x2ec0e34001802e 0x6c4028400780ae)) (q (w 0x84c068403f8a4e 0xfc12d84170022 0x88c1978b8b0046 0x23cc3a0800309b6) (w 0xb402280cd0ec2 0x15d431c876311c6 0xda008c0470032 0x8400880350176))) (q (q (w 0x9c0018001000e 0x152000c03d002e 0xb32001c0dd00fa 0x29b4020400780b6) (w 0x804003844d00d2 0x3740e0844d0172 0xa424188a9000f 0x406e80c705da)) (q (w 0x31c03480c88023 0x404b8404802f 0x60c0e080128033 0x8e40ef874f0032) (w 0x1d040528c351146 0xb2c16782df0dea 0x18e455f876d0ec2 0xaf416b856f05e6)))) (q (q (q (w 0x416481fb0002 0x4c02c82d48027 0x400880c7016e 0xa52009c08d0052) (w 0x31c15e80a104c6 0x13f411440198002 0x2a4453809b0e5e 0x2b404540218002)) (q (w 0x82011c8f9019e 0x2340098029018e 0x3c27a80988027 0x1a2c0428273048e) (w 0x401c40218e5e 0x2ac41658018804f 0x31c01183210232 0x1db43748001057a))) (q (q (w 0x66008856f0c72 0xb24179832118d1 0x402b80b5038e 0x15bc15e801905aa) (w 0x406380110026 0x660ef80268023 0xf8407783c10121 0x3c21d8041059a)) (q (w 0x256c00b80690386 0x5e0e08057018e 0x7c32980c7000d 0x4600880130906) (w 0x4e17183810fe1 0x6a008c0730021 0x20c142808b0086 0x15c01280c5015a))))))) (q (q (q (q (q (w 0x31c00888c1005e 0x1a402f401b8002 0x400882c5018e 0x4c00382d48023) (w 0x324086801705e6 0x229401180690642 0x216406380110002 0x1a008c01b0012)) (q (w 0x4403680c70052 0x1443c400780e6 0xc2008c001000e 0x400380110012) (w 0x28c00e89ac8027 0x13ac270850f001e 0x1a440a781c103a2 0x4c002800710da))) (q (q (w 0x4400481910052 0x7fa003c001000e 0x2403f40118002 0x1f6437489f08027) (w 0xb4c0f380210eda 0x400381890aa6 0x23400480050052 0x227c2be8074802f)) (q (w 0x2400b8029000e 0x44009808d00ae 0x4e0088009042e 0x406e848305d9) (w 0xc7c18c8018802f 0x149c0c488870532 0x1db437485751142 0x6600387610e82)))) (q (q (q (w 0x32a40cf822500c5 0xb142be8c61077e 0x105c21d85c70032 0x18e40e1895b001e) (w 0x194c02b82d30aea 0x400380dd0012 0xb1200cc0170906 0x18fc005825516ca)) (q (w 0x197c32d879d0b3e 0xbdc18f82450fb2 0x2afc37a88e30e82 0x47c2528ab11052) (w 0xd943b687630ec2 0x15d416b863905e6 0x33400080070012 0xb4c008801f002e))) (q (q (w 0x4c00c806d0002 0x4e002801f0022 0x44009800911a1 0x82c0478baa8027) (w 0x30c0a183e10abe 0x23f423080ef0b96 0xa8c0458a4317f2 0x2ac05780b313aa)) (q (w 0x2c400180710066 0x1405d80a701aa 0x1c318805d00ae 0x1da008c0130022) (w 0x9ac07687a7009a 0x12409a80bf058e 0x21e402b804f06fe 0x2e4100800f000a))))) (q (q (q (q (w 0x22ec2ba80b110ca 0x4e06e80070002 0x31d40e685e50585 0x1e9c51480650016) (w 0x2afc3b387e707ee 0x1bd400987c705c6 0xaec2ba86390eda 0x21e400788a710ca)) (q (w 0x80405c803b0162 0x4445d802f000a 0x2e06e80070002 0x2e409a81790029) (w 0x15d455f87d88027 0xbb41b287bb095e 0x141442c802b05a6 0x1c00480050022))) (q (q (w 0x10d2000c00101ba 0x16d41e685ef02a6 0x1fa42a8835300de 0x34257807b0b8e) (w 0x13ac22680050d22 0x1c05c8201001e 0x4c000802901ba 0xcda000c00b0022)) (q (w 0x2044ea80890a2e 0xc038812f1346 0x17405d80b101a2 0x4c02b80090002) (w 0x1c008800b0a0a 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2724502 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u121 Z2930 121)⟩,⟨⟨(R Z348 u69 69),Z4086,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1325,(R Z2217 u108 108),Z3259⟩,⟨(R u75 Z755 75),Z1540,Z2432,Z3641⟩,⟨Z934,Z1653,(R u100 Z2683 100),Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u121 Z2977 121)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4127,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R u75 Z1387 75),Z2332,Z3321⟩,⟨Z797,Z1559,(R Z2486 u108 108),Z3725⟩,⟨Z984,(R (R Z1734 u36 36) u42 42),Z2771,Z3910⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4037,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1194,Z2046,(R u57 Z3112 57)⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4153,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,(R u85 Z1481 85),(R u106 Z2372 106),Z3508⟩,⟨Z823,Z1586,Z2579,Z3784⟩,⟨Z1022,(R u100 Z1798 100),(R u120 Z2837 120),Z3954⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4060,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1229,(R u121 (R u106 Z2096 106) 121),Z3198⟩,⟨Z671,Z1515,Z2411,Z3574⟩,⟨Z899,(R (R Z1628 u28 28) u64 64),Z2641,Z3858⟩,⟨(R u85 Z1060 85),(R (R u100 Z1870 100) u108 108),(R u120 Z2899 120),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u121 Z2934 121)⟩,⟨⟨Z403,Z4090,Z403,Z403⟩,(R Z1338 u74 74),(R u37 Z2287 37),Z3263⟩,⟨(R u75 Z768 75),Z1544,(R u44 Z2448 44),Z3663⟩,⟨Z945,Z1657,(R u120 (R u100 Z2692 100) 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R u121 Z2981 121)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z4133,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,(R u76 Z1423 76),(R Z2351 u42 42),Z3328⟩,⟨(R u76 Z808 76),Z1563,(R u121 Z2516 121),Z3737⟩,⟨Z990,(R u106 (R u100 Z1752 100) 106),(R u120 Z2791 120),Z3940⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,Z1213,(R u120 Z2051 120),(R u121 Z3132 121)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4161,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,Z1496,Z2382,Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),Z1592,Z2589,Z3810⟩,⟨Z1030,Z1808,(R u120 Z2841 120),Z3961⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4066,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 Z1245 57),(R u106 Z2160 106),Z3206⟩,⟨Z687,Z1519,Z2415,Z3579⟩,⟨Z920,(R (R Z1632 u28 28) u64 64),Z2645,Z3862⟩,⟨(R u85 Z1066 85),(R u101 Z1890 101),(R u120 Z2906 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z415 1),Z4094,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1362 u11 11) u28 28),(R u101 Z2310 101),(R u120 Z3298 120)⟩,⟨Z780,Z1548,Z2470,Z3670⟩,⟨Z967,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R u121 Z3038 121)⟩,⟨⟨(R u75 Z550 75),Z4139,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1431,(R u106 Z2361 106),Z3341⟩,⟨(R u76 Z814 76),Z1570,Z2554,Z3759⟩,⟨(R Z1014 u28 28),Z1757,(R u120 Z2795 120),Z3944⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4049,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1218 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z3144 121)⟩,⟨Z645,Z1504,Z2390,Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),Z1599,Z2593,Z3821⟩,⟨Z1037,(R u100 Z1854 100),Z2858,Z3965⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R (R u106 (R Z2167 u74 74) 106) u108 108),Z3210⟩,⟨(R Z718 u74 74),Z1529,Z2420,Z3616⟩,⟨Z925,Z1637,Z2651,Z3868⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),(R u120 Z2910 120),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z465,Z4102,Z465,Z465⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u101 Z2320 101),(R u120 Z3305 120)⟩,⟨Z787,Z1554,(R Z2482 u108 108),Z3719⟩,⟨Z971,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u100 Z2042 100),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u75 Z556 75),Z4146,(R u75 Z556 75),(R u75 Z556 75)⟩,(R Z1442 u124 124),(R u106 Z2368 106),Z3417⟩,⟨Z819,Z1582,Z2564,Z3776⟩,⟨Z1018,Z1785,Z2823,Z3948⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4055,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1224 120),(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z666 u69 69),Z1511,Z2399,Z3566⟩,⟨Z894,Z1605,(R Z2616 u59 59),Z3833⟩,⟨Z1041,(R (R u100 Z1865 100) u108 108),(R u120 Z2892 120),Z3971⟩⟩,⟨⟨⟨Z308,Z4078,Z308,Z308⟩,(R (R Z1310 u28 28) u58 58),(R u44 Z2172 44),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z723 u74 74),Z1536,Z2426,Z3633⟩,⟨Z930,Z1646,(R u100 Z2676 100),Z3876⟩,⟨(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3998,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R u121 Z2931 121)⟩,⟨⟨(R Z352 u69 69),Z4087,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1335 u74 74),(R u60 (R u44 Z2229 44) 60),Z3260⟩,⟨(R u75 Z756 75),Z1541,Z2434,Z3642⟩,⟨Z936,Z1654,(R u120 (R u100 Z2685 100) 120),Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z4128,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,Z1389,Z2339,Z3322⟩,⟨(R u76 Z804 76),Z1560,(R Z2487 u108 108),Z3726⟩,⟨Z985,(R u106 (R u100 Z1749 100) 106),(R Z2776 u56 56),Z3913⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4040,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1196,(R u100 Z2048 100),(R u57 Z3117 57)⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z4158,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,(R u85 Z1482 85),(R u106 Z2373 106),Z3509⟩,⟨Z827,Z1587,Z2580,Z3787⟩,⟨Z1026,(R u100 Z1799 100),(R u120 Z2838 120),Z3956⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4063,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1235,(R u121 (R u106 Z2100 106) 121),Z3200⟩,⟨Z677,Z1516,Z2412,Z3575⟩,⟨Z901,(R (R Z1629 u28 28) u64 64),Z2642,Z3859⟩,⟨(R u85 Z1061 85),(R u37 Z1878 37),(R u120 Z2902 120),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,(R Z1339 u74 74),Z2299,(R u120 Z3292 120)⟩,⟨(R u75 Z769 75),Z1545,(R Z2459 u64 64),Z3665⟩,⟨Z946,Z1658,Z2700,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z4134,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,Z1425,(R u106 Z2356 106),Z3333⟩,⟨(R u76 Z809 76),Z1565,Z2537,Z3742⟩,⟨Z993,(R u106 (R u100 Z1753 100) 106),(R u120 Z2792 120),Z3941⟩⟩,⟨⟨⟨Z147,Z4044,Z147,Z147⟩,Z1214,Z2052,(R u121 Z3137 121)⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,Z1500,Z2385,Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),Z1595,Z2590,Z3816⟩,⟨Z1031,Z1817,(R u120 Z2842 120),Z3962⟩⟩,⟨⟨⟨Z284,Z4069,Z284,Z284⟩,(R u57 Z1248 57),(R (R u106 Z2164 106) u108 108),Z3207⟩,⟨Z699,Z1520,Z2416,Z3598⟩,⟨Z921,Z1634,Z2646,Z3863⟩,⟨(R u85 Z1068 85),(R u101 Z1891 101),(R u120 Z2907 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4099,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2311 101),(R u120 Z3299 120)⟩,⟨Z781,Z1550,Z2475,Z3703⟩,⟨Z968,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨⟨(R u75 Z551 75),Z4140,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u76 Z1432 76),(R u106 Z2362 106),Z3351⟩,⟨(R u76 Z815 76),Z1571,Z2560,Z3762⟩,⟨(R Z1015 u28 28),(R u106 Z1758 106),Z2796,Z3945⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4050,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1219,(R u120 Z2057 120),Z3158⟩,⟨Z648,Z1506,Z2392,Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),Z1600,Z2594,Z3823⟩,⟨Z1038,(R u100 Z1856 100),(R u120 Z2886 120),Z3966⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4073,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1271 121),(R u106 (R Z2168 u74 74) 106),Z3211⟩,⟨(R Z719 u74 74),Z1530,Z2421,Z3618⟩,⟨Z926,Z1640,(R u60 Z2656 60),Z3873⟩,⟨Z1076,(R u101 Z1896 101),(R u120 Z2911 120),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R u121 Z2943 121)⟩,⟨⟨Z476,Z4124,Z476,Z476⟩,(R u75 Z1373 75),(R u101 Z2322 101),Z3306⟩,⟨Z791,Z1556,(R Z2483 u108 108),Z3721⟩,⟨Z972,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4034,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1187,(R u120 (R u100 Z2043 100) 120),Z3105⟩,⟨⟨(R u75 Z557 75),Z4147,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u21 Z1462 21),Z2369,Z3465⟩,⟨(R u76 Z820 76),Z1583,(R Z2565 u58 58),Z3778⟩,⟨Z1019,(R Z1787 u36 36),Z2824,Z3951⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4056,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1226 120),(R u57 Z2083 57),(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z668 u69 69),Z1512,Z2401,Z3568⟩,⟨Z896,Z1606,(R Z2618 u59 59),Z3835⟩,⟨(R u21 Z1044 21),(R (R u100 Z1866 100) u108 108),(R u120 Z2893 120),Z3972⟩⟩,⟨⟨⟨Z335,Z4083,Z335,Z335⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2196 u11 11) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨Z724,Z1537,Z2427,Z3635⟩,⟨Z931,Z1648,Z2677,Z3878⟩,⟨(R u21 Z1081 21),Z1905,(R u57 Z2927 57),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3999,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u121 Z2932 121)⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,Z1336,(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3261⟩,⟨(R u75 Z757 75),Z1542,Z2435,Z3644⟩,⟨Z941,Z1655,(R u120 Z2686 120),Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4019,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u121 Z2979 121)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4131,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,Z1421,Z2345,Z3325⟩,⟨Z806,Z1561,Z2488,Z3727⟩,⟨Z988,(R u100 Z1750 100),(R Z2777 u56 56),Z3916⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4041,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1199,(R u120 (R u100 Z2049 100) 120),(R u57 Z3118 57)⟩,⟨⟨(R u76 (R u75 Z599 75) 76),Z4159,(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,(R u85 Z1487 85),(R u106 Z2374 106),Z3512⟩,⟨Z830,Z1588,Z2583,Z3789⟩,⟨Z1027,(R u100 Z1800 100),(R u120 Z2839 120),Z3959⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4064,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z3204⟩,⟨Z683,Z1517,Z2413,Z3577⟩,⟨Z903,(R Z1630 u64 64),Z2643,Z3860⟩,⟨(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2903 120),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,(R Z1340 u74 74),(R u101 Z2304 101),Z3293⟩,⟨Z777,Z1546,Z2464,Z3666⟩,⟨Z954,Z1659,(R u37 (R u21 Z2710 21) 37),Z3897⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4025,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R u101 Z1997 101),(R u121 Z3036 121)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z4135,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,(R u76 Z1426 76),Z2358,Z3337⟩,⟨(R u76 Z810 76),Z1566,Z2541,Z3756⟩,⟨(R Z1011 u28 28),(R u100 Z1754 100),(R u120 Z2793 120),Z3942⟩⟩,⟨⟨⟨Z153,Z4045,Z153,Z153⟩,(R u120 Z1215 120),(R u120 (R u100 Z2054 100) 120),(R u121 Z3138 121)⟩,⟨Z621,Z1501,Z2388,Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,Z2591,Z3818⟩,⟨Z1032,(R u100 Z1847 100),Z2849,Z3963⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,(R u57 Z1251 57),(R (R u106 (R Z2165 u74 74) 106) u108 108),Z3208⟩,⟨Z712,Z1521,Z2417,Z3614⟩,⟨Z923,Z1635,Z2647,Z3864⟩,⟨(R u85 Z1069 85),(R u101 Z1892 101),(R u120 Z2908 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4100,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u101 Z2313 101),Z3300⟩,⟨Z785,Z1551,Z2476,Z3716⟩,⟨Z969,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3901⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4029,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1170 85),Z2009,(R u121 Z3040 121)⟩,⟨⟨(R u75 Z554 75),Z4141,(R u75 Z554 75),(R u75 Z554 75)⟩,(R u76 Z1434 76),(R u106 Z2366 106),Z3352⟩,⟨(R u76 Z816 76),Z1572,(R Z2562 u58 58),Z3763⟩,⟨Z1016,Z1765,Z2804,Z3946⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4051,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u120 Z1221 120),Z2064,Z3178⟩,⟨Z651,Z1507,Z2394,Z3563⟩,⟨(R u85 (R u65 Z875 65) 85),Z1602,Z2601,Z3825⟩,⟨Z1039,(R u100 Z1857 100),(R u120 Z2887 120),Z3967⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4074,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1274 121),(R (R u106 (R Z2169 u74 74) 106) u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z720 u74 74),Z1532,Z2424,Z3619⟩,⟨Z927,Z1641,(R u60 Z2662 60),Z3874⟩,⟨(R u21 Z1077 21),(R u101 Z1898 101),(R u57 Z2923 57),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4125,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u75 Z1375 75),Z2325,(R u120 Z3310 120)⟩,⟨Z792,Z1557,(R Z2484 u108 108),Z3722⟩,⟨Z980,(R u101 (R u65 Z1704 65) 101),Z2753,Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,(R u100 Z2044 100),(R u57 Z3106 57)⟩,⟨⟨(R u75 Z558 75),Z4149,(R u75 Z558 75),(R u75 Z558 75)⟩,(R u85 Z1475 85),Z2370,Z3467⟩,⟨(R u76 Z821 76),Z1584,(R Z2566 u58 58),Z3780⟩,⟨Z1020,(R u100 Z1796 100),(R Z2829 u56 56),Z3952⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4057,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1227 120),(R Z2086 u42 42),(R Z3183 u58 58)⟩,⟨(R Z669 u69 69),Z1513,Z2402,Z3570⟩,⟨Z897,Z1620,Z2627,Z3841⟩,⟨(R u21 Z1049 21),(R (R u100 Z1868 100) u108 108),(R u120 Z2896 120),Z3973⟩⟩,⟨⟨⟨Z346,Z4084,Z346,Z346⟩,(R (R Z1312 u28 28) u58 58),(R u75 Z2214 75),(R Z3237 u59 59)⟩,⟨(R Z747 u11 11),Z1538,Z2428,Z3637⟩,⟨Z932,Z1650,(R u120 (R u100 Z2679 100) 120),Z3879⟩,⟨(R u21 Z1083 21),(R u37 Z1906 37),(R u57 Z2928 57),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u121 Z2933 121)⟩,⟨⟨Z402,Z4089,Z402,Z402⟩,(R Z1337 u74 74),(R u37 Z2278 37),Z3262⟩,⟨(R u75 Z767 75),Z1543,(R u44 Z2442 44),Z3661⟩,⟨Z944,Z1656,(R u100 Z2689 100),Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z4132,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,Z1422,Z2349,Z3327⟩,⟨Z807,Z1562,(R u57 Z2490 57),Z3735⟩,⟨Z989,(R u100 Z1751 100),(R u120 Z2790 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1206 u56 56),(R u100 Z2050 100),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z608 76),Z4160,(R u76 Z608 76),(R u76 Z608 76)⟩,(R u85 Z1490 85),Z2379,Z3515⟩,⟨(R u21 (R u1 Z836 1) 21),Z1589,Z2588,Z3792⟩,⟨Z1029,(R u100 Z1801 100),(R u120 Z2840 120),Z3960⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4065,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1242 57),(R u121 Z2109 121),Z3205⟩,⟨Z684,Z1518,Z2414,Z3578⟩,⟨Z906,(R (R Z1631 u28 28) u64 64),Z2644,Z3861⟩,⟨(R u85 Z1064 85),(R u101 Z1889 101),(R u120 Z2904 120),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,Z1341,(R u101 Z2307 101),Z3294⟩,⟨Z779,Z1547,Z2465,Z3668⟩,⟨Z956,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u121 Z3037 121)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z4136,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,(R u76 Z1428 76),Z2359,Z3339⟩,⟨Z813,Z1569,Z2548,Z3758⟩,⟨(R Z1013 u28 28),(R u106 Z1756 106),(R u120 Z2794 120),Z3943⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4048,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u120 Z1217 120),(R u100 Z2055 100),(R u121 Z3143 121)⟩,⟨Z622,Z1503,Z2389,Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),Z1598,Z2592,Z3820⟩,⟨Z1036,(R u100 Z1848 100),Z2850,Z3964⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4071,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1265 121),(R (R u106 (R Z2166 u74 74) 106) u108 108),Z3209⟩,⟨Z713,Z1527,Z2418,Z3615⟩,⟨Z924,Z1636,(R u60 Z2649 60),Z3866⟩,⟨(R u85 Z1073 85),(R u101 Z1894 101),(R u120 Z2909 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z1958,(R u121 Z2941 121)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4101,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u101 Z2317 101),(R u120 Z3304 120)⟩,⟨Z786,Z1553,Z2477,Z3718⟩,⟨Z970,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,Z2011,(R u121 Z3041 121)⟩,⟨⟨(R u75 Z555 75),Z4143,(R u75 Z555 75),(R u75 Z555 75)⟩,(R u76 Z1437 76),(R u106 Z2367 106),Z3413⟩,⟨Z818,Z1580,(R Z2563 u58 58),Z3775⟩,⟨Z1017,Z1782,Z2806,Z3947⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4052,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u120 Z1223 120),(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64)⟩,⟨Z654,Z1510,Z2395,Z3564⟩,⟨Z883,Z1604,(R Z2615 u59 59),Z3830⟩,⟨Z1040,(R u100 Z1860 100),(R u120 Z2888 120),Z3968⟩⟩,⟨⟨⟨Z305,Z4077,Z305,Z305⟩,Z1288,Z2170,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z722 u74 74),Z1533,Z2425,Z3620⟩,⟨Z929,Z1643,(R u120 Z2674 120),Z3875⟩,⟨(R u21 Z1078 21),(R u101 Z1901 101),(R u57 Z2924 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R u121 Z2945 121)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z4126,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R u75 Z1377 75),Z2329,(R Z3313 u124 124)⟩,⟨Z793,Z1558,Z2485,Z3724⟩,⟨Z983,Z1712,Z2770,Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1193,(R u120 Z2045 120),(R u57 Z3111 57)⟩,⟨⟨(R u75 Z564 75),Z4152,(R u75 Z564 75),(R u75 Z564 75)⟩,(R u85 Z1478 85),Z2371,Z3491⟩,⟨(R u76 Z822 76),Z1585,(R Z2567 u58 58),Z3783⟩,⟨Z1021,(R u100 Z1797 100),(R Z2830 u56 56),Z3953⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4058,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u120 Z1228 120),(R u121 (R u106 Z2093 106) 121),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z670 u69 69),Z1514,Z2409,Z3572⟩,⟨Z898,(R Z1627 u28 28),Z2630,Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1869 100) u108 108),(R u120 Z2898 120),Z3974⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4085,(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R u75 Z2216 75),Z3258⟩,⟨(R Z749 u11 11),Z1539,Z2430,Z3639⟩,⟨Z933,Z1652,(R u120 Z2680 120),Z3880⟩,⟨(R u21 Z1085 21),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
