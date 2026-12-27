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
private def s1970203 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953526441) (lf 1612349146651181126) (lf 13087703092)) (node (lf 10671546503) (lf 106115691421873) (lf 2023635) (lf 10671546503)) (node (lf 99517413499013) (lf 1925339) (lf 3326211) (lf 99517413499013)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3383707) (lf 12819243183))) (node (node (lf 11074084997) (lf 33538661785629) (lf 1908905) (lf 117660629778496)) (node (lf 120407060603027) (lf 1614019) (lf 17114783959) (lf 120407060603027)) (node (lf 127005338443943) (lf 14966972615) (lf 3522861) (lf 127005338443943)) (node (lf 11879686313) (lf 69825364418591) (lf 123155772080156) (lf 11879686313))) (node (node (lf 11342520455) (lf 7084401006900703232156) (lf 139104127590573) (lf 1925187)) (node (lf 35736342749213) (lf 56630687883271) (lf 139104664527069) (lf 35736342749213)) (node (lf 128104984289447) (lf 1794259) (lf 3227973) (lf 128104984289447)) (node (lf 1387141674136125476) (lf 140202699514015) (lf 12080021539) (lf 1387141674136125476))) (node (node (lf 1543675923) (lf 106115691307167) (lf 15638077617) (lf 138553498501216)) (node (lf 417827) (lf 14027366537) (lf 1148553160883421374) (lf 417827)) (node (lf 1417261) (lf 122609976533143) (lf 3359079) (lf 1417261)) (node (lf 135802505322647) (lf 8634112179769926238370) (lf 1925155) (lf 135802505322647)))) (node (node (node (lf 1597573) (lf 94905178124558541550665754) (lf 131407277777063) (lf 138550545711156)) (node (lf 14429905047) (lf 106115557171377) (lf 2056371) (lf 14429905047)) (node (lf 8412526040113757855906) (lf 14027432133) (lf 3178761) (lf 8412526040113757855906)) (node (lf 16040452263) (lf 14832853149) (lf 3211649) (lf 16040452263))) (node (node (lf 2617434119) (lf 139101174472891) (lf 1941739) (lf 12885778496)) (node (lf 981886983952621714) (lf 1613893) (lf 16577650871) (lf 981886983952621714)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 3473717) (lf 6715398561535624495238)) (node (lf 1466419) (lf 123710025162959) (lf 10603487262) (lf 1466419))) (node (node (lf 1122437) (lf 35738356211743) (lf 17114718439) (lf 17046683715)) (node (lf 15100813471) (lf 13893165191) (lf 1139548161054572732) (lf 15100813471)) (node (lf 8560081976655523119240) (lf 14698569875) (lf 3244363) (lf 8560081976655523119240)) (node (lf 846777897163571364) (lf 1843297) (lf 12885426211) (lf 846777897163571364))) (node (node (lf 14161240211) (lf 140200551866551) (lf 130857723101360) (lf 139653278580836)) (node (lf 1466531) (lf 127556637982856) (lf 1040449) (lf 1466531)) (node (lf 11879686309) (lf 1108003719927611542) (lf 3539303) (lf 11879686309)) (node (lf 9076653869361651925142) (lf 13134568224772871192612) (lf 17046683683) (lf 9076653869361651925142)))) (node (node (node (lf 1335443) (lf 16845873339) (lf 9076843046387410583718) (lf 13087719478)) (node (lf 12416376969) (lf 869299194305118368) (lf 9224480056518695862450) (lf 12416376969)) (node (lf 1368103) (lf 15906480325) (lf 3375401) (lf 1368103)) (node (lf 26941055115281) (lf 139103322218701) (lf 117657408552976) (lf 26941055115281))) (node (node (lf 11208302727) (lf 106115557138589) (lf 1941613) (lf 14362001475)) (node (lf 990895282853224602) (lf 13758931077) (lf 17114833147) (lf 990895282853224602)) (node (lf 1384489) (lf 14027448465) (lf 3473719) (lf 1384489)) (node (lf 3691405331) (lf 123710025097375) (lf 13087522846) (lf 3691405331))) (node (node (lf 112710479093893) (lf 34638307647519) (lf 17114718383) (lf 126458199326806)) (node (lf 123708011454621) (lf 127008023109831) (lf 8523735103) (lf 123708011454621)) (node (lf 10994736881380318609442) (lf 16376283332) (lf 3539287) (lf 10994736881380318609442)) (node (lf 1098981675319574692) (lf 123709958095056) (lf 1597603) (lf 1098981675319574692))) (node (node (lf 1237015) (lf 140200551768223) (lf 1666398938913718322) (lf 16912449643)) (node (lf 55528894308389) (lf 1695949) (lf 794689) (lf 55528894308389)) (node (lf 15906218149) (lf 23086235734) (lf 3359091) (lf 15906218149)) (node (lf 106115288719541) (lf 130307766132901) (lf 13087604776) (lf 106115288719541)))) (node (node (node (lf 4630585349) (lf 33539064504349) (lf 1908967) (lf 138550679928886)) (node (lf 101165808402568) (lf 565315) (lf 2007269) (lf 101165808402568)) (node (lf 56628540153895) (lf 7449731143) (lf 3162411) (lf 56628540153895)) (node (lf 11879702697) (lf 16980353181) (lf 10469269532) (lf 11879702697))) (node (node (lf 13356032135) (lf 139101174472861) (lf 15906676909) (lf 15301640259)) (node (lf 86441664369572614550765582) (lf 15369609413) (lf 17114816699) (lf 86441664369572614550765582)) (node (lf 97318121824421) (lf 1843409) (lf 3375425) (lf 97318121824421)) (node (lf 12550856883) (lf 140202699612319) (lf 138549069316126) (lf 12550856883))) (node (node (lf 43432789811215) (lf 106115691405471) (lf 9372022478413690945710) (lf 125359358771296)) (node (lf 123708011454609) (lf 15637995717) (lf 1148555360443678942) (lf 123708011454609)) (node (lf 1925295) (lf 6376054855) (lf 3375461) (lf 1925295)) (node (lf 1396149973036711958) (lf 123709823778976) (lf 15033720928) (lf 1396149973036711958))) (node (node (lf 47832446984199) (lf 1581121) (lf 2007251) (lf 139654889193596)) (node (lf 125905692598437) (lf 1695939) (lf 3195139) (lf 125905692598437)) (node (lf 7449485359) (lf 16846151899) (lf 3449251) (lf 7449485359)) (node (lf 12953526455) (lf 8707908163813707907236) (lf 138549740404776) (lf 12953526455))))) (node (node (node (node (lf 1106053) (lf 864792845495992488) (lf 1612349146651181094) (lf 117659824472116)) (node (lf 14429708439) (lf 106115691421857) (lf 2023603) (lf 14429708439)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 3350935) (lf 125906229502117)) (node (lf 11879702671) (lf 15101305051) (lf 3408255) (lf 11879702671))) (node (node (lf 13221568645) (lf 68723570810909) (lf 1925227) (lf 123158187999296)) (node (lf 981871590655615122) (lf 1630403) (lf 17114783927) (lf 981871590655615122)) (node (lf 100616656707719) (lf 16040714439) (lf 3178801) (lf 100616656707719)) (node (lf 12953460909) (lf 123710025195735) (lf 15771861020) (lf 12953460909))) (node (node (lf 1122439) (lf 9298023808194401632412) (lf 9298226494919463764140) (lf 1925315)) (node (lf 53328528793629) (lf 12027664488512300269574) (lf 139104127525053) (lf 53328528793629)) (node (lf 97318121808009) (lf 1728659) (lf 3293509) (lf 97318121808009)) (node (lf 1387141674136125460) (lf 8265145767599913156766) (lf 12080930868) (lf 1387141674136125460))) (node (node (lf 10403111059) (lf 140200686117039) (lf 130857723298000) (lf 139653010145376)) (node (lf 811043) (lf 15637979273) (lf 1040509) (lf 811043)) (node (lf 4094042157) (lf 1108007568553951430) (lf 3408231) (lf 4094042157)) (node (lf 135801968320663) (lf 1876069) (lf 1925283) (lf 135801968320663)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 9076870068535266394310) (lf 139650057355316)) (node (lf 118209782145171) (lf 106115557171361) (lf 1859795) (lf 118209782145171)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 3408159) (lf 8412490009117514285188)) (node (lf 16040583343) (lf 15101305037) (lf 3342721) (lf 16040583343))) (node (node (lf 4764917767) (lf 139100906021045) (lf 1958123) (lf 15772155968)) (node (lf 33537051025429) (lf 1459208065340948484) (lf 2056315) (lf 33537051025429)) (node (lf 8486322024707362447522) (lf 15101206735) (lf 3522869) (lf 8486322024707362447522)) (node (lf 3691421747) (lf 140202833862871) (lf 10940039198) (lf 3691421747))) (node (node (lf 11342520453) (lf 69823350956087) (lf 16040911055) (lf 17047249022)) (node (lf 123708011454623) (lf 15503909063) (lf 1139548160517701820) (lf 123708011454623)) (node (lf 8560118005452542083208) (lf 134155184259268) (lf 3293515) (lf 8560118005452542083208)) (node (lf 9002857885867424759972) (lf 123710025212065) (lf 12886237248) (lf 9002857885867424759972))) (node (node (lf 945853788618670227) (lf 140200551866527) (lf 130857454665904) (lf 15772467302)) (node (lf 1859747) (lf 127557309087880) (lf 8523620417) (lf 1859747)) (node (lf 12685025453) (lf 1108007568553853078) (lf 3342701) (lf 12685025453)) (node (lf 9076626847213796245654) (lf 1603336999258325028) (lf 17046986878) (lf 9076626847213796245654)))) (node (node (node (lf 1597587) (lf 12819325083) (lf 9076870068535266164902) (lf 117659958689846)) (node (lf 10738647176) (lf 869299194036617376) (lf 16980549861) (lf 10738647176)) (node (lf 30239724216359) (lf 15906611405) (lf 3408169) (lf 30239724216359)) (node (lf 35737416572945) (lf 139103322218653) (lf 123154966773776) (lf 35737416572945))) (node (node (lf 13355786375) (lf 139101174472885) (lf 13429788191944845393964) (lf 14362894422)) (node (lf 990895282853224588) (lf 1876165) (lf 16980599003) (lf 990895282853224588)) (node (lf 1333091880732508196) (lf 15101206733) (lf 3506487) (lf 1333091880732508196)) (node (lf 12282405043) (lf 140202833862815) (lf 117658348077086) (lf 12282405043))) (node (node (lf 1171471) (lf 69823216672815) (lf 16040714415) (lf 15772336214)) (node (lf 12953329809) (lf 118211393151111) (lf 14093884496544365527102) (lf 12953329809)) (node (lf 1433773) (lf 134155184259268) (lf 3178841) (lf 1433773)) (node (lf 1098981675520925860) (lf 123709958095008) (lf 14362001443) (lf 1098981675520925860))) (node (node (lf 47832446984211) (lf 7084410014100092207262) (lf 2023669) (lf 16913358972)) (node (lf 55528894275589) (lf 1679555) (lf 1729451534465105984) (lf 55528894275589)) (node (lf 15906349229) (lf 14967087323) (lf 3391859) (lf 15906349229)) (node (lf 101717107974313) (lf 128108474179749) (lf 117659019165736) (lf 101717107974313)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 15638257833) (lf 139650191573046)) (node (lf 12349341832) (lf 581699) (lf 16443547829) (lf 12349341832)) (node (lf 56627600613383) (lf 14027448519) (lf 3244331) (lf 56627600613383)) (node (lf 12953460911) (lf 9298167940976811278492) (lf 10940022812) (lf 12953460911))) (node (node (lf 1122313) (lf 139100905971885) (lf 16980484301) (lf 15302418532)) (node (lf 122608365609119) (lf 13758931077) (lf 2072701) (lf 122608365609119)) (node (lf 92919941079177) (lf 15101206673) (lf 3408193) (lf 92919941079177)) (node (lf 12282388627) (lf 140202699579599) (lf 139648580960286) (lf 12282388627))) (node (node (lf 783713206245908614) (lf 140200686117051) (lf 16040960209) (lf 126458870415456)) (node (lf 1335331) (lf 13356277897) (lf 1148555360443678910) (lf 1335331)) (node (lf 1532067) (lf 5839052823) (lf 3391845) (lf 1532067)) (node (lf 1396146124410372118) (lf 1859683) (lf 15301640227) (lf 1396146124410372118))) (node (node (lf 10671546515) (lf 4362592305) (lf 2007219) (lf 10671546515)) (node (lf 99517145063557) (lf 1794255) (lf 3227907) (lf 99517145063557)) (node (lf 7449468967) (lf 14967070875) (lf 3187075) (lf 7449468967)) (node (lf 106115288703145) (lf 9003056068993060733092) (lf 139649252048936) (lf 106115288703145))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 1612345298024710182) (lf 123157382692916)) (node (lf 12282159239) (lf 106115691389105) (lf 2056419) (lf 12282159239)) (node (lf 125906229436549) (lf 1679437) (lf 3547567) (lf 125906229436549)) (node (lf 16040468655) (lf 139103322218715) (lf 3441023) (lf 16040468655))) (node (node (lf 13221798021) (lf 106115557187765) (lf 893035) (lf 125357211287616)) (node (lf 981886983952629915) (lf 1728707) (lf 16577781975) (lf 981886983952629915)) (node (lf 100617059360903) (lf 16040845519) (lf 3375413) (lf 100617059360903)) (node (lf 12953460905) (lf 140202833862875) (lf 138548935098396) (lf 12953460905))) (node (node (lf 11342520455) (lf 9298010295745849426076) (lf 1957999) (lf 16912449603)) (node (lf 35736342732817) (lf 14430101703) (lf 1139548161054703836) (lf 35736342732817)) (node (lf 128104447385737) (lf 14698602707) (lf 3342661) (lf 128104447385737)) (node (lf 1387137825643986964) (lf 9371954918371161129118) (lf 12214255651) (lf 1387137825643986964))) (node (node (lf 12013723795) (lf 140200686117023) (lf 130857723297968) (lf 15772450916)) (node (lf 1351843) (lf 127557309087940) (lf 8523849793) (lf 1351843)) (node (lf 7315267629) (lf 999917328870719638) (lf 3424615) (lf 7315267629)) (node (lf 7010591510958326464662) (lf 1603340847750594628) (lf 16912449571) (lf 7010591510958326464662)))) (node (node (node (lf 1335431) (lf 12685107379) (lf 9076870068535266394278) (lf 105565330604086)) (node (lf 118209782145159) (lf 106115557105825) (lf 1859763) (lf 118209782145159)) (node (lf 8412526037914533249156) (lf 15906513101) (lf 3490079) (lf 8412526037914533249156)) (node (lf 1450033) (lf 16980386013) (lf 9663963152) (lf 1450033))) (node (node (lf 9597689991) (lf 139100906021021) (lf 1925347) (lf 138551351017536)) (node (lf 33537319477269) (lf 1679557) (lf 8523849851) (lf 33537319477269)) (node (lf 8486285992611741450374) (lf 1712335) (lf 3359031) (lf 8486285992611741450374)) (node (lf 3959857203) (lf 123710025162911) (lf 105563719991326) (lf 3959857203))) (node (node (lf 1384585) (lf 34638576148511) (lf 16040911023) (lf 123159664394326)) (node (lf 12953329821) (lf 14430036103) (lf 1139544861982818492) (lf 12953329821)) (node (lf 8560118009301034123400) (lf 14765670596) (lf 3408215) (lf 8560118009301034123400)) (node (lf 1098981675520925874) (lf 123710025113761) (lf 1597475) (lf 1098981675520925874))) (node (node (lf 29139004465171) (lf 140200551833775) (lf 129757943038128) (lf 138553901154406)) (node (lf 1351717) (lf 127557309071496) (lf 1024097) (lf 1351717)) (node (lf 15906250925) (lf 9076798001593970114710) (lf 3342703) (lf 15906250925)) (node (lf 9076653869361651826838) (lf 1603340847750348836) (lf 105564391079976) (lf 9076653869361651826838)))) (node (node (node (lf 873787397950718084) (lf 9224227824150620029082) (lf 9076870067985174806694) (lf 123157516910646)) (node (lf 12349341846) (lf 869298094524989600) (lf 2072821) (lf 12349341846)) (node (lf 56628003282983) (lf 14832738445) (lf 3457321) (lf 56628003282983)) (node (lf 11215908654132681342992) (lf 16980353229) (lf 138548129792016) (lf 11215908654132681342992))) (node (node (lf 11208417415) (lf 106115557073053) (lf 16980484325) (lf 15033172035)) (node (lf 1302559) (lf 1613957) (lf 16980598971) (lf 1302559)) (node (lf 1333088032240467976) (lf 1712333) (lf 3522871) (lf 1333088032240467976)) (node (lf 12550840499) (lf 140202699612375) (lf 123155906297886) (lf 12550840499))) (node (node (lf 17043571204103) (lf 69823216672799) (lf 140203773452495) (lf 138552827412566)) (node (lf 15100813457) (lf 127008023044231) (lf 140204310257855) (lf 15100813457)) (node (lf 1532077) (lf 16376365252) (lf 3318163) (lf 1532077)) (node (lf 1499191) (lf 1013431976714698912) (lf 14362632278) (lf 1499191))) (node (node (lf 30238650327047) (lf 9371810785588751483038) (lf 2056437) (lf 17046683755)) (node (lf 99517413531813) (lf 1794253) (lf 3162371) (lf 99517413531813)) (node (lf 3288719399) (lf 14832853147) (lf 3539315) (lf 3288719399)) (node (lf 12416639157) (lf 9003074085041039229124) (lf 123156577386536) (lf 12416639157)))) (node (node (node (lf 4630683653) (lf 35738221977629) (lf 1908965) (lf 12885450816)) (node (lf 32437673631771) (lf 680003) (lf 2007221) (lf 32437673631771)) (node (lf 100617059377319) (lf 14966989007) (lf 3309867) (lf 100617059377319)) (node (lf 11879702673) (lf 1826911) (lf 105563585773596) (lf 11879702673))) (node (node (lf 22541129293829) (lf 139100905971869) (lf 16980484269) (lf 15435874371)) (node (lf 1318945) (lf 15369543813) (lf 8389615677) (lf 1318945)) (node (lf 128104447402149) (lf 6107586579) (lf 3522881) (lf 128104447402149)) (node (lf 6863008549520194945170) (lf 122609976598687) (lf 11274616867) (lf 6863008549520194945170))) (node (node (lf 7674638256168252850312) (lf 106115691372719) (lf 16040960177) (lf 15033262176)) (node (lf 303139) (lf 15637995657) (lf 1148555360443547838) (lf 303139)) (node (lf 1925307) (lf 12617996332616565440534) (lf 3457381) (lf 1925307)) (node (lf 1396149973036613654) (lf 6913040483) (lf 15302156388) (lf 1396149973036613654))) (node (node (lf 12282159251) (lf 11806208975238779502624) (lf 2056439) (lf 12282159251)) (node (lf 125906229469349) (lf 1925327) (lf 3252619) (lf 125906229469349)) (node (lf 7449600047) (lf 14698569883) (lf 3219847) (lf 7449600047)) (node (lf 12953526453) (lf 9003074085041038983332) (lf 105565196386356) (lf 12953526453))))) (node (node (node (node (lf 1335429) (lf 4228358203) (lf 1612349146650951718) (lf 15772057652)) (node (lf 14429642887) (lf 106115691323553) (lf 2056403) (lf 14429642887)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 3383707) (lf 6641602578041397330052)) (node (lf 12819226791) (lf 16980353243) (lf 3539327) (lf 12819226791))) (node (node (lf 4764803079) (lf 106115557187741) (lf 909419) (lf 126456722931776)) (node (lf 981886983818403986) (lf 1859779) (lf 16577781943) (lf 981886983818403986)) (node (lf 127005875364007) (lf 14966972559) (lf 3391797) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 123710025195679) (lf 139648446742556) (lf 7084346957107568115856))) (node (node (lf 11342520453) (lf 1564735) (lf 13503584176538449985582) (lf 16913031292)) (node (lf 12953329823) (lf 15503843527) (lf 1139548161054703804) (lf 12953329823)) (node (lf 6789194545579406164104) (lf 14430134419) (lf 3162439) (lf 6789194545579406164104)) (node (lf 1387141674136010772) (lf 9371950412022486253726) (lf 12215148598) (lf 1387141674136010772))) (node (node (lf 12013756563) (lf 105015911309471) (lf 1071986469257216176) (lf 138553766936676)) (node (lf 1368227) (lf 114362498449544) (lf 1040481) (lf 1368227)) (node (lf 90673421238059478307602444) (lf 1108007568553951382) (lf 3457383) (lf 90673421238059478307602444)) (node (lf 9076653869361651925158) (lf 1603340847750594596) (lf 16912769148) (lf 9076653869361651925158)))) (node (node (node (lf 1597575) (lf 12685107355) (lf 8781695141208057757862) (lf 12214362166)) (node (lf 7896026205551422750854) (lf 869299194305118384) (lf 1728691) (lf 7896026205551422750854)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 3522847) (lf 8412526040113556504708)) (node (lf 26941189333009) (lf 15101304989) (lf 105562780467216) (lf 26941189333009))) (node (node (lf 10134560903) (lf 106115557138605) (lf 2056427) (lf 139650862661696)) (node (lf 990879889489084556) (lf 15369609413) (lf 8255135803) (lf 990879889489084556)) (node (lf 8486322024707295297670) (lf 15101206735) (lf 3408183) (lf 8486322024707295297670)) (node (lf 3557187603) (lf 140202833862863) (lf 10603749406) (lf 3557187603))) (node (node (lf 24740957921293) (lf 69823216705591) (lf 17114718415) (lf 125358687682646)) (node (lf 15100813469) (lf 15503777927) (lf 2089087) (lf 15100813469)) (node (lf 8560118009301034107016) (lf 16376365266) (lf 3473751) (lf 8560118009301034107016)) (node (lf 1098979476296319140) (lf 123709890896033) (lf 1335363) (lf 1098979476296319140))) (node (node (lf 29139004465157) (lf 140200551833759) (lf 811059) (lf 139653412798566)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 1024065) (lf 29140078370853)) (node (lf 12684992677) (lf 794711) (lf 3482023) (lf 12684992677)) (node (lf 9076653868811560468630) (lf 130307766132933) (lf 11274838056) (lf 9076653868811560468630)))) (node (node (node (lf 1409359877) (lf 1548349) (lf 15638257893) (lf 15772074038)) (node (lf 12349259912) (lf 1597507) (lf 16980549813) (lf 12349259912)) (node (lf 30239321546759) (lf 1695823) (lf 3522857) (lf 30239321546759)) (node (lf 106114751783081) (lf 14832738461) (lf 139647641436176) (lf 106114751783081))) (node (node (lf 13355901063) (lf 139101174472877) (lf 15906676941) (lf 15033983072)) (node (lf 86441664369572614550798358) (lf 15369543813) (lf 17114816731) (lf 86441664369572614550798358)) (node (lf 1333091880732508168) (lf 15101206733) (lf 3359035) (lf 1333091880732508168)) (node (lf 12148170899) (lf 122610245099679) (lf 15771877406) (lf 12148170899))) (node (node (lf 25840603766799) (lf 106115691405495) (lf 140203773452463) (lf 139652339056726)) (node (lf 15101075617) (lf 8486466157489704943750) (lf 140203773386943) (lf 15101075617)) (node (lf 1532079) (lf 1761367) (lf 3514795) (lf 1532079)) (node (lf 1396149973036711974) (lf 123709957996704) (lf 15033172003) (lf 1396149973036711974))) (node (node (lf 47832447049751) (lf 9371806279240076607646) (lf 2007267) (lf 17047576702)) (node (lf 95119098552453) (lf 1925325) (lf 3187075) (lf 95119098552453)) (node (lf 4228259887) (lf 14967070931) (lf 3252619) (lf 4228259887)) (node (lf 106115288719529) (lf 9003074085041039229092) (lf 15771959336) (lf 106115288719529)))) (node (node (node (lf 4630814725) (lf 68723839311925) (lf 15638241449) (lf 13087801408)) (node (lf 50029859676187) (lf 811075) (lf 17114783975) (lf 50029859676187)) (node (lf 96218610196615) (lf 16040730831) (lf 3326251) (lf 96218610196615)) (node (lf 106114751766697) (lf 53332690001951) (lf 13087506460) (lf 106114751766697))) (node (node (lf 1188959098322862084) (lf 139100905906333) (lf 15906480301) (lf 15436636262)) (node (lf 18144022470673) (lf 1630279) (lf 8389500989) (lf 18144022470673)) (node (lf 97318121824393) (lf 1761491) (lf 3547567) (lf 97318121824393)) (node (lf 1482805) (lf 140202699579551) (lf 11275624488) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 140200686117047) (lf 16040927409) (lf 15772418144)) (node (lf 319523) (lf 15638077637) (lf 1148555359906676926) (lf 319523)) (node (lf 1053944579064430754) (lf 122609976631447) (lf 3539301) (lf 1053944579064430754)) (node (lf 105015642742935) (lf 15504023779) (lf 15436374118) (lf 105015642742935))) (node (node (lf 14429642899) (lf 106115691421881) (lf 2023651) (lf 14429642899)) (node (lf 125905424130181) (lf 1794243) (lf 3293443) (lf 125905424130181)) (node (lf 11879702695) (lf 16846119067) (lf 3416479) (lf 11879702695)) (node (lf 12416622761) (lf 1892455) (lf 12080144436) (lf 12416622761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7960f2848303d9 0x7260e4847b03a5 0x57a0f6c1b303d1 0x156a12dc25b04c6) (w 0x11d4265455b8afe 0x7f40e644cb899a 0xd8a33dc231099b 0x14b233ec4a10776)) (q (w 0x11dc1fe467f8b02 0x123420643f987f2 0x121c26c43fd8906 0x12541a746818902) (w 0x2a2342c3410d07 0x2a605780b3041e 0x2be1aa84790699 0x1314059c487069d))) (q (q (w 0x6ac0ec434d892a 0x1312343c07706ab 0x1a2e24a86898962 0x20c346c4a106cd) (w 0xd94240836a8d1f 0xdae1d482c506cb 0x11d4348c2b506a1 0x9840af4693890e)) (q (w 0x31c04c425984b2 0x10061ee840084c3 0x16d234ac4b10991 0x26434bc0d7018e) (w 0xce41e846998402 0x127411986948d37 0x141c2b884708d3b 0x17d434c86228ae3)))) (q (q (q (w 0x35c06485ac8d33 0x149234cc0990d32 0x1a860eb869f8cfe 0xda2351c43507e9) (w 0xab41a546a58596 0x1aa625884c68d4f 0xf42355c49d069d 0x14e2356c339071a)) (q (w 0x3d40af46af8cfe 0x1ace24181cc8d63 0x2ba35ac19f02bd 0x69414a46b7855a) (w 0x1aee29681d68d73 0x71235ec33907b1 0x125426446bf8356 0x14742aa854a8d83))) (q (q (w 0x522a5c15105de 0x99414946c3859a 0x140c28f46c5818e 0x1a8435f451f82a2) (w 0x1b1e19f834e8d43 0x7a2350c1ab0d41 0x11bc1f546c98946 0x8f424b84c88d97)) (q (w 0x1a3e1df868e847b 0xbaa366c3990d05 0x57a367c2e90612 0x15fc29346d182d2) (w 0xab41cb80ae8a4f 0x9a6134815e8da7 0x1b5630280d70bf9 0x1882361c2a30d85))))) (q (q (q (q (w 0x53a36bc64d01ae 0x33431146d9834a 0xe341e946db819e 0x16042b046dd8192) (w 0x1b8625983808dbf 0x542371c39107a1 0xe3434a451d8a3a 0xecc1eb46e5892a)) (q (w 0xdd41e946e78192 0x1bae19184588dd3 0x1312376c31108c5 0x2841c046ef88f6) (w 0x33404d43498692 0x16ac2d880148de3 0x171c25481ea8b57 0x522d8c0e701d2))) (q (q (w 0x532379c08500fa 0x186a37ac421034a 0x26a379c64b0de6 0xaf41a846f78076) (w 0x1bee12581d68df3 0x14d41ae85050aa1 0xfee15983fa8aa3 0x1bf6156833505d9)) (q (w 0x13ea37fc4b109b1 0x1c06000851b0aee 0x1c0e115823b02bd 0x73a358c6b1039d) (w 0x6ac0e041018202 0x1c1e0d581d68e0b 0x8b6116823f02bd 0x57a11fc5030a01)))) (q (q (q (w 0x73c0e6826702de 0x4ca133c1b303da 0x92c383450181e2 0x140e12b82908497) (w 0x5b6235816d08c5 0x57a384c4630886 0x13ec000470b8972 0x141c35d44fb89fa)) (q (w 0x61c0bf828e89fb 0x11ac18684428a0f 0x6cc0e546bb88ca 0x145e28285168e1b) (w 0x14aa29ac5050a69 0x1c040a845058a0a 0x146e28d81508a57 0x57a177c54905dd))) (q (q (w 0x8443584549844a 0x144a108c42f0912 0x5bc0e646b18ab6 0x1c3e22083f68e03) (w 0x13d627b84f50001 0x136a27bc56f0a29 0x10bc385451584be 0x1c4612481dc8e17)) (q (w 0x76a389c4b109b5 0x160428847158356 0x1c6619f83668e2f 0x152238dc04d0135) (w 0x5bc121471d845e 0x1c8615480ae8e3f 0x145c099472387ca 0x1c9e19f83508e4b)))))) (q (q (q (q (q (w 0x14b629685810ab1 0x1ca6235830d08c9 0x4060e681010a91 0x11a22a4c19b0525) (w 0x27c2a5472b8672 0x115c0af409f813a 0x22c1a383688a97 0x1024236472d8952)) (q (w 0xeac26e440988d2 0x57a397c4a904be 0x57a113c227046a 0x68c14a42358346) (w 0xdc01c81ea8e63 0x1cd619c82ec8e67 0x4b239bc0250215 0x7ac0f48733030e))) (q (q (w 0x73a399c08906d2 0x89a39cc09b0042 0x1cee149829504ba 0x66c0af82270a05) (w 0x1cc2281c73b0346 0xccc1ec4731845e 0x1cf621884c68e77 0xa4414a81a304b1)) (q (w 0x159e2b785668e7f 0xf5a3a0c32f07ad 0x2242d84743875a 0xf5a399c7330b63) (w 0x15823a2c32f0752 0x21409645618e2e 0x79c0f480e702fe 0x1d1e024809a8e2f)))) (q (q (q (w 0x157204fc057013d 0x82c38f455d8ade 0xa4a2b7c1cf039a 0x97411a471f82fe) (w 0x8d6148829504ae 0x1d26251825f03cd 0x1b423a5c435098d 0xcc20846d18302)) (q (w 0x74c0da86d08e9b 0x136a0e9c295039a 0x96c2a4474f890a 0x1d4e22484d88ea3) (w 0x123623b848d039d 0x136a3aac49d0e4d 0x8fc0004757830a 0x1d6624f840c847f))) (q (q (w 0x66c149818b08d1 0x11d423985148eb7 0x9d610582748a2b 0x79c22884490259) (w 0x9a23aec4a309b6 0x55c121426984da 0x126c08281ce8ebf 0x1d8e22284da8ec3)) (q (w 0x136c3b2c18903cd 0x7b40c381ea8ecf 0xf7420147698366 0x7b43b482748807) (w 0x1dae16782ea84eb 0x23a380c701039d 0x14f2002c0050006 0x9a40f6453d8a7e))))) (q (q (q (q (w 0x1dbe1ee84048edb 0x7343b4826704e9 0x128c3b642678366 0x97c25181ec84eb) (w 0x1dc638584da8edb 0x73c1a882b30215 0xce420c82ea8ee7 0x32c12c82928eeb)) (q (w 0x1de601a81e68eef 0x16c22b2c5790ac9 0xe341a7457983aa 0x57c12e85488b63) (w 0x57a2a4c2370452 0x9123bdc2370452 0x1c4a3bec15302ae 0xd423bfc77b030a))) (q (q (w 0x14fc28747818046 0xb3e16787748a1f 0x138426e84510e15 0x1e0e12384dc8eeb) (w 0x10f421a8737039d 0xd3c057834d091e 0x10a42634737871a 0xa440e681d30912)) (q (w 0x11f427041d38466 0x6dc04744df89be 0x39c09544e18366 0x6f607481bc8257) (w 0xb5a22cc42b08b1 0xa9c1f042d78546 0x4a6073812887c3 0x4b2097c0e7025d)))) (q (q (q (w 0x10a4221412d81ce 0x42e072810a8887 0x432083c0e5020d 0x394087410d81ca) (w 0x4260728108821f 0x1db2375c42b0dd5 0x394368476d83e2 0x10ce21284328da3)) (q (w 0x111a161c29b0585 0xa641554447884e 0x1bc60fe86f08557 0xfea379c5eb0de5) (w 0x124c38743fb8932 0x1e1624e83508e1f 0x842388c0770e21 0x1c080421188ea))) (q (q (w 0x1cce0ea87328203 0x227fc4ff0001 0x14640a8400189f2 0x59e290816682a3) (w 0x11c2104c5370411 0x15d423844f98ae6 0x8262c0820888e3 0x143227cc57f09f1)) (q (w 0x14fc0b3450d8aae 0x14662bd854682cf 0x20a8c57b02a1 0x15dc2a040018afa) (w 0x14de2aa85428a43 0x5227fc55509fd 0xbe400a453f8c86 0xa96152801485f3))))))) (q (q (q (q (q (q (w 0x52150c2a10029 0xa5c00a45418b9a 0xa8e1518014852f 0x52153c2a70029) (w 0xbfc00a42f385e6 0x150e2f8801485ff 0x522a3c63b0029 0x191c00a45558c3e)) (q (w 0x15ce32580148aaf 0x522bac6330029 0x18fc00a45778c22 0x15f631b80148af7) (w 0x522bfc6010029 0x4c18140158b3e 0x16062e883028027 0xc0a004c0090605))) (q (q (w 0x178c2c0400f801e 0x14fe2f1853e8607 0x15021f0c0eb07c1 0x173c14b454181b6) (w 0xa9e07582a6852f 0x151a2a1c5bf0a85 0x172c2aa45478bba 0x155e2f385568aab)) (q (w 0x15d22b9c5eb0ae5 0x171c2bb45758baa 0x15ee2ef857a8aef 0x15fa2bec5d90af9) (w 0x166c00a457f8b86 0x1606140877e802b 0xa922cfc4a90e65 0x113c2e6c00f0012)))) (q (q (q (w 0x14aa2e8c3430d02 0x45c036801b01de 0x70c0e08251049a 0x1dc0d5868703b6) (w 0x9f2077c5050a6a 0x92434381c38d5e 0xfb607883ec8bc7 0x17c607886cb0381)) (q (w 0x10ec2e883af0b99 0xd341a183410852 0x173624a838d069e 0xa922e8c043059d) (w 0xd3c0578343056a 0x1692300c495071a 0xbb2308c21d043e 0xce430fc41d0566))) (q (q (w 0x1c04010810a8c67 0x156c2f84637839e 0xadc17645f18a4e 0xa8231dc41d0672) (w 0x76231fc08500fa 0x90a321c24900ee 0x73c1fb81b50872 0x3f424d848d0392)) (q (w 0xebc007448d883e 0x5cc2644647874a 0x1abe12a86868c97 0x1c04121c2430399) (w 0x1b2225cc4890972 0xaa41a846c984d2 0xce421082ea8d97 0x106c22484648e67))))) (q (q (q (q (w 0x13740c582728eff 0xba23c3c4b10dfe 0x1f4042863f0546 0x1e2e07d81ce8f13) (w 0x1e3627784e90cf1 0xf4225cc4750971 0x1e461d7878f865e 0x1aac3c9c3430541)) (q (w 0x27c05c4795815e 0x16605c8059016e 0x1c2a04fc21d0bc5 0x136c20684390242) (w 0xf7c24f84490efe 0x15741f345e3883e 0x98c14947978a52 0xa443bd85810f33))) (q (q (w 0x45408d852a8b03 0x1e6e25884dc822b 0x7320e9c49703a5 0x121c1b4479d836a) (w 0x1e8608c84028f3f 0x1e8e06f80dd0265 0xefe25083bf0f35 0x1aa23d2c4a10f35)) (q (w 0x18e432483e50862 0x1c323d3c299053e 0x3b40e8470d83e2 0x1eae25a84c88f53) (w 0x19f23d6c1190809 0xe5435347af858a 0x3c00985548f63 0x45c0ed47b38012)))) (q (q (q (w 0x2400785728f6b 0x7c40f447b78cee 0x1eee24e86908f73 0x1aa23dec3730735) (w 0x1f0612d87bf887a 0x5460ca81510a45 0x15120cac1650865 0x732219c2ab047e)) (q (w 0x1e6a291c1b303e2 0x8bc3ba426f84de 0x15160f8825f051e 0x4d23e1c17703ad) (w 0x10123e2c0df01ba 0x5d4201402b8056 0x8cc291417982f2 0xa40154523892e))) (q (q (w 0xae224846a8053 0x10940ca851f0ad5 0x109623783e4832b 0xf9a237c44909bd) (w 0x6cc3dc456b87b6 0x1f1e01282a08f73 0x1a5200dc01b0269 0x3943e347c9892e)) (q (w 0x1ece31587b28f8f 0x1f2e27884ed0c59 0x1f361a8830f0735 0x8ee24b823b0f7d) (w 0x1dd23e7c0130545 0x128c12f85450346 0x2400785748a8b 0x1dca3e8c6530026)))))) (q (q (q (q (q (w 0x1eec24e81b70e02 0xb3404683688ee7 0x143405c47d38952 0x1f5e12d87748fab) (w 0x1dc22b0c561026d 0x1dc60d1819b04b6 0x4641f586b10269 0xc6420246b187ba)) (q (w 0xc6608c83dd0f42 0x1dc420c84490e51 0x12d426347d98892 0x1c0c21e84c68fb7) (w 0x3c3e347dd82be 0x1f8629a85688fbf 0x13f428847e383ae 0x19dc00987b689fb))) (q (q (w 0x4642b084048f6f 0x1f1c1a8456187ba 0x68c0cd815e8fcb 0x10bc26c86768fcf) (w 0x3a407281ca8fd3 0x1fa621587e88397 0x73a3f5c23b04b5 0x1f9c14747ed8912)) (q (w 0xb1416687ce8fdf 0x1fc619f87ba8f9f 0x1582158c2b105d9 0x10b41f04561831a) (w 0xbac01182e487c3 0x1cf610b873c8fe7 0x1c223fac3470549 0x114426d47f7889e)))) (q (q (q (w 0x10ec1ca868a8ff3 0x1ff624781d08ff7 0xd3a3f7c79d0fdd 0x4740f347ff8902) (w 0x200e1da83629003 0x42a402c4190815 0xec43a048078566 0x202e19082d69013)) (q (w 0x96a406c2cb0e59 0x128c389480f8e62 0x204e1e584c89023 0x131c0b884350215) (w 0x205e1c680ae902b 0x124c40cc4350989 0x97c25185809037 0x15262a482348b03))) (q (q (w 0x1dc240ec0890129 0x1d3240fc49f0892 0xc404b474d8062 0x2241b3482183d6) (w 0xa3c22e86a89047 0x125422ec4510ef6 0x117438948258e26 0x209e21e84ca88bb)) (q (w 0xa42414c0430549 0x42a415c73104b6 0x25a1f9c02507e6 0xbc04d482d810e) (w 0xad4403482f812a 0x73c380810a900f 0x20ce24e81cc9063 0x1d921fec3fd03cd))))) (q (q (q (q (w 0xcfc1b447658316 0x20de40380ae906b 0x1a5241cc0350259 0xa3a41dc2390732) (w 0xacc1a5483d8336 0x20de41b81ce907f 0x132a420c17f0259 0xce42364843871a)) (q (w 0x211e0468834908b 0x75a424c33907ad 0x1ae2425c0df01c2 0x6dc3e346b983f6) (w 0x137a3e3c1c9039a 0x18c14b484d88a2 0x2bc31882b50e32 0xdd41a7847306de))) (q (q (w 0xf4a427c37d06f6 0xdec427863501ae 0xad4057484f86ea 0xd9c239834e90a3) (w 0xd3c24a864490a7 0x215e1ba837d10ab 0xd3a42cc3750d09 0x18ea1bec37506fa)) (q (w 0x13bc42b463b8092 0x18c2427c84f0c3a 0x21343ee485786de 0x216e25886410b9e) (w 0x1d4a42ec2c70815 0xcfc3474753893e 0x187427886348d1f 0x2186277864490bf)))) (q (q (q (w 0x28c00480510151 0x2182028c641052e 0x142054c5cf0c02 0x4c14b40518026) (w 0x1874054885e90c7 0xecc19b805090bf 0x19041e983d90f22 0x113c1d784de80a3)) (q (w 0x294009821310cb 0x2414b48678146 0x21ae19788698026 0x219a436c6410616) (w 0x1904373838b071e 0x1d2e249874a90cf 0x21be1078231014d 0x1f1c438c48f0f09))) (q (q (w 0x12744378873839a 0x31c04a486f83fa 0x19ec1078875814a 0x21bc0318067039a) (w 0x2092033c49d03fa 0x13b432486450942 0x18c432085cf09ce 0x25406b863506de)) (q (w 0x19ee03188750426 0x19ec412c0cd0129 0x31c051467b80c6 0x1d1c14b486f819a) (w 0x213c42f867b10de 0x21d607883ea8cf7 0xd4243bc29f0532 0x21ee24c88798566)))))))) (q (q (q (q (q (q (q (w 0x1ebc431487d867e 0xd442738649056a 0xe3424a83950c6a 0x15c40e084bd0c8a) (w 0x21dc2af85590a0a 0xcfc43e863901e2 0x6ac14f829d0c82 0x183c42780670bfe)) (q (w 0x217c33d82010bde 0x1924436886680cf 0x18d41c6864509c6 0x213c033863106de) (w 0x12f6026809680cf 0x1eb22b8c4a50d49 0x192233dc29f0536 0x13b4271863500a2))) (q (q (w 0xcfc1a784950c8a 0x2152028c067109e 0x21bc31a806909da 0x217c427805101ae) (w 0xcac009405180ce 0xad406b83d9052e 0xdbc31a80af055a 0xcdc43540698c82)) (q (w 0x14403486308d4b 0x146033885f109e 0x7240db80fb052d 0xb2c1744067839a) (w 0x113c1e084de80d3 0x12c411b84c6852f 0x16c2220c4410926 0x1c942af484f892a)))) (q (q (q (w 0x2156282855e8e4b 0x217e1b3832106d1 0x218e1a7830f06a1 0x1a923e6c7cd069d) (w 0x154434346a58c82 0x16bc318824900ee 0xa7414d83b30756 0xdc1b34867873a)) (q (w 0xb4c1b2486b86c6 0x1436286853285a7 0x3a436c31d001d 0x12543d84877877a) (w 0x29a43fc33f0f63 0x28a1bfc4b506fe 0x21fc1b2837b10ee 0x21ba43bc00b059a))) (q (q (w 0xcfc355809506ea 0x1b3443b488183fa 0x19ea43bc33f010e 0x80427c85ef0ac6) (w 0x21bc3248099095a 0xdec250863d0356 0x19141b485710bfe 0x21dc19f888106ca)) (q (w 0xa7432082cd0086 0x266043800b053e 0x26427cc4f10c39 0x26642b860f00a2) (w 0x13241078859014d 0x2c24a838d06fe 0x29e04c863500a2 0xf641e9831110d9))))) (q (q (q (q (w 0xd3c40b8487098a 0x1904067849506fa 0x18d4053839300a2 0x121c26440a78132) (w 0x2dc28681d886fb 0xdfe0538860816f 0x191a286c37b0dd1 0xe3c1ec83d30666)) (q (w 0x138c324850d0146 0x2c32080930102 0xdfc30e804301ae 0x26431a80a70c8a) (w 0xacc057405180a2 0x28e00786a48133 0x1a22053c33f0d55 0x13a43228649092e))) (q (q (w 0xf6406b861d09de 0x158c2ad83e50862 0x108431e85ef0cf6 0xce414f82990832) (w 0xeac38886308667 0x35c22c85af0c3a 0xf440c283250192 0x10c4236846307b2)) (q (w 0x158c29a855b07ca 0xffc33d81190ad2 0x10320c2c29f0532 0x69c0bf81810e9e) (w 0x127c224816d08d6 0x35430e84e90c92 0x18f41ec837f81ae 0x1e520c2c5ef030a)))) (q (q (q (w 0xffe15a8097006e 0x1fc0db834700d5 0x52c0cc812e8a1b 0xffc175414b829e) (w 0x6140ff804d05da 0x18e430785cf0666 0x21a20c2c3390132 0x10d43ed4333801e)) (q (w 0xcbc32080a287ff 0xd72344c30b0147 0xec431885af00ee 0xe7414e829b0e8a) (w 0xcce320833286bb 0x1a24199835d07ad 0x18f420c846286bb 0x159c1f2867b0862))) (q (q (w 0x15342a783250ab6 0xa7c14c835d0666 0xd761c1868907ae 0x35c30781850716) (w 0x216c0c084688a9b 0xccc381822b089e 0x192424b83850f4e 0x10c427784e90c8a)) (q (w 0x173c2b1855b07ca 0x18e414f82990c82 0xdfa14cc3cb079e 0xa6433d863d0832) (w 0x17bc1ae85ef079e 0x153430e838b0c72 0x18e40c2860f0bde 0x1340ff809a8533)))))) (q (q (q (q (q (w 0xd760268732853f 0xccc22784e50c91 0xe0c1c586450e12 0x19a1bfc641071a) (w 0x7ec38e8733008a 0xccc30e84530646 0xe0c1c5837f0e12 0x173c210838d093a)) (q (w 0xa6414f83cf0c82 0x21c1694045830a 0xd0c02482a480cf 0xacc172803310f6) (w 0x107419c85cf0c66 0xd0c43d4045808a 0xa6624a883a830b 0xa7e1d284b70701))) (q (q (w 0xb4e18e831f09bd 0x187214fc341053d 0xf5c18fc0d709de 0xccc2718649075e) (w 0xe341c1838b0c8a 0xdfc1c1868886ff 0x1aba1e7c78f06ff 0x18c4272c0770aa2)) (q (w 0xebc1d485af0c92 0xa6c1e7839d0762 0x13921e7c5ff053a 0xcca14dc29d0536) (w 0xf3c1bf83a70d6e 0x1cea14ec60f008a 0xe9430e833301ae 0x16bc14d864910ce)))) (q (q (q (w 0xf3c2ff837f053a 0xa6e1ce860f008a 0x1924271884f0c89 0xa6c318833f0756) (w 0xa7624384c48537 0xc2418684e58696 0xd043704309892a 0x28a2a6c3090666)) (q (w 0x138c3248337053e 0xa6c1e8854d0c8a 0x183c022837f079e 0xcfc2d8404580a2) (w 0x1294165841280a3 0xa6e1a2886a8147 0x15c214fc341069d 0x13431b437f868e))) (q (q (w 0x1536196846a879f 0xcb420e82b305c9 0x114c232454f858a 0x16be16984688aa3) (w 0x18c42f7c33f0f5d 0xe1c1ca833306de 0x139c27686490c8a 0x19122ffc0450c6a)) (q (w 0x183e022863509da 0x116022836f0c69 0x17fc31bc4950d8d 0x11602286310c1e) (w 0xbb22ffc34506cd 0x6e438b460f8656 0xa4c40f87e7034a 0x138c32484a304be))))) (q (q (q (q (w 0x19042e785490c8a 0x2144104639808a 0x35c0fc86388c7b 0x12c440c4639808a) (w 0x5ec223467b8926 0x1140fc84f8888f 0x11ec026859e89f3 0xcfc2b88351012e)) (q (w 0x18c427c80450112 0x97c0f2468986de 0x13bc31c861c8d4b 0xd2a374c6890c6a) (w 0x18d4399c38d092a 0x1d3e37486450d12 0xd043c8843b0665 0x19243a7838d0d16))) (q (q (w 0x18d431c861d09d2 0xcce37486450d12 0x73a31cc38d0d15 0x10c04b4689893a) (w 0x173c02282b50c7e 0xc7c32246e98666 0x18fc3748601012a 0xccc02285cf056a)) (q (w 0x7e4054861c863f 0x1ab2054c045063e 0x13bc32486450c8e 0xccc32082ad09d2) (w 0x11418f81f90c3a 0x13e404b40a98152 0x22419f836905b6 0x18d41b786310952)))) (q (q (q (w 0x2a619980450152 0xc7e0d9849b039d 0xc7a199c3cf012d 0x1fda1e7c1f301fa) (w 0x1fd227cc2f1065e 0x12941b2836705aa 0x65e0cb86b485ab 0xbb4191803305ad)) (q (w 0x127c20545cf85ca 0x112424f84128c3b 0x192601281068c63 0x57a356c2691021) (w 0x13140b986b58416 0xd1440146e98992 0xe2c353474f8942 0x176a353c48b08ee))) (q (q (w 0x1d842a0478f81fa 0x1e560d9808500fa 0xda23d3c25d1001 0x127419947db8112) (w 0xdbc2e98089083a 0x17223fac1f50366 0x1ce43fbc0d709d2 0xccc042807d0a82)) (q (w 0x175c0fa81b3093a 0x10c2a048018fea 0x1e540c28761012e 0x1e560fa81b31002) (w 0x79a400c49d0f15 0x73c380813d04d2 0x128c0d985e101b6 0x12743ca85e903e6))))))) (q (q (q (q (q (q (w 0x9d413487789007 0x6cc2f080db0e02 0xd423bcc49d0946 0xd0c0e7870107e6) (w 0x17a40d987790a82 0x7d4401849d0f2a 0x128c3b3810087e7 0x6cc24e870104d2)) (q (w 0x1722080c5e101b6 0x17a4349810109de 0x4061f981f50f2a 0xfce24b80db0e6d) (w 0x1fd42eb81010bca 0x16f2080c1f50262 0x1502080c1010842 0xcca349c08500fa))) (q (q (w 0xf3c199c4730366 0x1e2c34943cf83e6 0x7cc0d98473079e 0x6cc4008692879f) (w 0x5ac35a473783e6 0x3ec02381c9029e 0x1a2235ac5e101b6 0x1aa3b3c1f30366)) (q (w 0x95c109826708f2 0x1d9c07a827502be 0x178406d86b50a82 0x48c0f687690202) (w 0xf3c0d9873703d6 0x1f43f2412383e6 0x11cc0e78481010a 0xcca0f9c1e50366)))) (q (q (q (w 0x84e239848110f2 0x784109427583c6 0x90a0f0c27503e6 0x180424e80d7019e) (w 0x174c1b785d70e8e 0x36c04286930112 0x1da40ab81530366 0x1720f0c1f503c2)) (q (w 0x25a02ec33b01aa 0x4b20f9c1f50112 0x10c0f58541101a 0x6cc0fa80890092) (w 0x7cc25481e10246 0x124307800883c3 0x12041a1863d0a82 0x201c1c1838b0f0a))) (q (q (w 0x12743448701106e 0x174c1b785d703ea 0x4040d985e103c2 0x242a041018246) (w 0xebc091c6470026 0x7f406b81d283c3 0x14624b805083e7 0x91c25083ab0f35)) (q (w 0x37c37d884b0bd2 0xe34262421381c2 0x9d624781ce8487 0x1dc2d480c90129) (w 0xcce08085c500e2 0x10c434483e90f1d 0x205c1a6848f0552 0x14bc2ad838d0b62))))) (q (q (q (q (w 0x37407080df03b6 0x4042e2849701c6 0x1442e983f30666 0xf3e1d986dc8667) (w 0x1bec38885e90b52 0x38406f85110cfe 0x3c009854087d3 0xdcc2a0c00907e7)) (q (w 0xf5c1ec8327062a 0x35419d805d00be 0xec0c681930b1a 0x17841f487c50f46) (w 0x7fc0fe85bd0b92 0x171402885d30666 0xfac2ed40518202 0x174c3aa82a90566))) (q (q (w 0x176297855b06de 0x1442eb80e301ba 0xc5624f871280bf 0xdbc2e943278892) (w 0x9242f485a9077e 0x17c42586fb048e 0x38406f81fd0b92 0x4042e280510bae)) (q (w 0x36c11987ee80bf 0x17e02f84970bc2 0x1fc41c387af07e5 0x174c363833f10fe) (w 0x175c24b85e106de 0x1bea199c5e900a2 0x212a1dfc0e101be 0x37402f824700ba)))) (q (q (q (w 0x175c08085c501c6 0x1741df405f80a2 0x374199805f0b92 0x175c08085c501c6) (w 0x35c149405180a2 0x14427785e480bb 0x38e06b871a80bf 0x1c72080c3430ee5)) (q (w 0x35c41587310ea2 0x138c27685e90bae 0x1442f285e101b6 0x14602f85c903fa) (w 0x153202fc2010e35 0x3dc0a74333889e 0xdbc2eb4047808e 0xe2c1c181e0877f))) (q (q (w 0x35c19c83d907ae 0x138c27785e90b92 0x7862f0836f0bae 0x17a41b783cf0bad) (w 0x17040f085e50496 0x76c03b85a900a2 0x1502125c0e101be 0xf4c18483b1074e)) (q (w 0xc262f0838d07b2 0xefa1e7c4510ef5 0x92c2e480c70612 0x1dc2d481e10bca) (w 0x37e07080df03b6 0xe34125c37d0b61 0x85c1df8309892a 0x37c29785270382)))))) (q (q (q (q (q (w 0x7842f280dd01c2 0xf6206fc0510b82 0x7e42a4437d863a 0xefe2f080db01ae) (w 0x10ec1d285e10245 0x9a4356879b064a 0x128c34a868b02e6 0xe3424a85e101b6)) (q (w 0x48c27485e88247 0xdbc2eb83bf0b92 0x37c2e281e10bca 0x11e423d859e81bf) (w 0xefe2f0854083c3 0x17a21bfc07f06fd 0x1aa2091c5c50246 0xed43bd83bf0876))) (q (q (w 0x1c4c3d28451089e 0x37c2e985e101b6 0x17242f484a10f82 0x178406d84f109ce) (w 0x8dc1f4c0df0ba6 0x139c2f484950fae 0x17a21f9c5e101b6 0x17241f984a109ce)) (q (w 0x175c06f85d309e2 0x35419d83d687e7 0xe441c283be8677 0x174c1f983d30e8a) (w 0x13a4091454181be 0x174c292867f0426 0x150406b85c901be 0x166410e81c107e6)))) (q (q (q (w 0x150406b80cf0b92 0x170406e80e107e6 0xcfc427405180a2 0x96c228871281bb) (w 0x178406d82370ef6 0x36e06f85d30942 0x172406d849507d1 0x179427384f10bd2)) (q (w 0xcdc3fb83d881b7 0xe8c2f483bf0722 0x36c2eb83ab0752 0x37c2e985e500a2) (w 0x14206dc4ef00a3 0xe0c1df405189da 0xcdc1df40e18716 0x1d141e983d90746))) (q (q (w 0x1d1407080df0ba6 0x1442eb80df0ba6 0x172402885d701ae 0x126441f405181b6) (w 0x37e24983fe81b7 0x1a12070c4a9108d 0x30404f4123870e 0x84e25884b8813f)) (q (w 0x13e2080c0110201 0x127c3ec43bf85fa 0xfce23986b287d3 0x104a1ffc4970fb9) (w 0xfa2207c40f08fe 0xf7443a43e985ee 0x12e600987de8827 0x12541cc80b30479))))) (q (q (q (q (w 0x184014852a847b 0x7140e08177040e 0x141438381db0266 0x4640d585350a2e) (w 0x58c0e0417780a2 0x145c28281770266 0x4ca0b1c1190356 0x4640bc817d09fa)) (q (w 0x18427f41778f42 0xfac0ed801d0052 0x149c2ad867f038a 0x1140d585130a22) (w 0x46407883dd03aa 0x5c0e2401d80a2 0x1140d5850502c6 0xc1c155402983aa))) (q (q (w 0x157c1f583e70032 0x14dc00e81350052 0x5dc1ee81190a3a 0x1e8421380f10356) (w 0xcf4238401d80a2 0x14841554061895e 0x10ca0b1c30705de 0x59400e816300c2)) (q (w 0x157c1f583e7060e 0xc640ea80450052 0x9c09987a1084e 0xf7408c8405026a) (w 0x3cc0e2401d80a2 0x71442a83ea804f 0x3ce251826e80c3 0xce41c780d107b1)))) (q (q (q (w 0x5de20c82e882c7 0x5e6043807f0ae5 0x1ce03981b103b5 0x26a0bec49d1061) (w 0x123c3dd41b181ae 0xd4a103c1fd1002 0xbcc17f82a10736 0x51e08f814684df)) (q (w 0x50e14681430135 0x7f40a1804d0299 0x57c0c486ba8287 0x65c0a3815e8557) (w 0x1f3413783010082 0x8c4074848f036e 0x73c1178233044a 0x81c0fe849d0392))) (q (q (w 0x9be152826e828f 0xd0c3e683010555 0x1274119822504de 0x3d407e80e5040e) (w 0xd4378813d0272 0x7f40a3813b012e 0x1f1c3aa84e081fb 0x31c01a80fd039a)) (q (w 0x127409d809b012e 0x1bd207ec14703fa 0x6dc1a882a10082 0x7f424e81cd091e) (w 0x3f40a380e5040e 0x50c0a286f48083 0x7f40a380fd0082 0x1054215854a8083))))))))) (q (q (q (q (q (q (q (q (w 0xdf41e940fd893e 0xbc01983648273 0x3be02880ee805f 0x13d208ac0510229) (w 0x144000413b80a2 0x4f6028823e8003 0x13fa0a1c05109f5 0x14428e414580a2)) (q (w 0x1660288058828f 0x146a0dbc0510a3d 0x1440a8420780a2 0x146028819482a3) (w 0xba20cac3730785 0xdcc1e2423f856a 0xaae20e83fa84df 0xbbe0b8816908cd))) (q (q (w 0x15f209dc13b0a11 0x197c0098009001e 0x10ec19a8462867b 0x71607881c486a7) (w 0x1bba1bec3cf0e25 0x7d43b443cf8912 0x2240fc81e8884f 0x1d1a219c48f0902)) (q (w 0x55c120446783fa 0x7d43b0447182a6 0x1edc25087e8895f 0xce423144e18012) (w 0x131a27ac4290856 0x13e6214842f092a 0xbf417b84ed0679 0xa0427c86730602)))) (q (q (q (w 0x13ec20c84f489f7 0x13f620b840c89f7 0x13fe24e882f10e5 0x14261428281050e) (w 0x20ba28dc4f90ce5 0x25228ec287050a 0x1bdc09b451f80fa 0x464383853109ee)) (q (w 0x6942fb851f0c2e 0x91c0c6851d0a7e 0x13ec3358287050a 0xa1c3a385090c0e) (w 0x4643834137850a 0xacc24c83f4850b 0x13ee20e842d0852 0x1992284c41d07e9))) (q (q (w 0x3bc2af44fb89f6 0x7f430382230826 0xd4415482e30136 0x1af42d1838d0ce6) (w 0x16dc27a816301ae 0x185c1b7865f0766 0x120425084a30ca6 0x108c26d84df08e6)) (q (w 0x10ac09b85f70c82 0x19da077c4fb085e 0x90a171c0ef09ce 0x197c2718673092a) (w 0x19dc214842f05c6 0x13443d040ef81de 0x144433f86df050a 0x46407881330487))))) (q (q (q (q (w 0x79c41c81e885c7 0x13ee39283e68847 0x102288c7bb02f9 0x69407740e381c6) (w 0x147624f84da81df 0x147e1fb864907e9 0x148606380830129 0x19ca295c2dd0135)) (q (w 0x210c29bc67709c6 0x10ac21782890a3a 0x3bc33581370852 0x35c29584f48a83) (w 0xdbc32f44f58a82 0x19ac165865309ea 0xb3c32f44f581de 0x3bc335804306de))) (q (q (w 0x4a420c840e859f 0x197c06b809b009a 0x56421584a706de 0xb3c077866b09ea) (w 0x19ac216842b100a 0x14da167c4f501de 0xb3c144851d09f2 0x19ac09b842b085e)) (q (w 0xd4094413781de 0xda40a08089059f 0x129419f84150816 0x56421581370ca6) (w 0x13d4077866b085a 0x4de0fc881c81df 0x18aa0a0c07f012d 0x56633b80ef09d2)))) (q (q (q (w 0x13d60d981f502f9 0x14ae0a0882d0a7d 0x18aa01fc13b007d 0x14de077813b89e2) (w 0x10a431c84ef0ce5 0x14dc32f80ef0c56 0x14de04481e481df 0x14aa077c0ef02b1)) (q (w 0x3820acc33f0f76 0x386096812b0072 0x702095c0430a7d 0x3c40e0452b8d3e) (w 0x6ac078852a8a83 0x152e0d681c08a57 0x46e08d82c10edd 0x136a0bdc17b036d))) (q (q (w 0x6de215842f0942 0x3bc214842b0e55 0x15361b782c18cbe 0x19da09dc13b0581) (w 0x6de16084e7036e 0x1fc40ac81010255 0x4ae2a6865303fa 0x15343298247036d)) (q (w 0xf24020812a82b3 0x252095c13b0582 0x19cc27c828304fe 0x194c16084ed036e) (w 0x199209dc13b0a9a 0x70424880f10926 0x19dc29384d506be 0x6dc29784e10ce6)))))) (q (q (q (q (q (w 0x6ac0ec84ed09ce 0x1fc30b853f037a 0x4ec0388089010e 0xbdc0ae842f0bee) (w 0xb04216830105fa 0x181c0ac854d0ca6 0x1084232412b8256 0x3bc214842b0256)) (q (w 0xb04276851a81df 0x3ca077c0ef042e 0xce4172412b8766 0x10c2ab413b8832) (w 0x5760fc86a482b3 0x6de0fc825f03d1 0x95c12e80e702bd 0x6f607781e903d6))) (q (q (w 0x18c200bc0170035 0x63c103401b8832 0x13a4271862c831f 0x6de25181b683d7) (w 0x252160c0cf0d79 0x186c06b82f783f2 0x63a17ec62f0cc6 0xfc09a418f8322)) (q (w 0x50c103818f02ea 0x86c2a5403f8152 0x45401f813282eb 0x7f40e4403f8152) (w 0x4561c982c08153 0x86e251825f0f35 0xb0607480e703cd 0x13f2180c4490a39)))) (q (q (q (w 0xd7e24f83df0892 0xe4e251825f09b9 0x1d22203c119080d 0x2142be442983f2) (w 0x10b604285568857 0xfd2217c48507e9 0x6409a44d5882e 0x66039813d003e)) (q (w 0x3bc0fe80d71055 0x4f61ef84d4803f 0x57a12dc0ef04b5 0x3bc12c415f81de) (w 0x135607786ba84b3 0x1c72116c0ef0459 0x3bc11344e181de 0x13e60778708844f))) (q (q (w 0x1b4227ec0ef0e7d 0x3bc134451b81de 0x8d6077823484d3 0x1dea28ec0ef0eed) (w 0x3bc381453f81de 0x99e07782668a97 0x222a6c0ef0d91 0x3bc007400981de)) (q (w 0x4e0778012801f 0x1dc22c6c0ef0c8d 0x3bc1ff459981de 0x168e07787d687ff) (w 0x11722d4c0ef101d 0x3bc3f3445d81de 0x16de07787ea8b63 0x15222dec0ef103d))))) (q (q (q (q (w 0x3bc2c0454981de 0x140e07785028b03 0x1ba22e0c0ef0f9d 0x3bc35645c581de) (w 0x65e07781968b93 0xdf225cc0ef0971 0x1f421540ef81de 0x1ee03d855686fb)) (q (w 0x15da215c0090afd 0x72c0e944298852 0x155a0e9c233092e 0x108439a457f8026) (w 0x3c21545d3809a 0x67c12d45d78026 0x10a20cfc291052a 0x3a4003800d01ce))) (q (q (w 0x4c2a144298022 0x65c14945438012 0x67c11b822904b6 0x67e138884c832f) (w 0xf741f345db8a96 0x1796138815e8bc3 0x17a624181b50f0d 0x15fe004800f0afd)) (q (w 0x111e20084470edd 0x17de07480e5039d 0x57a2edc5db0f91 0x5240d0c1990342) (w 0x10a42c041498842 0x16063a9865a8853 0x16720cbc201032d 0x1172300c0d7019e)))) (q (q (q (w 0xc8c26c445d88f6 0x1c4c19283c28c0f 0x1144234460f8f36 0xc2c115854b0342) (w 0x12c421d84c5098e 0xf0419e4617892e 0x1084235462b8772 0x10b430c46318672)) (q (w 0xece1d985da885b 0x150a2edc4210665 0x95c0af4543801e 0x10842e7863084af) (w 0x97412b45cf834a 0x10d4249842e84af 0x140a217c81b083e 0x6f413340d181a2))) (q (q (w 0x13820dec1b30e02 0x1c3a318c1b30f4e 0x114c23440f981f2 0x109621281d88c83) (w 0x7240da80f502bd 0x127c37f4647839a 0xabc1fc464988aa 0x9ac0d043f9886e)) (q (w 0xe141c885d68ca7 0x1ee040807a8cbf 0xba4176831b05ad 0xc6e19a846c8103) (w 0x199606682270529 0x1322335c43d02bd 0x1b7c00e4673845a 0xf9c2af85590a2e))))))) (q (q (q (q (q (q (w 0x19de0d583dd01e2 0x1662349c44104b5 0xc943cd445f88be 0x108a2ccc4b109b6) (w 0x103a352c1e70a0e 0x10f412d440f8896 0xc9c359c6a90d5b 0x1aee225846a8d6b)) (q (w 0xabc25c832d08d9 0xfdc1fa84b30b62 0x124c3a580df090a 0x115c18a40df886a) (w 0x128c22e86a4862b 0x96c18a43f584be 0x37a18ac53f046e 0xfde32c80df883a))) (q (q (w 0x1aea207c2c7081d 0x5ac2324457865a 0x112c42e445d887a 0x9ae13585e48897) (w 0x85c21887970381 0x3ce31580f28bcb 0x147e26284850a3d 0x12ba315c20b0481)) (q (w 0x10741fc44af8366 0x103e20c840e87f3 0x112a071c1fd01c5 0x594028444b8832) (w 0x18c60fd863080a3 0x191a214c1d50851 0x4ac07941cb8396 0x4ae0d985e881e7)))) (q (q (q (w 0x72133c5f704cd 0x2fc02c401d81e2 0x2fe0fc842880b3 0x19aa214c0c91011) (w 0x17a626484cb096a 0x191e196845308d5 0x101a335c69f0509 0x14bc2b181db06b6)) (q (w 0xd6c20246bb8232 0x1016297856303ba 0x7760ee87e1080d 0x7ba0e1c1c30e21) (w 0x137a203c47d0912 0x194e22783330ca6 0xbaa351c41d0d45 0x5fc09446c78086))) (q (q (w 0x1b2620c840f08ae 0x1b22368c1f90a91 0x8ac3ce45d18ba2 0x61c1af46dd892e) (w 0x7f40e9435f864e 0x4c21541d381ae 0x10ae1d783a50b1a 0x72e24b854b0395)) (q (w 0x125c2a587ab02bd 0x17ac22487588b1b 0x1322374c0e701d6 0x150a377c48508ee) (w 0x1b32378c387072a 0x97c2cc46f78686 0x12c4325868a8df7 0x6040af464b892a))))) (q (q (q (q (w 0x86411081468e07 0x10ec14e87b0828f 0x88618a86b48433 0xa7624a83990ce5) (w 0xc0c00780130541 0x17c215cc2bd0572 0xbd41e142bd8552 0xe542eb42f585e2)) (q (w 0x44c3834315870e 0x1e43da425384a6 0xa94150873280f3 0x2400983030ce7) (w 0x4e40918337001e 0xf9a35ac38d07b2 0x10c421a865901e2 0x1c3e39085f08e13))) (q (q (w 0x51238ec5f50cb2 0x5160a3806d00de 0x7120a3c1ab0a81 0x2dc29780ab0a4e) (w 0x2ae03b81ab0d0e 0x2de16386c70d91 0x149c35d84d10809 0x4640d583dd0a82)) (q (w 0x130c146864089a3 0x4b40f246bb8a7e 0x854437800b00fa 0x16c414384b50372) (w 0x7960fc86d10336 0x166183835b00b1 0x1bea027c04f02cd 0x9ec28041678946)))) (q (q (q (w 0x14a429384f7080a 0x42a10ac3dd0232 0x123c1ff87bb02a6 0x7240e686dd0912) (w 0x10411981fd01be 0x120c28840df892a 0x42c0e8427b8902 0x74624084830f76)) (q (w 0x12541c383410695 0x714037801c860f 0x14c429384f70ace 0x621ffc1ab0a5e) (w 0x9c030852909ee 0x1e4039800100de 0x6ac07883dd07fe 0xc7423440018232))) (q (q (w 0x1aa4356828e8033 0x130c2d783c2804f 0x1ba2030c4df070e 0x13437a44f78832) (w 0x80414745118402 0x44420745af834a 0x2cc264440f8a02 0x13c4273862e8167)) (q (w 0x133c27b82208d5b 0x6940fd828e89ef 0x54c0aa827683f7 0x8dc12d80ee8d8f) (w 0xc0c1a0849081df 0x1242368c0e901d6 0x192c1f08241041a 0x183c1c383410cf6)))))) (q (q (q (q (q (w 0xf862588495064e 0x1b7621e816b08d1 0x1144264829d07c1 0x12543078713070e) (w 0xc7436e429d8962 0x54c0aa8272863b 0x12c413885c484e7 0x141400b81c484e3)) (q (w 0x19dc2f0855f0a2e 0x183e08c81ab01e2 0x81c0a8803d0285 0x1e41298165049e) (w 0x183c383813500e6 0x46412182e307fe 0x3c40ea80450356 0x183c39e8540807b))) (q (q (w 0x179426440738356 0x7bc20381a9079e 0x10bc25982b882a3 0x128c30a41659036) (w 0x196432d80ef0c1e 0x1ad430285d90bea 0x1a2c34a84310516 0x59c30a4207892a)) (q (w 0x196c2d0833d0002 0x181431a85f50cb2 0xa64103838d070e 0x162424a87fb09ee) (w 0x48c3db42078b16 0xe341ec8139066e 0x94e33180d7049f 0x42e34207840e)))) (q (q (q (w 0xb8e2c58589008a 0x177c17180e90e91 0x170c2cd85bf0bba 0x3bc1fa42e381ce) (w 0x168400086150946 0x17642fa86590cb6 0x162c2c486050c6a 0x96c2d8805c8003)) (q (w 0x1a541148639087a 0x41718495071a 0x94c24a84f70532 0xa5c0304001840e) (w 0x9fc144833d089e 0x19ec3548639070e 0x17621a84950ff6 0x198c421828b049d))) (q (q (w 0x17621a835700ba 0x1a4c16986bb0eb5 0x8a42ec833d02be 0x19ec3548639070e) (w 0x10d424a87fb0882 0x81e06b86b480c3 0x402e806104a5 0x9e41b784bb09e6)) (q (w 0xc1c15483ec8003 0xd4c232833d0862 0x157420c844d0c8e 0x70426885290cb6) (w 0x176410b82890a7e 0x1760d580f106de 0xcf4307844b0cb5 0x11f425984310876))))) (q (q (q (q (w 0x17426486ef0996 0xdbc24a81f90c2a 0x114c196846880bb 0xcb420c80b680c3) (w 0x7e430a803d0cb6 0xcf42fa865d04f2 0xe641c383950b42 0x18142fa865900ba)) (q (w 0xf6103800106de 0x1760e0869f0d5d 0x185412c81ab0b6a 0x8dc10b85490526) (w 0x2de2ec82290b62 0x13a02ec1ab00b9 0x50c01f8431031e 0x1b40d6811b069a))) (q (q (w 0x71c2a0856300de 0x18d428b85050e3a 0x17d432c80f10cba 0x1c2415484e480db) (w 0xf74036855f0826 0x1b632c85f5092a 0x1134093841907f9 0x1854036865b094e)) (q (w 0x34c141859300ba 0x14fc2d080b70d2e 0x3c42ec82170472 0x125405985f50cb2) (w 0xcb435d406d86de 0x2ce07885d9016e 0x13f430a86af0b69 0x2aa05bc5d90a92)))) (q (q (q (w 0xe8429381c5015a 0x91c29781ab00ba 0xa4405b86150b6a 0x3c42ec854909fa) (w 0x954055805c815b 0x1761d080f10c2a 0xf6c32d84a70895 0x3c421887090bc2)) (q (w 0x63420781e48157 0x95c2af828f0a2e 0x17d42ec843d0156 0x104c02c84008157) (w 0x143c2ad85650bc2 0x134c2c385830b0a 0x91c12b844502c2 0x16c432d86a508d2))) (q (q (w 0x122425584b50896 0x2ac263847d090a 0xe842c9805d065a 0x197431a869701a6) (w 0x2b405e80f10bb2 0x2cc30285f50cb2 0xe1c1ca85a1067a 0x17d432c806d0732)) (q (w 0x41b784950c0a 0xd044274001807a 0x61038000807b 0x8dc21a841d0a3d) (w 0xe54030833c80b3 0x14fc2d88059070e 0x10d42ec84950452 0x1661f185d907ee)))))))) (q (q (q (q (q (q (q (w 0x8a429f85b10c81 0x4103805880bb 0x9a414e400186de 0x1fec2ec84a301e6) (w 0x18632185b480b3 0x1494193867f04e2 0x6ac30781c10cb6 0x1a2c21880590c2a)) (q (w 0x176424a83570c96 0x1b630280f10c46 0x128c2e4831d0dfd 0xf042c040ab889e) (w 0x19fc32185b5042a 0x18540d581c10a4a 0x1b41c3833d0156 0x1fec25885d9042e))) (q (q (w 0x3c431184e90cc6 0x182036c36f0c0a 0x14943a9867f0782 0x6ac30781c10cb6) (w 0x168419e8615043a 0x10f41cc838700b2 0x1b435484c90862 0x12541ab865901e2)) (q (w 0x1fec25886050bea 0xdbc31184e90cc6 0x16d40c6809e80c3 0x113c169829708d2) (w 0x18ac20e845c80db 0x113c055861500da 0xe641c385a1067a 0x18421a867b0e96)))) (q (q (q (w 0x13a433184b10ff6 0xdbc30285d90c46 0xe943a940618002 0x24009867280db) (w 0xe343c840ad801e 0x544240884e8167 0x1bcc1ee84fb0222 0x106404f866f0c36)) (q (w 0x69c2cb846b0326 0x16ec238862b0b4e 0x33c06a832510a2 0x125412783d10192) (w 0x3c4317832f071a 0x2b405986690bf6 0x10c421d843d007a 0x1edc19286dc815b))) (q (q (w 0xab419c869b0482 0x12cc1278733019e 0x1a2c2628487096a 0x90205bc38d092a) (w 0x10f4056815b022a 0x64402740ad816e 0x46c0d7806f007e 0x141436f8541038e)) (q (w 0x17842af85590a2e 0x11ac21884190c4e 0x9040d3820508d2 0xf1c2c783250dba) (w 0x32406a860108e2 0x1ad419c81150d36 0x18a4312803d01e2 0x2b426784e90bda))))) (q (q (q (q (w 0x1841c6800106ae 0x1a142eb403f842e 0x13a430587fb0166 0xe34000803f0bfa) (w 0xe3424a824b00c2 0x121c06d400180c2 0x184000838d1036 0x16640fe83f28003)) (q (w 0x1a742db8387067a 0xfe3fd85d90466 0x1014027c55b0e45 0x3f432d83dd0232) (w 0xcf41908247030e 0x122c1a086810e26 0x1a2c21886ab0902 0x172430a822b0ff6))) (q (q (w 0x176411d854b08a2 0x46412481c280c3 0xa5c32d80c50b6a 0x6740c084190b26) (w 0xcb42348463031a 0x1841c384c3067a 0x152c22885c90c2a 0x8f42d085d9042e)) (q (w 0x1e12030c23b0ff6 0xf9c15480ed0ffa 0x464202855b07ca 0xc4175406f87ba) (w 0x196c00d84190d92 0x1bfc123832100de 0x1aa421881d10e26 0x172430a832d092a)))) (q (q (q (w 0x19642ec823b089e 0x1f241c3833d0bea 0xfc31180610ff6 0x37a00dc6590bea) (w 0x198c27486230bb2 0x6e1b780010036 0xf8c2ec823307ed 0xfe1e0819e8063)) (q (w 0x64c23483310b25 0x19fc29c827d031a 0x16d406082490e22 0x196c30a8119007e) (w 0xcf4228835f0156 0x1aa41c382170a96 0x13a433187fb0cf6 0x6c21a80310c46))) (q (q (w 0x12542ec85f50b42 0x6e000823d06de 0x17ea018c00103a6 0x1b4201fc5bf0b9a) (w 0xe3424a85cd0f22 0x157c33f842480c3 0x92413e853d0a72 0x165c2dd819300ee)) (q (w 0x10c4030862f0cd2 0x121c1548311042e 0x2f406a80c90902 0x1aac40b8309069a) (w 0xfe01f838d0d6a 0x4641f2855b0809 0x9542e8862707ba 0xc4421885ad0f66)))))) (q (q (q (q (q (w 0xd3406483410552 0x189435a86ab102e 0x75401f84e90bda 0xc400d838d0002) (w 0x1be0128688807f 0x18430d81f509ea 0x1204243848f0622 0xe343558817069a)) (q (w 0x13d4037881680c3 0x13a430681b303ea 0x6c000803f00c2 0x121c35540318062) (w 0x6c1c680311036 0x108432340018002 0x10ec018c33d0037 0xfe0d2834d0d0a))) (q (q (w 0xfc030c53f0bd1 0x6a01fc4950bb2 0xe541c3833d034a 0xbac375846a8037) (w 0x1084026832d08ae 0x80400d853f004e 0xe1c19e85d9092a 0xa5a00dc1a5072a)) (q (w 0xdbc00d402784ca 0x6e1b78001007e 0x1b3437b811f0549 0x1340ab84710292) (w 0x2d43ff83e0807f 0x125425884c906ae 0xd041dc86e080df 0x1bc2da8297067a)))) (q (q (q (w 0x8b42e2815f041e 0x1764428810f007e 0x12c4264864b0ff6 0xd04018403f892a) (w 0xfc2c681990d56 0xc63fd85d90c96 0x125402c80ab0f7d 0x194c2da403f8bb2)) (q (w 0xbac0c68321013e 0x1084026832d0666 0xd5c302803f0c2a 0xfe33186230bb2) (w 0x7fc0e581990bb5 0xe1c2d0833d007e 0x1fec2ec80310732 0x6c31184e90cc6))) (q (q (w 0xcf200dc36f0002 0x594018c387072a 0x6842a8815e807f 0x10d424284b501f2) (w 0x154429f4059883e 0x82c0d0406f834a 0x113c231846505a6 0x1bc31184e90cc6)) (q (w 0x107c01f80590e96 0xdbc2ec801b086a 0xa7c3db401b8002 0x12542e982ad0b9a) (w 0xcdc1e8403f871a 0xc0c1d2869a80b3 0xe3401f85eb0ff6 0x32414f83c6807f))))) (q (q (q (q (w 0x12541ab86bd0d36 0xfe01f84cf071a 0xfc34d832106b9 0x6000801b071a) (w 0xa9200dc0d70271 0xebc324403f8606 0x1ce335807280df 0x133204fc85109e9)) (q (w 0x7f427f40ab90e2 0x2ce0738510815b 0x2de1c684950431 0x306176803305c9) (w 0x31619683350011 0x36e0e281450a81 0x37e337860f0cd1 0xd8a079c0890ae1))) (q (q (w 0x12404b40f98756 0x45619f836281fb 0xbba08dc47906c5 0x54c178833508b2) (w 0x49e04481ee823f 0x103420580390251 0x147411285b08073 0x1c7a09cc73109fa)) (q (w 0x11cc1b34143830e 0x54624083808293 0x55e07480eb0921 0xe4a0adc237104d) (w 0xb141b14165874a 0x12a43ed41878752 0x63e07886b0831b 0x46a0c8c3370bad)))) (q (q (q (w 0x128407c411b88e6 0x66623e879e81f3 0xd941b483770789 0x1154168861c833b) (w 0x23404582a0833f 0x11ec24788628343 0x6ec045806a835f 0x6e42d841c1868e)) (q (w 0x70e21182930373 0xb2c07380eb0821 0x180a0e2c5d5094a 0x81c2f341c78002) (w 0x13a427185d90b96 0x12540ab41cb89ce 0x15520abc4b1067e 0x10640e241d189de))) (q (q (w 0x427785e6838b 0x3400380110aaa 0x1ebc27585ea83a7 0x213c1c385d90606) (w 0x15d443f833f0c6e 0x179c0038011001a 0x44003855509de 0x12840ab41e5801a)) (q (w 0x74e0e981e482af 0x3ae07580e50555 0x17aa0f2c0b30b7d 0x42ba81570396) (w 0x55e00680070022 0x74c06b83ab1091 0x7bc27685d883df 0x1c00881cb0ae6))))))) (q (q (q (q (q (q (w 0x360ab85e7001a 0xe0c1c5832b0605 0x1cea008c3d307ae 0xe9418181cb8716) (w 0x17aa008c011075e 0x176406b801109c6 0x179c00685d506de 0x1a22006c1d302ae)) (q (w 0x170c0fe80e501d2 0x3a61c780ae8023 0xf4a0abc0cb0e85 0x8161d181ef8706) (w 0x8561c583830605 0x866148851b0529 0x21aa10ec3a910d5 0x1be415342298746))) (q (q (w 0x11fc1b3886b00fe 0x1d22115c48b08ee 0x6cc0f8876d006a 0x1f40428574806b) (w 0x4641ee84fa845b 0x8e608c8714846f 0x17fa11ec025015d 0xb1408d4241876e)) (q (w 0x22125c3a906a2 0x19e2127c3970712 0xd4424a825389da 0xe2c1c1800884b3) (w 0x941258271847a 0xd42125c33f02f2 0xcfc12c427f892a 0x5e4012824b0cc6)))) (q (q (q (w 0xa260fe86ac8497 0x19bc358803b012e 0x13d4154861b0ae2 0xcfc076810d0eaa) (w 0x21f412585fb0cd2 0x49c20480e08517 0xc2c05d80c70406 0xdcc19087b7078a)) (q (w 0x11cc23d836906ce 0x24c04b823d06a2 0x5c40128021067e 0x1d54084815302d2) (w 0x92c1e4828b004a 0xea40a440bb90fa 0x38619f827106a2 0xcfc07087850219))) (q (q (w 0x4261b584b881c3 0x12741a788630706 0x198c0708025021a 0x21f419f824b0176) (w 0xe8c1c188528177 0xab425c40e1867e 0x11cc1b483670642 0x422093c0e1067e)) (q (w 0xcfc070812710c6 0x9dc2d786ac81c3 0x43c0a9815502de 0x49e0ff84bc8213) (w 0xd9425483bd0212 0x15ca084c2c506d2 0xb34241814980d6 0xdcc1ba836506ce))))) (q (q (q (q (w 0xb341bd814882ab 0x11cc23d836906ce 0x42425c8155069e 0x198c012833f055a) (w 0x2ec012817901c2 0xc1c129402590fa 0xb1419a86630f6e 0x13417482ed0e6a)) (q (w 0x9605d80250842 0x1d140e582050f6d 0x35c0e587b68177 0x19e427686630746) (w 0x196032857281c3 0x9432b80010f19 0x18cc02185728213 0x198a0a4c1850c76))) (q (q (w 0x35c02f415586de 0x554084862f00bf 0x16c20b4c0250cae 0x55432b42058f3a) (w 0x6140854155804a 0x20bc0b780210ae6 0x182c0fe80ad0362 0x18bc0aa80d702d2)) (q (w 0x524086424b8212 0x2024002410d837e 0x9c404981b103f2 0x92c06b810d0042) (w 0x424317816902aa 0xffc0ed4005804a 0x1bcc0d58119004b 0x1dc012410980e2)))) (q (q (q (w 0x42417e81ab0232 0x16ec27c84190cde 0xe0c3db8429064a 0x72c19c86bd1092) (w 0x17ec1e481490cd2 0x169c06b82790002 0x20bc032402582c6 0x182c0fe8689012a)) (q (w 0x9600280d7004a 0x94032c78d0c5d 0x213c3c640258002 0x4260128657067e) (w 0x42431780d70175 0x17fa012c0250cae 0x1a442b940bb8746 0x3cc2cf81e10376))) (q (q (w 0x22425e833f0fa6 0x4260bc84bc81e7 0xc15a80690295 0x3cc210804d0212) (w 0x42615a825880d3 0x19e2086c179012d 0x149c24a8705097e 0x4d4154851306a2)) (q (w 0x19a406f80f10d62 0x15cc08081850c16 0x464086803b0086 0x4240bc85710cde) (w 0x3cc30d80690bf6 0x141b78657067e 0x1edc1b9822a80d3 0x122c1a583f90a9e)))))) (q (q (q (q (q (w 0xacc002841d07f6 0xdbc32b40058932 0xe241a74005800a 0x1a413c820281bf) (w 0x8fa079c1d5037e 0x10642b881790122 0x382048c33f0596 0x11cc24a871910be)) (q (w 0x3860bc833f06a2 0x157c2ac86df0051 0x38415484130d62 0x19d4079862f0212) (w 0xf740788131067e 0xdbc32b80910cde 0x16002866900d2 0x1430d81f90d59))) (q (q (w 0x804356400580d2 0x1600285fb00d2 0x1a400282890c15 0xd3c0118792800b) (w 0xe3c074882f0136 0x10fc18d4023819e 0x1a61c586b68053 0xe6a048c07f06d1)) (q (w 0x22070c2f105f6 0x1d02079c5c1058a 0x1cec2eb4109875e 0x43601e87450cbe) (w 0xf5a0a4c32f0321 0x6e4147414b85a6 0x3343cc866482ab 0xae421b813c82d3)))) (q (q (q (w 0x5e606e8604827b 0xc520c8c4a91045 0xe0c0a441b1865a 0x78627686088377) (w 0x6ec30241b18362 0x12441441b18362 0x80e25086fe8377 0x8ae18a8637038d)) (q (w 0x80a0bcc179038d 0x139c305424b889e 0x71c115824b04b3 0xeec12c424b82f2) (w 0x71c115824b02f2 0x113c1dd820282f3 0xf40a483d08407 0x5260e3865f0756))) (q (q (w 0x6c61eb81b107a5 0x1822115c4a10b45 0x5e40f0424b89c6 0x89c05841798c0a) (w 0x17140c586fe83c3 0x62e24a84b109ba 0xbac16b8633077d 0x20c13042598672)) (q (w 0x82c0b5870284c3 0x82e16e836882d7 0x1c32138c36f0af9 0x126c12b84e10206) (w 0x1c042a682668513 0xe2c2a142678366 0xa840bb428b8706 0x3412d41778546))))) (q (q (q (q (w 0xc61c680308523 0x1332116c0890459 0xe2c02c4297893a 0x59625b816480b3) (w 0x242114c3450451 0x9741444091868e 0x27e04c809e8513 0x72055c49d0155)) (q (w 0x17dc0de401d8356 0x99e2fb8266837b 0x212214cc3390055 0x12dc036429d81ae) (w 0xa741b986bc80db 0x9a43ba429f81ae 0x1bb427c42a78946 0xace2de802a8557))) (q (q (w 0x1214385817f0819 0xcbc194417f893e 0xb760a9875e8573 0xa8c152818d0aed) (w 0x1964209865a831b 0x4ce3e1813285c7 0xbbe03f80870af9 0x7ba17dc0010bf1)) (q (w 0x159c00e41ef874e 0xbf6064809a803b 0xc261b787f10ca9 0xa4207fc0ff029d) (w 0x6943bf85e30872 0x56602481588623 0x96218ac07d0859 0xd7415580370892)))) (w 0x13421085d30672 0x1234278878d0cc2 0x38c1ab81ff0c5a 0x37824e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(2,17046683745),(4,119860593524869),(6,163),(7,119860593524871),(8,12953346100),(9,119860593524883),(10,702641815212294172),(11,1333088032240345093),(12,1071986468653228208),(13,123709823770817),(14,1052338497703708889209842769924),(15,9408852893623519715490),(17,1099002016485884061),(18,1144038011685601406),(19,140201625657503),(20,127557107581101),(21,1148545463832150192),(23,122060220211335),(24,139103053660256),(26,1148524020133961863),(27,9297974257601370619991),(28,609138438975003871658447847592),(30,16980386011),(31,65894242622850078675615876),(32,123158255804585),(34,1491011),(35,8560118009301302583429),(39,1878121998141136994),(40,4575283464424686755886),(44,15101313229),(46,76473265890690621108625570),(47,15101075625),(48,9335151500565344010402),(50,139654889734270),(51,122060220784775),(52,1843405),(54,140203236532443),(55,1148557008704381135),(57,5132068673491790788065318878486569),(60,11437373169107428777991),(61,1134994527406293116),(64,8560325195776425787526),(72,135254360244371),(76,1876188),(79,120958561460392),(81,1071984270166909094),(83,14765711541),(84,106115490029732),(85,107765093073077),(86,106115490029728),(87,1802436),(89,12953395363),(91,16980385997),(93,1108009218089869462),(95,1148557006153900192),(96,127557309071495),(98,14631444613),(104,8301904129064732737693),(109,51177428023221085351112044226535464966),(110,16980386007),(111,134155117150365),(112,1135030266232430748),(113,12953493673),(116,15101100189),(117,1876131),(119,9408979023550479835298),(121,981902929958592674),(124,1148541614467727558),(126,12349259909),(127,70126146975193350909526149),(128,101167217836179),(131,810742502202318980),(132,140202833731744),(133,1026915284316102788),(134,9335065929422772371508),(135,1026919682631049348),(138,135254830145734),(141,134705074331846),(143,9371990951015598104741),(145,2072795),(148,819750800968704134),(149,77078356052838589461323934),(150,1035923583082487942),(151,1035927981531652230),(153,767612286896954306927079505956),(155,118210453495968),(156,68009198625297191075578015),(157,127008694124740),(158,9003051565392896573645),(160,118209849221256),(161,869295894897680544),(162,262463237855265752723526688774),(163,11363649245956488470569),(164,9408979012006480085044),(165,9408852909567713460384),(168,9224484548023292747930),(170,58337681405931764606984354),(171,1013428127618572447),(172,138548264116348),(173,139102986444973),(174,1148524020133838998),(175,102266259734690),(177,15101075613),(178,1148541614736023735),(179,1148557007093506231),(180,9408708773486836072605),(181,105016045478050),(182,130857454665901),(186,1387177408666705956),(187,8523125425466923597956),(188,15033860148),(189,15089936610131060293671),(190,8412544059460740776068),(191,631425288912419899384035377314),(194,1876115),(195,1108009217821393103),(197,9408979023552426246306),(198,7932829615108083712054),(199,31133566403654605366173704),(200,122060220809399),(202,8265145769249180598430),(203,9408978994411810865312),(204,138003139313814),(206,628947897159989211547749826710),(207,9408884439714182652111),(208,7932987261437885997188),(215,1679539),(216,1013431974029951028),(219,1148524020133937302),(220,869295345410384034),(221,116009349562505),(222,76775866442592694123798678),(224,118209782169747),(225,40878426302497288905804129493987901600),(226,15503482966),(227,139102583685172),(228,103366442524836),(229,15101173920),(232,864771401797632125),(233,1573027),(238,272377941065462160914611748886),(240,66498041305732462838784154),(242,12953346088),(245,16913006719),(246,9076653869361651949718),(247,123709756276895),(249,1139534413736353954),(253,869299194305093801),(257,140204712845519),(258,73751596286482728707563682),(259,16980385985),(260,124826092160020613624643610),(261,9076847541189870796937),(264,75867068878839691840135330),(265,9408969986663807099036),(266,123709890871459),(268,7121289991448763343008),(269,1148557008100139191),(270,9076811512392852299911),(272,9408979022453518377122),(275,869298643609600157),(276,1108009218089869447),(277,9408839394919600980130),(278,100615448461398),(282,7121289990349184581792),(283,32644797613767974040444964),(284,11437445226701668032534),(285,140204712566957),(286,14765301893),(287,127556637491333),(288,1108005919286091926),(289,89767428043307229095829545),(293,138550545735732),(295,121509860581509),(297,139654889193569),(299,869299743725289634),(301,1148524020670759074),(304,968380035106070664),(307,74357940782199960312914070),(308,1148522920622260386),(309,1148522919883980959),(311,9371954918371362455710),(312,1008886589873487959),(313,864796144030818462),(314,1098994319904645284),(317,1112514464635592872),(319,16980263108),(322,11437445230550093045801),(324,8449478085502700003490),(325,1013431426019033128),(328,140200686117036),(331,106115490029746),(332,1148545463832289456),(333,1108007568822427783),(334,15101313217),(335,15101288641),(336,887298196832829572),(337,896305396087570564),(338,950348591616016516),(339,1148539963052490914),(341,9298230997419579539653),(344,1044949476517675141),(345,9408884439712974512290),(348,8781663611061588770958),(350,15385471822129722204201),(352,1107989974287311011),(353,1468220762757849094),(359,819750800968704151),(361,140201759989950),(362,8523395679379461947524),(363,1035945575865442438),(366,1135012671898640540),(369,881482829618542753614930550825),(375,1008924524165496928),(377,923326993851793540),(378,1008928926440464542),(379,106115154313366),(380,932334193106534532),(381,92367298945064),(382,123707407458440),(383,986377388634980484),(384,140204511649982),(385,119860593524899),(387,16980336836),(388,1135006620826173537),(392,9408879935012828684450),(394,9297983254903410098230),(396,13208332683068297371689),(399,1031425482020004004),(403,140204712976574),(409,140203303493808),(413,15101313169),(414,1008926177124515936),(420,9224371956933029240979),(426,1396149973036736534),(434,122060220711062),(437,123709488226454),(446,1008906931979452512),(447,15503909011),(457,1148555358832697527),(473,77078356066364781506085023),(479,9408974512256620175567),(500,1148544912331382946),(505,135802304004277),(508,15369609380),(511,93997782959210404992327709),(512,1612349146651205702),(513,1612349146651205670),(529,609136019573626447386241253544),(531,1107986125795221654),(533,9408852910117267865652),(537,968389931314954423),(545,1135037413527748780),(547,110629920931005530200719430),(549,135255434215631),(556,1144045712428351662),(559,9408947491206262562978),(563,106115020095621),(567,140203236507838),(568,864795044384989340),(599,125906363785349),(606,12349415574),(613,139104060407996),(618,9298230997419579277484),(623,140203706269886),(624,869298644079460514),(636,9298230997419579539660),(640,10920927384338698674214),(641,7121271975399509983389),(642,3547445),(643,869298094524981415),(644,1099008066820260036),(646,118209647952019),(648,12953395366),(650,1148552611127369911),(651,3547433),(652,3187015),(656,118210453504159),(657,139101174423733),(659,3416373),(661,11474329710398745780265),(662,2924855),(666,3547447),(667,968378385838825638),(671,1139516821281816738),(672,11363649245956354228265),(673,981897982156013608),(674,9408839382824302059682),(675,1026900988382969956),(677,1139514621721690274),(683,1134987379439861884),(685,3416421),(688,53498768002128574111096840),(693,1603406269162233892),(695,623995531359238163929329189020),(696,127008023134358),(697,1143994578694602878),(698,963850593599782998),(699,819735405523927094),(700,118209849516195),(701,1035908187637710950),(702,1008886589873487968),(703,1135026966690889852),(724,77076142303933757819994272),(725,711649014467035166),(727,106115624304809),(728,106115355779234),(731,9408978994413287415970),(734,1148544911525945506),(738,76473782561661418252648610),(740,9408979019151762096290),(743,69521536626559029465325737),(759,17114521807),(760,15385039458423552778281),(767,1108007568822427798),(771,9408965512753544028359),(775,3984960646211910934569),(776,1134992872366907445),(779,9408979001009685995682),(783,15369633928),(792,74356059200793093166407842),(796,140204713017569),(798,1107986675685277831),(799,887309742778802308),(805,140204712886445),(830,1148536116574019782),(831,3383607),(832,140203706269907),(833,16980345042),(835,11437373172956055117855),(836,101167217918116),(838,1148539965200285846),(839,17114521759),(840,16376283269),(842,1148557009576755388),(843,106113677393950),(844,55616122338037385077784606),(845,15101313244),(848,2287643992259098345492),(849,1139544861513105604),(850,4990042273254063605149242020479144),(851,15235555533),(852,1148557009576886460),(853,14765670581),(856,31133566403654604560826376),(857,77078356151918331690451106),(858,16980385952),(860,869298094323605664),(863,1387138925356941332),(864,139104999932092),(865,968383332164452484),(866,1148524020201029791),(867,1144019320927789214),(869,16376283205),(871,127557107761288),(873,1679517),(874,810736450055700532),(875,963858837386477632),(876,8560158546095726952584),(877,88521222914112),(879,3383655),(881,1139534415682732237),(882,140204712927420),(883,140202833739935),(885,1144045712428294318),(887,139103456428220),(888,1139532215585407016),(894,15570935944),(895,1148557009711120606),(896,1098979476296319149),(898,1387141674270367780),(899,1396149973036736550),(901,1148555905367113890),(903,15385575404921151725609),(906,1396146124611698710),(907,609136019573626447386241278120),(909,12349415584),(915,16376324292),(916,130857454641328),(918,118210789040275),(919,9408965501208202059959),(924,9002839869819446362245),(930,123709488226464),(931,12349341829),(932,9408708773487305965734),(933,139105000005820),(934,9076843046387410083975),(935,140202431144134),(937,140204511650014),(938,14430011573),(939,9408965512751396298927),(942,5172633476381584306014609172873350),(945,1148555360443285615),(946,9076874545743393079471),(949,1044962121102721159),(951,1612345298226036774),(958,1135011022027219100),(959,1148547662855143593),(960,134154512572549),(961,1148555360443547711),(962,14094467253),(964,8560113498003617153156),(966,17047715905),(968,140202833838287),(973,1148557009710989502),(976,13208364209366676987945),(980,1098981675319574565),(982,13208332681418425950249),(983,140202162667727),(985,981897982156210240),(987,1144034165945630846),(988,9076667383459068944534),(989,14094344325),(990,9298167942076524232860),(995,9002898420463295701126),(997,16913006689),(998,9298258014618626179228),(1000,981902380337037398),(1001,118211594346631),(1002,129660762420795607546511374),(1008,2941239),(1009,1616826354777866278),(1014,1130537659238097060),(1016,14429888645),(1017,127557309087877),(1020,1148555360443285679),(1021,17114833101),(1023,16577888476),(1027,108313439436965),(1029,1035950524204638342),(1033,76473782561664169179316385),(1034,76473782561643824523026564),(1037,139105000005852),(1042,106115221397654),(1046,118209849131143),(1047,12349341831),(1049,103366442524850),(1050,135254360244374),(1054,869299194305118383),(1056,1035925232349929606),(1058,129757943177392),(1060,15101313184),(1062,140202632265903),(1064,1802373),(1074,140202833731774),(1085,1876178),(1087,16980304077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970203,get4 s1970203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1ec3c0848f0e71 0x49e18a861880f7 0x4043a3882f0aad 0x1c140a286be84b3) (w 0x21c03f8556828b 0xce4373878c862b 0x1aaa18dc1fd0c5a 0x201a18ec3410706)) (q (w 0x8c3448701006e 0x123c057849d0bce 0x8e05386550d56 0x1a42bf87910f19) (w 0x8c0fe862d063a 0x6040d340238cc2 0x11ac1f784428643 0x9cc1a8832108d2))) (q (q (w 0x113c19d84df0d02 0x1e34190c32f075e 0xc74034857f093a 0x18b418d81ff03ea) (w 0xc820ffc66103fa 0x1a42bf849d03aa 0x1d7218dc0b5063a 0x99c0d980850ade)) (q (w 0x179c18d86190946 0x8c1c78213093a 0x252109c1ff0cc2 0x127406482fd00f6) (w 0x52a03dc1ff0cc2 0xebc10980d70b52 0xc74034857f0bce 0x1ec2dc81ff0cc2)))) (q (q (q (w 0x3260ff825880f7 0x19e406480d703d5 0x18b203dc66100f6 0x181c33e40c989d2) (w 0x84406486790942 0xea42f380d705ba 0x1f1c38d80370caa 0x1d5419f83a900ce)) (q (w 0x7fc03d80370caa 0x1a42bf8023071e 0x8e24e8661063a 0x25c25e810102b1) (w 0xdc0fe87ca806f 0xc2418a40378046 0xdbc32a407b8046 0x8e011803700f6))) (q (q (w 0x12743c0802104e9 0xde23a87ec8043 0x15b203dc3390dcd 0x10ac0d840c982f6) (w 0xaec057414b8396 0x5ee3b2842282b3 0xac20d8c47509b1 0x113c27c41ff8096)) (q (w 0x80c0a4421185e2 0x18243058605038e 0x52627784e909e2 0x3fa0c8c4330321) (w 0x106c015404b8096 0x52c0bc40ff834a 0x5e408681c68297 0x5260a485fc821b))))) (q (q (q (q (w 0x52c305810d0495 0xf240a482790daa 0x20c049410d82f2 0x8cc24b82048293) (w 0x1d2c3dd810a8297 0x7243638489091e 0xa5406385231066 0x8cc0a5828f0b6e)) (q (w 0x7cc02085d503fa 0x35c020410b8baa 0x14420bcc6b90083 0x5e427080410286) (w 0x21ea020c1fd0baa 0x8b40f641438902 0x145c0994179895e 0x1f42089c1130a6a))) (q (q (w 0x6e1ec801b066e 0x1f4427181090cad 0x6c1c6838b0caa 0x174263401b853e) (w 0x10d4307864e80bb 0x1f44196805d0862 0x184c2f986510246 0x65c3fd810d0442)) (q (w 0x12c40858495017e 0x139c27686570caa 0x6e2ea801b0c9a 0x13c432a86b50c99) (w 0x6e00d862109de 0x137c05fc16b08d1 0x1f441d7844f065e 0x10d43a583850722)))) (q (q (q (w 0x42625885d51036 0x2fe21d80bf0995 0x11241ef84170071 0x6e438b4123893e) (w 0x432099c1f90526 0x35c00d416b89c2 0x1a543ff80ee832f 0x139c32b85d5092a)) (q (w 0x6520dcc1970c9a 0x1d4c13284c10032 0xc9c11084490b7a 0x130c2d740198962) (w 0x1f4425882d300ba 0x6e424a8395070e 0x65c32684e70cae 0x42c08641c78baa))) (q (q (w 0x193c0e385f30c1e 0xb4c02e8431086a 0x195c00c86510962 0x17540cb864d09ce) (w 0xe541c387d1092a 0xa0c35940198372 0x6c2ea84950032 0x65c32684e70cae)) (q (w 0xdcc1ca87d08033 0x6430981670436 0x193427386570372 0x10641594019832e) (w 0x9e436b405d8672 0x6c00c865509da 0x42e19c85ce8033 0x1f441e683cb017d)))))) (q (q (q (q (q (w 0x1b4224806f0ea6 0x1be25885d5064e 0xe941c281510f35 0x1ea411b40bf8962) (w 0x1aa440984310256 0x1944084864f0962 0x4ae2f9849700de 0x21941c283910fa1)) (q (w 0x8ec2ea826b0766 0x14ec218804e82a3 0x85c13e838d0c72 0x19441ee80bd0256) (w 0x424327801b00de 0x19340a885b30492 0x195c277865509e2 0x13e00c862109d2))) (q (q (w 0xc1c095c7910fa1 0x14ec2ad83e50552 0x1b94218821704fa 0xf7405e838d0c72) (w 0x193c00d806f0ca2 0x193427486570212 0x1884277865509e2 0x175402786170032)) (q (w 0x19340a885b30492 0x195c277865509e2 0x13e00c862109d2 0x185c1c6803d0255) (w 0x1954278864d0baa 0x1884274865709de 0x1642037c10d0032 0x1bc2f9819301aa)))) (q (q (q (w 0x1934086801b009e 0x13e00c862109e2 0xa9c228854b1025 0x8ec02786130b92) (w 0x6c2ea810d092e 0x195c25884f10c9a 0x1884277865509d2 0x2fc3e8404f8032)) (q (w 0x17140af8865041e 0xe3437287fb0c96 0x13c432685d5092a 0x195427486570962) (w 0x1be00c862109de 0x1bc37280cf08e1 0x1954326804f037e 0x13a427784f10cae))) (q (q (w 0x6600d80190c42 0x3a00dc2330219 0x1962027c229043a 0x4f43d9406f86de) (w 0xe2c0ac40bf8932 0xed41a486c2819f 0xed42ff40d5896e 0xb2417241098942)) (q (w 0x7fc02384428257 0x69421088450096 0x11e19c820703ee 0x1df4122820d0845) (w 0x4f60aa86a48097 0xea41d180cf0011 0x556189844282a3 0x10640bd81b30095))))) (q (q (q (q (w 0x81c146884508d2 0xb2c3f941598672 0xea408a41678832 0xca208ac4590dd6) (w 0xf420cbc2c50752 0x65c00483a30706 0x16c08a8469087e 0xa1c12b825f04ba)) (q (w 0xc11a813d01b2 0x59c00381570952 0x11a206cc0470672 0x9741408173022a) (w 0x55e254833904ae 0x65e0cd828d0385 0x11a40ac81530229 0x45614984a90672))) (q (q (w 0x5cc0aa81510d35 0x65c08a4151840e 0x45606884a902ae 0x1cbc26f848902f5) (w 0x54e254825f0756 0x5440258105063d 0x81c09e811502e6 0x54c00380d10952)) (q (w 0x12e023833902ce 0x54c025815701b1 0xce40b38047000e 0x68c014400783f2) (w 0x241c188508053 0x12e163813a808f 0x12c001880b0539 0xb9a023c2b5008e)))) (q (q (q (w 0xce415a80470092 0xf5c1b983d8808f 0x1c06780468097 0x42c06b8132800f) (w 0x3c009805d0542 0x97c0b288650606 0x6cc0be40478946 0x49c17b40cf83e2)) (q (w 0x75401280d709c6 0x1c023805f040e 0x1cb405d80f2804b 0x3a023c4a90116) (w 0x12a4046822906d6 0x754023818c80bf 0xe8c34d404780be 0xcfc0c38303042a))) (q (q (w 0x1c01284a9008e 0x1c06b81ca800f 0x109c2708296800f 0x7c425480890af2) (w 0x50c06740258366 0x10424e80fd037a 0x9426781f106de 0x3ec3c44041821a)) (q (w 0x1084059804d029e 0xa5a023c1f1034a 0x314234405f8366 0x1eec0aa83410117) (w 0x1d942ba8179013e 0x2140d981e303be 0x17540f384e100fa 0x15d414184af04f6))))))) (q (q (q (q (q (q (w 0x17c117836f051a 0x21401281b303e2 0x119c2ba405f80fa 0x17c03e808506de) (w 0x4340128041008e 0x7c407e80ce804b 0xa240a187b88083 0x10607185d90082)) (q (w 0xd040aa87650115 0x119c380828d09c2 0xa5c04f827b0f76 0x11c2be84af093a) (w 0x7c4020808500fa 0x1c01285d90366 0x16f44204025821a 0x1f32020c28f03f6))) (q (q (w 0x1d7428a848706f2 0x13843188451008f 0xd43a480410462 0x198c251825f0a8a) (w 0x17e0d981f10bb2 0x6cc0f880470a89 0x47411782570462 0x39c2708189024a)) (q (w 0x12023c05f000a 0x6cc0f880470e92 0x1402f404780be 0xb04020405f800e) (w 0x128c12f80350e92 0x1c012804700be 0x148c08681b303e2 0x43264025821a)))) (q (q (q (w 0x44c03c80da806b 0x75402285350a0a 0x37a020c0f10356 0x1d343b540458682) (w 0x3c004803e808f 0x17e15a8080807f 0x1a0a03cc3a30a85 0x1bc4360407d870e)) (q (w 0x22e118810c810b 0xeec33e83230dfd 0x3bc042408d8942 0x17cc250833f011a) (w 0x2162df84b10002 0x17ec04284ed0bf1 0x121c25b87cc810b 0x2ce1278850813f))) (q (q (w 0xa2a05dc33f0f5e 0x33e1eb83d9075e 0xa2c2a183a507a5 0x35c0e580cf065e) (w 0x2162fd80850bea 0x2142f984e305f5 0x2dc27185f8819f 0x1e434d40b7810a)) (q (w 0x1e6067828b016e 0x33c03c80d70e89 0x28e20c80a280f3 0x1b8a05bc4190531) (w 0xeac1018543066e 0x13a42fc85fb007a 0x1e42f6403d89de 0x2142f6403d807a))))) (q (q (q (q (w 0x21627784e300f3 0x17e4000803d0be5 0x139c03c403d810a 0xf601e85f509e2) (w 0x43203cc1fd0219 0x3d40864085815a 0x33e0e7810c815b 0x432068c1cd0219)) (q (w 0x8bc08640d9844a 0x37e24b810c81b7 0x432071c49d0219 0x6cc08640e783ea) (w 0x3ee0df824481eb 0x432082c1b50219 0x6fc08341038206 0x42e0df810e820f))) (q (q (w 0x432087c6ab0219 0x1d5408641138f0a 0x4762b7810c822b 0x432092c1bf0ef9) (w 0x40408641278a46 0x4ce3dd810c8203 0x43209dc7c70219 0x1fc408641438a1a)) (q (w 0x29e053810c82a3 0x43200fc01f0219 0xa5c086415387e6 0x2ae055810c82af) (w 0x43209cc1390219 0x20cc08640a98152 0x8e011810c82b3 0x43201bc0370219)))) (q (q (q (w 0x52c08640218042 0x4643f187a0821b 0x2961ba80a48297 0x6ac1f5852d03b1) (w 0x34150416581e2 0x13c05782b502e7 0x1a419f834f08e6 0x17fc0318380809f)) (q (w 0x61c02780130746 0x1a41a7847308ea 0xb0c3d6404f867e 0x4c03f836a80c7) (w 0x1fe027838b0706 0x46c19f869105f1 0xea4033800d058a 0x138c3db406780fe))) (q (q (w 0x242bf82a301f2 0x1fc033800f042a 0x13c1c683830716 0xed426c404f867e) (w 0x1eca033c4a1096e 0x33a03fc38b0706 0x76a067c4730906 0x142203ac11700ea)) (q (w 0x4f207cc2af086e 0x4e208bc1f90b5e 0xe3c33040cb8196 0x187a09cc21f0c22) (w 0x3ae0c280eb0376 0x3ac185832d007d 0x21ec04c81850682 0x1960f580648133)))))) (q (q (q (q (q (w 0x3ae007832d0255 0x30607583350181 0x1984075c4e30cc5 0x4ac27382528257) (w 0xd0c1a0803e8257 0x4f613484da807f 0x1b620bcc2010079 0x6541c9417b8402)) (q (w 0x364052814282fb 0x4409d82a10116 0x148408a80a701c6 0x6c1cd408b80f2) (w 0xbc41a837302a6 0x25c41280d70066 0xc3c03c8087105e 0xf2017c0a7022a))) (q (q (w 0x6c0684033829e 0xdc26d40a581be 0x4560d2803c806f 0x22a09dc4e30b4d) (w 0x6403c802f0042 0x22c0a880188043 0x5da017c019010e 0x1e404b408b838a)) (q (w 0x1eb2010c021005e 0x31c042402f8fc2 0x11d424480d0810b 0x57c3ab828e812f) (w 0x52c32d40d184b6 0xdbc01041438c2a 0x6a422284490286 0x1bc2d8828f048e)))) (q (q (q (w 0x34408180ad007a 0x1e40a98097020a 0x39400f815701ea 0x2aa00fc0210152) (w 0x7c232846905be 0x54c2d880d102e2 0x2a40728079012e 0x4aa00fc157020a)) (q (w 0x2052037c01f0976 0x9dc28385110266 0x294147848f020a 0x8c06f810d024e) (w 0x1e404b808500de 0x7e00f80a901ca 0x35c10c810502ad 0x7e03c80a9003e))) (q (q (w 0xd5c03c8101011d 0x44065406f8042 0x20bc04a807900de 0x1be03c80d70e36) (w 0x5ac228809909a9 0x16c400f801b01b6 0x21600f80d9001a 0x6541e18377021d)) (q (w 0x33c01b408f85a6 0x23c234844307e2 0x96c228884d05ea 0x36c010835702d6) (w 0x214037801f0036 0x3642d880790d8a 0x3aa008c011003e 0x6c011802106de))))) (q (q (q (q (w 0x9400f806f0022 0x34416818c8023 0x144280401b8282 0x1c541ff8014803f) (w 0x20d41e2807102d2 0x46439384730236 0xb9c2108461007a 0xbe415182ff05d2)) (q (w 0x22c006857b0542 0x13c0a0882d0a8e 0x9841ab80110132 0x67c24287528043) (w 0x106c186833d0776 0x17642de877f01fe 0x1052012c44900ce 0x97c242836d059e))) (q (q (w 0x11bc3a9868104c6 0x127c22483bb05a2 0x14604481e8806f 0x19c01b83e90679) (w 0x962ec8449004a 0x15aa01bc04d02f5 0xdc01e803901e2 0x441aa852f0ab6)) (q (w 0x1064232843102e2 0x17642de849f0892 0x1dc1318291048e 0x9432682650b6a) (w 0x48a012c25f0c2a 0x97c01286590622 0xcf2012c5d904c6 0x16f4394802b05a6)))) (q (q (q (w 0x9426d84b70bb2 0x9620c8449093e 0xcf201bc1f90a6d 0xddc0dd844b0d9e) (w 0xe620c85d90916 0x18e1ee831900c5 0x1be1de83b70679 0xcfc43f807d01e5)) (q (w 0x1dc3ea853280f3 0x9fa03ec39f0d0e 0x1a8a042c2a1054a 0x34042408b8926) (w 0x108401e40858aae 0x1be1d6806e811f 0x1fe204ac2631079 0x128c09e409784c6))) (q (q (w 0xfe01f8112814b 0xf2054c0f70079 0x13401e40ab827e 0x2b6090803c809b) (w 0x4a201ec14d0079 0x4c409640cb8262 0x3460988106819f 0xba206cc131034d)) (q (w 0x45a06dc08f009a 0x5e40b440df84be 0x3ae0f281d281cb 0x5cc07582a301b5) (w 0x13c276857c81b7 0x212075c575010a 0x1dc11c40f783a2 0x1b9c02e85ab0af6)))))))) (q (q (q (q (q (q (q (w 0x15dc2718573001a 0x3ac04280070672 0x9c433f80db01ee 0x88c382405d81d6) (w 0x1c0748577002a 0x174292836f0afa 0x3dc04c854701e2 0x2140b980db01d6)) (q (w 0x3d40738158802b 0xbcc17c803e80bb 0x5cc00a801103a6 0xfe12a8354802b) (w 0x33a02fc00300bd 0x33409b4085824a 0x22401f8614819b 0x51c056403f80e2))) (q (q (w 0x11dc3778061042e 0x1114030c0a30816 0x13a4269812b0c46 0xb2c25285d9099e) (w 0x129403040a38832 0x132a030c4190596 0x184226845b0a7e 0x19842ec84e90c46)) (q (w 0x149c2c380a3095a 0x14d41ce826f04aa 0xd8c32c86150a5e 0xd1415b8089007e) (w 0xcb406282e9033a 0x2d426781670092 0xfe20c82cb094a 0xbbc2b8803905a9)))) (q (q (q (w 0x1294165837f007e 0xbbc41a40398bb2 0x188c0bc882c807f 0x138c330807309d2) (w 0x66401c865b0cb2 0x185412a847305de 0xfe021803f0952 0x702030c7270c99)) (q (w 0x15f441a80f306f6 0xad415681a106ce 0xcfc3e984a90bb2 0x1b4c022833c8147) (w 0xe2406a40ad81c6 0x2d62f780b30e9e 0x176405a85ef0679 0x3560128622816b))) (q (q (w 0x25c0f040db89de 0x28427786230db6 0x1e0a050c4b70bb2 0x2c430a816506f6) (w 0x89c038863f02f2 0x25c049882f07ba 0x36c31186db0cb6 0xaa425b85d909de)) (q (w 0x2842be80430cb2 0xe240228473015e 0xd433080ad067a 0x2cc04c86d3016a) (w 0x1b6c0bc809a808b 0x198402684ef0c46 0x7e42814093806a 0x12fc2958714812f))))) (q (q (q (q (w 0x1854307811900ee 0x196c01385b5012e 0x13bc31186db01b6 0x26432c85d90126) (w 0x2d401a86610c9a 0x1982013c0450da6 0x1de01a804589de 0x4431186d3016a)) (q (w 0x91c0ee4027804e 0x46403384dd088a 0x1c4044865b0c2a 0xed425b82bf0596) (w 0x24e250874f0212 0x3cc19e83bb06c9 0x1eb204bc1090bb2 0x19fc36f81db06b6))) (q (q (w 0x1fec19e409b8232 0xcfc2778661011a 0x1a5404680308143 0x85c1118661092a) (w 0x11406a408d867e 0x2b6018834e808b 0x24c022887f0679 0xd402240b18bde)) (q (w 0xb5c17240458162 0xcf415683350182 0x185431f815c8163 0x114401d80cf0d62) (w 0xaac3f982eb0552 0x196c32c85d905ca 0x6a43c481b68167 0x141402085410c2a)))) (q (q (q (w 0xad417082e30abe 0x196432e85d90552 0xffc1aa40418132 0xe4c03882470c2a) (w 0xdcc2be806b09ba 0x124239847b06ea 0x1040408351015e 0x88c07882d70166)) (q (w 0x12dc1a084ef0c46 0x198432d864d0162 0x1492020c0990cb2 0xf740d581470136) (w 0x11142b1840280d7 0xdcc26d81110e1e 0x10c3c4839302ba 0x2c425b80410006))) (q (q (w 0x97c25182230bb2 0x198432d84ef0c46 0x842020c0990cb2 0x185412f804105a6) (w 0x1964277862300d6 0x11432d864d0132 0x9c2d086610446 0x15842364041806a)) (q (w 0x2bc0db83130c2a 0xafc01d8361035e 0x30405982ed0456 0x13bc31183350052) (w 0xcf443f82ad0cc2 0x196c02085ef0126 0x26432c80f1008a 0x1b7c03140418bb2)))))) (q (q (q (q (q (w 0x51c1ff80750a4a 0x3f400d40438356 0x185404481f90416 0xdc42a985190086) (w 0xcfc1ab84ef0c46 0x26432c401b8cb6 0x1284020801b0087 0x16d401385a1011a)) (q (w 0x198406d86610d1e 0x125410180ac8037 0x100a00dc33f0036 0x6dc08884890ec6) (w 0xdf412f84a302ba 0x1964428870f0ac6 0x11d404f40458132 0x18c070817c80c7))) (q (q (w 0x7e422f86c5008a 0x196c03586150946 0x196427780db0c46 0xd433080990446) (w 0x16842ec801b0c9a 0x79a00dc041004e 0x18f408e82dd019e 0x128c07380f500ba)) (q (w 0xc2020c0e30022 0x24c3e640318406 0x38c0538031067e 0x6c008862300ee) (w 0x1e4330401b804e 0x176405084ef0e9e 0x1f84383403180ee 0x97c22286150806)))) (q (q (q (w 0x5c41478465048e 0xcc085811102de 0x23c32d805f007a 0x13432c8025022a) (w 0x6c0bc80110132 0x25a022c0310c46 0x98c0978029010e 0xa6012825f0522)) (q (w 0x14436782cd025d 0x3ec1da820d067a 0x3bc0b781250456 0xf40198029051e) (w 0x1764026808f0666 0x45401284a10022 0x188c00d802702f2 0x18200dc0450062))) (q (q (w 0x13434c4025855a 0x10fc234402782f2 0x3cc22c81a3066a 0x6442ff825d04ae) (w 0xb1416580890952 0x9bc05180ae8053 0x188c01482c5018e 0x188c09b85d90036)) (q (w 0xa604484a9106a 0x11cc2da802500dd 0x198c04c8835007e 0x188c00883570036) (w 0x21c16683650006 0x20c12080c4804b 0x10642da80150fe6 0xe41bf82cb094a))))) (q (q (q (q (w 0x188c008801b0cc6 0x1a5c0a44031804a 0x12411f40398b6a 0x5e40268020807f) (w 0x1964271866100e6 0x6c33182550132 0x188c00880290c2a 0xbbc0cc80310cb6)) (q (w 0xfc2be809108e6 0xaa40c74021804a 0x3e4172803b0cb2 0x9c03783350d9e) (w 0x11cc23f80210b6a 0xbbc2be83650122 0x440148615007e 0xc432d80250c46))) (q (q (w 0x14c400b801c8043 0xe412a82850d42 0x3c412181350076 0x23c20e81190cb2) (w 0xa430a801b0cc6 0xc432d86230022 0x760178284802f 0x4440eb87e10edd)) (q (w 0x740bc8115007a 0x10c00881ab07ba 0x196c31180290c2a 0x5c01082bf0062) (w 0x4ac0458658804b 0xb6c00e83db07ba 0x185400d8025009a 0x196c31180110052)))) (q (q (q (w 0x5c01082bf0062 0x6c045812a804b 0xbe00b802105b6 0x3cc1fc811f01a1) (w 0x124017847f0482 0x8401880110bb2 0x16d40418027002e 0x6c331802504aa)) (q (w 0xe431180290c2a 0x6c331802504aa 0x5e31180290c2a 0x90c09a803b0071) (w 0x46400b865901e2 0x9542da8083004e 0x1854018865b004a 0x4400d86630052))) (q (q (w 0xd409540178c46 0x198a00bc01b002e 0x5e00b801b09d2 0x80c1c387fb0f65) (w 0x1ecc1da818a8037 0x80c250801b0ff6 0xe1c0ad401b801a 0x1fec00983b50456)) (q (w 0x3410180150036 0x5e405480328037 0x22010c22b022a 0x1d3a012c2030ff6) (w 0x64006802500f2 0x400c801b0002 0xa6a00dc01709e2 0x12843fd800f076a))))))) (q (q (q (q (q (w 0x400c801b0406 0x961b780188037 0x3404386c306d1 0x128419f80030016) (w 0x5a001c017004a 0x19c2bf400b804a 0x96006844907d2 0x9341288517003d)) (q (w 0xc143d6801d0ad2 0x4241b4857f057e 0x183c08c83dd0942 0x2ec1ff85a4803b) (w 0x7403883150e2a 0x16e42f7833f0232 0x334042401d8d1e 0x186412f80df006e))) (q (q (w 0x199c012866d003a 0x128400880990bde 0x1f2c276800d0016 0x2e00180170036) (w 0x119200ec1250129 0x45414784d7011e 0xc54346401f82f2 0x1542938144804b)) (q (w 0x1a1c03e852f00ae 0xd0c00f80250032 0x3b40b880a9002a 0x16e406186710c8a) (w 0x3407285a50d8a 0x34c2ca8291048e 0xa3c12f8619052a 0xca00fc179022a)))) (q (q (q (w 0x7c012c08f009a 0x4540bc80110006 0x5c27687cb0016 0x45401240038036) (w 0x8200fc7cb02f2 0x8f402f86fd0f7a 0xc0404c804d0216 0x5bc148870b011e)) (q (w 0x5e400e8003003e 0x34005811501ca 0x6c00b87cb0022 0xe00b84e7000a) (w 0x2400780130029 0x406e8018800b 0x13c00140018006 0x2e23981b08013))) (q (q (w 0x14ec006c6cb0be1 0x4e42ca819304fa 0x2c04780230676 0x113c1df82470d02) (w 0xe0c05e857f10ca 0xf2434d805907ae 0x199c001833900ca 0x3e000809909de)) (q (w 0xebc1d280690afd 0xc03284ef001e 0x824292400f8002 0x88c0d68175013a) (w 0x100406484468027 0x342b140158ede 0xb9c15e850a801b 0x14c02d802d0172))))) (q (q (q (q (w 0xafc1ac835b0572 0x12ac009800d002a 0xa9c13684d902c2 0x3c4035860d0946) (w 0x18b431481eb0446 0x2f431286270b96 0x167418b833907ae 0x1a044328247071e)) (q (w 0xefc047844f0016 0xcec04c869b00fe 0x2400c807b0b5a 0x3c001800100ca) (w 0x11a40c180d88013 0x9cc16c81550572 0xcec00480410226 0xefc340808f00f6))) (q (q (w 0x1fc1c78865089e 0xc19c80650d36 0x2600780010132 0xebc00780690f65) (w 0x40328009074a 0x5b40bf40098006 0x2aa005c4490056 0x11c176840d0196)) (q (w 0x2fc3d982ab0d4e 0x13640528181075e 0x2dc0b6800b0602 0x3c2e583390832) (w 0x240368449093e 0x26000800300ca 0x2e1c183a507a9 0x18642dc82550509)))) (q (q (q (w 0x186a006c6790cda 0x3e000861909c6 0x4e0f783b10009 0x2c1eb83af0009) (w 0x2e00181cb0672 0x212402583250009 0x23c08a846b0396 0x5600183390012)) (q (w 0x3433683ff0ccd 0x88c035400d8b4a 0x138c09d86690cde 0xc9427c8419001a) (w 0x640258013000a 0x72c42481630132 0x1c0078015009e 0x4001800b0672))) (q (w 0x2400180d70012 0x90022 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h58 h59 h60 h64 h74 h76 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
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
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1970203 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u76 Z1437 76),(R (R Z2615 u52 52) u59 59),Z4037⟩,⟨(R u76 Z543 76),Z1634,(R u121 Z2937 121),(R u76 Z543 76)⟩,⟨Z926,(R u101 Z1901 101),Z3327,Z926⟩,⟨(R u85 Z1157 85),Z2325,Z3881,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1517,(R u120 (R u100 Z2692 100) 120),Z4069⟩,⟨Z651,(R u101 (R u65 Z1692 65) 101),(R u121 Z3037 121),Z651⟩,⟨Z969,(R u101 Z1995 101),Z3534,Z969⟩,⟨(R u120 Z1221 120),Z2401,Z3952,(R u120 Z1221 120)⟩⟩,⟨⟨(R u76 Z175 76),Z1547,Z2797,Z4092⟩,⟨Z780,Z1785,Z3201,Z780⟩,⟨Z1022,(R u121 (R u106 Z2096 106) 121),Z3635,Z1022⟩,⟨(R (R Z1310 u28 28) u58 58),Z2428,Z3983,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z1587,(R u120 Z2904 120),Z4139⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1857 100),(R Z3262 u128 128),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1076,Z2214,Z3784,Z1076⟩,⟨Z1386,Z2537,Z4006,Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1470,Z2627,Z4048⟩,⟨(R u76 Z548 76),Z1643,(R u121 Z2941 121),(R u76 Z548 76)⟩,⟨Z931,(R u101 Z1932 101),Z3351,Z931⟩,⟨(R u85 Z1168 85),(R u106 Z2362 106),Z3888,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1530,(R u101 (R u85 Z2736 85) 101),Z4073⟩,⟨(R Z670 u69 69),Z1712,(R u121 Z3041 121),(R Z670 u69 69)⟩,⟨Z983,Z2009,Z3568,Z983⟩,⟨Z1235,Z2413,Z3961,Z1235⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1559,(R u120 Z2837 120),Z4101⟩,⟨(R u76 Z810 76),(R u100 Z1798 100),(R Z3207 u128 128),(R u76 Z810 76)⟩,⟨Z1038,(R u121 Z2109 121),Z3665,Z1038⟩,⟨(R Z1335 u74 74),Z2435,Z3987,(R Z1335 u74 74)⟩⟩,⟨⟨(R u65 Z450 65),Z1592,(R (R u120 Z2909 120) u128 128),Z4147⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u100 Z1868 100) u108 108),(R u64 (R u60 Z3271 60) 64),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1103 85),(R Z2220 u108 108),Z3792,(R u85 Z1103 85)⟩,⟨Z1390,(R Z2564 u52 52),Z4015,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1482 85),Z2644,Z4052⟩,⟨(R u76 Z599 76),(R Z1655 u128 128),(R u121 Z2945 121),(R u76 Z599 76)⟩,⟨Z936,(R u101 Z1937 101),Z3508,Z936⟩,⟨Z1194,Z2369,Z3908,Z1194⟩⟩,⟨⟨(R u65 Z117 65),Z1538,Z2753,Z4083⟩,⟨(R Z720 u74 74),(R u100 Z1751 100),(R u121 Z3132 121),(R Z720 u74 74)⟩,⟨Z989,(R u120 Z2047 120),Z3577,Z989⟩,⟨(R u57 Z1251 57),Z2417,Z3968,(R u57 Z1251 57)⟩⟩,⟨⟨Z291,Z1570,(R u120 Z2841 120),Z4126⟩,⟨Z819,Z1808,(R u64 Z3220 64),Z819⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u106 (R Z2167 u74 74) 106) u108 108),Z3724,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1339 u74 74),(R (R Z2482 u108 108) u128 128),Z3992,(R Z1339 u74 74)⟩⟩,⟨⟨Z512,Z1599,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4158⟩,⟨Z898,(R u101 Z1889 101),(R u64 (R u60 Z3283 60) 64),Z898⟩,⟨(R u85 Z1109 85),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3833,(R u85 Z1109 85)⟩,⟨Z1421,Z2580,Z4021,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1506,(R u120 (R u100 Z2679 100) 120),Z4063⟩,⟨(R (R u76 Z616 76) u108 108),(R u37 (R u1 Z1666 1) 37),(R u121 (R u106 Z2980 106) 121),(R (R u76 Z616 76) u108 108)⟩,⟨Z945,(R u37 Z1970 37),Z3517,Z945⟩,⟨(R u120 Z1215 120),(R u106 Z2374 106),Z3941,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1542,(R u120 Z2792 120),Z4087⟩,⟨Z749,(R u106 Z1755 106),(R u121 Z3144 121),Z749⟩,⟨Z1016,(R u120 (R u100 Z2054 100) 120),Z3614,Z1016⟩,⟨(R u121 Z1274 121),Z2424,Z3979,(R u121 Z1274 121)⟩⟩,⟨⟨Z309,Z1582,Z2858,Z4133⟩,⟨Z823,(R u100 Z1847 100),(R Z3258 u128 128),Z823⟩,⟨(R u85 Z1068 85),(R u44 Z2175 44),Z3775,(R u85 Z1068 85)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2487 u108 108) u128 128),Z4000,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z532,Z1606,(R u121 Z2933 121),Z4167⟩,⟨Z922,(R u101 Z1894 101),Z3319,Z922⟩,⟨(R u21 Z1133 21),(R u101 Z2316 101),Z3861,(R u21 Z1133 21)⟩,⟨(R u76 Z1426 76),Z2590,Z4032,(R u76 Z1426 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1442 u124 124),(R (R Z2616 u52 52) u59 59),Z4040⟩,⟨(R u76 Z545 76),Z1635,(R u121 Z2938 121),(R u76 Z545 76)⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),Z3328,Z927⟩,⟨(R u85 Z1158 85),(R u106 Z2356 106),Z3882,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1519,Z2700,Z4070⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1698 65) 101),(R u121 Z3038 121),(R Z666 u69 69)⟩,⟨Z970,(R u101 Z1996 101),Z3545,Z970⟩,⟨(R u120 Z1223 120),Z2409,Z3956,(R u120 Z1223 120)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1550,Z2804,Z4094⟩,⟨Z781,(R Z1787 u36 36),Z3204,Z781⟩,⟨Z1027,(R u121 (R u106 Z2100 106) 121),Z3639,Z1027⟩,⟨(R (R Z1311 u28 28) u58 58),Z2430,Z3984,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z443 65),Z1588,(R (R u120 Z2906 120) u128 128),Z4140⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1860 100),(R u64 (R u60 Z3265 60) 64),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1078 21),(R Z2217 u108 108),Z3786,(R u21 Z1078 21)⟩,⟨Z1387,Z2541,Z4008,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),Z2641,Z4049⟩,⟨Z554,Z1644,(R u121 Z2942 121),Z554⟩,⟨Z932,(R u101 Z1933 101),Z3462,Z932⟩,⟨(R u85 Z1170 85),(R u106 Z2366 106),Z3892,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1533,(R u101 (R u85 Z2742 85) 101),Z4074⟩,⟨Z677,(R (R Z1734 u36 36) u42 42),Z3105,Z677⟩,⟨Z984,(R u100 Z2042 100),Z3570,Z984⟩,⟨(R u57 Z1239 57),Z2414,Z3962,(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 Z183 100),Z1560,(R u120 Z2838 120),Z4102⟩,⟨Z813,(R u100 Z1799 100),(R Z3208 u128 128),Z813⟩,⟨Z1039,(R (R u106 Z2164 106) u108 108),Z3668,Z1039⟩,⟨Z1336,Z2465,Z3988,Z1336⟩⟩,⟨⟨(R Z455 u74 74),Z1595,(R (R u120 Z2910 120) u128 128),Z4149⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u100 Z1869 100) u108 108),(R u64 Z3274 64),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1104 85),(R Z2221 u108 108),Z3817,(R u85 Z1104 85)⟩,⟨Z1391,(R (R Z2565 u52 52) u58 58),Z4016,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1487 85),Z2645,Z4055⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z1657 u128 128),(R u121 Z2977 121),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z941,(R u101 Z1939 101),Z3509,Z941⟩,⟨Z1199,Z2371,Z3909,Z1199⟩⟩,⟨⟨(R u65 Z118 65),Z1539,(R Z2777 u56 56),Z4084⟩,⟨(R Z723 u74 74),(R u106 (R u100 Z1752 100) 106),(R u121 Z3137 121),(R Z723 u74 74)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u100 Z2048 100),Z3578,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u121 Z1265 121),Z2418,Z3971,(R u121 Z1265 121)⟩⟩,⟨⟨Z300,Z1571,(R u120 Z2842 120),Z4128⟩,⟨(R u76 Z820 76),Z1809,(R Z3237 u59 59),(R u76 Z820 76)⟩,⟨(R u85 Z1060 85),(R u106 (R Z2168 u74 74) 106),Z3725,(R u85 Z1060 85)⟩,⟨(R Z1340 u74 74),(R (R Z2484 u108 108) u128 128),Z3997,(R Z1340 u74 74)⟩⟩,⟨⟨Z528,Z1600,(R u121 Z2930 121),Z4159⟩,⟨Z903,(R u101 Z1890 101),(R u64 (R Z3288 u56 56) 64),Z903⟩,⟨(R u85 Z1111 85),(R u101 Z2304 101),Z3835,(R u85 Z1111 85)⟩,⟨Z1422,Z2583,Z4024,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,(R u120 Z2680 120),Z4064⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u37 (R u1 Z1672 1) 37),(R u121 Z2981 121),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z946,(R u101 Z1985 101),Z3521,Z946⟩,⟨(R u120 Z1217 120),Z2379,Z3942,(R u120 Z1217 120)⟩⟩,⟨⟨Z141,Z1544,(R u120 Z2793 120),Z4088⟩,⟨Z760,(R u106 Z1756 106),Z3158,Z760⟩,⟨Z1018,(R u120 Z2057 120),Z3615,Z1018⟩,⟨(R u121 Z1277 121),Z2425,Z3980,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z347 u69 69),Z1583,(R u120 Z2888 120),Z4134⟩,⟨Z830,(R u100 Z1848 100),(R Z3259 u128 128),Z830⟩,⟨(R u85 Z1069 85),(R u44 Z2179 44),Z3776,(R u85 Z1069 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2488,Z4001,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z539 76),(R u64 Z1615 64),(R u121 Z2934 121),(R u76 Z539 76)⟩,⟨Z923,(R u101 Z1895 101),Z3321,Z923⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z3866,(R u21 Z1142 21)⟩,⟨Z1431,Z2591,Z4033,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1447,(R (R Z2618 u52 52) u59 59),Z4041⟩,⟨(R u76 Z546 76),Z1637,(R u121 Z2939 121),(R u76 Z546 76)⟩,⟨Z929,Z1905,Z3339,Z929⟩,⟨(R u85 Z1159 85),Z2358,Z3883,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1527,(R u37 (R u21 Z2710 21) 37),Z4071⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1703 65) 101),(R u121 Z3039 121),(R Z668 u69 69)⟩,⟨Z979,(R u101 Z1998 101),Z3563,Z979⟩,⟨(R u120 Z1226 120),Z2411,Z3959,(R u120 Z1226 120)⟩⟩,⟨⟨(R u100 Z177 100),Z1551,Z2806,Z4099⟩,⟨Z791,(R u100 Z1796 100),(R Z3205 u128 128),Z791⟩,⟨Z1031,(R u121 Z2102 121),Z3641,Z1031⟩,⟨(R (R Z1312 u28 28) u58 58),Z2432,Z3985,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z446 65),Z1589,(R (R u120 Z2907 120) u128 128),Z4143⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1865 100) u108 108),(R u64 Z3268 64),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1080 21),(R Z2218 u108 108),Z3787,(R u21 Z1080 21)⟩,⟨Z1388,(R (R Z2562 u52 52) u58 58),Z4013,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1478 85),Z2642,Z4050⟩,⟨Z558,Z1646,(R u121 Z2943 121),Z558⟩,⟨Z933,(R u101 Z1934 101),Z3465,Z933⟩,⟨Z1182,(R u106 Z2367 106),Z3898,Z1182⟩⟩,⟨⟨(R u65 Z115 65),Z1536,(R u101 (R u85 Z2745 85) 101),Z4077⟩,⟨Z683,(R u106 (R u100 Z1749 100) 106),(R u57 Z3106 57),Z683⟩,⟨Z985,(R u120 (R u100 Z2043 100) 120),Z3572,Z985⟩,⟨(R u57 Z1242 57),Z2415,Z3966,(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1565,(R u120 Z2839 120),Z4124⟩,⟨(R u76 Z815 76),(R u100 Z1800 100),(R Z3210 u128 128),(R u76 Z815 76)⟩,⟨Z1040,(R (R u106 (R Z2165 u74 74) 106) u108 108),Z3718,Z1040⟩,⟨(R Z1337 u74 74),Z2470,Z3990,(R Z1337 u74 74)⟩⟩,⟨⟨Z465,Z1597,(R (R u120 Z2911 120) u128 128),Z4152⟩,⟨Z883,(R (R u100 Z1870 100) u108 108),(R u64 (R u60 Z3276 60) 64),Z883⟩,⟨(R u85 Z1106 85),Z2222,Z3825,(R u85 Z1106 85)⟩,⟨Z1392,(R (R Z2567 u52 52) u58 58),Z4019,Z1392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1496,Z2646,Z4056⟩,⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z1658 u128 128),(R u121 (R u106 Z2978 106) 121),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z943,(R u101 Z1940 101),Z3512,Z943⟩,⟨(R Z1206 u56 56),(R u106 Z2372 106),Z3916,(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z128 65),Z1540,(R u120 Z2790 120),Z4085⟩,⟨Z724,(R u106 (R u100 Z1753 100) 106),(R u121 Z3138 121),Z724⟩,⟨(R (R Z1013 u28 28) u52 52),(R u120 (R u100 Z2049 100) 120),Z3579,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u121 Z1268 121),Z2420,Z3972,(R u121 Z1268 121)⟩⟩,⟨⟨Z305,Z1572,Z2849,Z4131⟩,⟨(R u76 Z821 76),Z1811,Z3256,(R u76 Z821 76)⟩,⟨(R u85 Z1062 85),(R (R u106 (R Z2169 u74 74) 106) u108 108),Z3756,(R u85 Z1062 85)⟩,⟨Z1341,(R Z2485 u128 128),Z3998,Z1341⟩⟩,⟨⟨Z529,Z1603,(R u121 Z2931 121),Z4160⟩,⟨Z920,(R u101 Z1891 101),Z3317,Z920⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3841,(R u21 Z1130 21)⟩,⟨(R u76 Z1423 76),Z2588,Z4025,(R u76 Z1423 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1512,(R u120 (R u100 Z2685 100) 120),Z4065⟩,⟨Z621,(R u37 (R u1 Z1677 1) 37),(R u121 (R u106 Z2982 106) 121),Z621⟩,⟨Z967,(R u101 Z1986 101),Z3524,Z967⟩,⟨(R u120 Z1218 120),Z2382,Z3946,(R u120 Z1218 120)⟩⟩,⟨⟨Z153,Z1545,(R u120 Z2794 120),Z4089⟩,⟨Z777,(R u106 Z1758 106),(R u64 Z3162 64),Z777⟩,⟨Z1019,(R u57 Z2083 57),Z3619,Z1019⟩,⟨Z1282,Z2426,Z3981,Z1282⟩⟩,⟨⟨Z404,Z1584,(R u120 Z2889 120),Z4135⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1854 100),(R Z3260 u128 128),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1073 85),(R Z2196 u59 59),Z3780,(R u85 Z1073 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u57 Z2490 57),Z4002,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z541 76),(R Z1627 u28 28),(R u121 Z2935 121),(R u76 Z541 76)⟩,⟨Z924,(R u101 Z1896 101),Z3322,Z924⟩,⟨(R u21 Z1144 21),(R u101 Z2320 101),Z3868,(R u21 Z1144 21)⟩,⟨(R u76 Z1432 76),Z2593,Z4035,(R u76 Z1432 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1449 21),(R (R Z2619 u52 52) u59 59),Z4045⟩,⟨(R u76 Z547 76),Z1640,(R u121 Z2940 121),(R u76 Z547 76)⟩,⟨Z930,(R u37 Z1911 37),Z3341,Z930⟩,⟨(R u85 Z1166 85),(R u106 Z2361 106),Z3886,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1529,(R u37 (R u21 Z2716 21) 37),Z4072⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1704 65) 101),(R u121 Z3040 121),(R Z669 u69 69)⟩,⟨Z980,(R u101 Z1999 101),Z3564,Z980⟩,⟨Z1229,Z2412,Z3960,Z1229⟩⟩,⟨⟨(R u76 Z181 76),Z1553,(R Z2830 u56 56),Z4100⟩,⟨(R u76 Z809 76),(R u100 Z1797 100),(R Z3206 u128 128),(R u76 Z809 76)⟩,⟨Z1036,(R u121 Z2106 121),Z3642,Z1036⟩,⟨(R (R Z1314 u28 28) u58 58),Z2434,Z3986,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z449 65),Z1591,(R u120 Z2908 120),Z4146⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1866 100) u108 108),(R u64 (R u60 Z3270 60) 64),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1102,(R Z2219 u108 108),Z3789,Z1102⟩,⟨Z1389,(R (R Z2563 u52 52) u58 58),Z4014,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1481 85),Z2643,Z4051⟩,⟨Z564,(R Z1654 u128 128),(R u121 Z2944 121),Z564⟩,⟨Z934,(R u101 Z1936 101),Z3467,Z934⟩,⟨Z1188,(R u106 Z2368 106),Z3903,Z1188⟩⟩,⟨⟨(R u65 Z116 65),Z1537,(R u101 (R u85 Z2746 85) 101),Z4078⟩,⟨(R Z719 u74 74),(R u100 Z1750 100),(R u57 Z3124 57),(R Z719 u74 74)⟩,⟨Z988,(R u120 Z2045 120),Z3574,Z988⟩,⟨(R u57 Z1245 57),Z2416,Z3967,(R u57 Z1245 57)⟩⟩,⟨⟨Z261,Z1566,(R u120 Z2840 120),Z4125⟩,⟨(R u76 Z816 76),(R u100 Z1801 100),Z3211,(R u76 Z816 76)⟩,⟨Z1041,(R (R u106 (R Z2166 u74 74) 106) u108 108),Z3721,Z1041⟩,⟨(R Z1338 u74 74),Z2476,Z3991,(R Z1338 u74 74)⟩⟩,⟨⟨Z476,Z1598,(R u57 Z2927 57),Z4153⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R u64 (R u60 Z3277 60) 64),Z894⟩,⟨(R u85 Z1107 85),(R u60 (R u44 Z2229 44) 60),Z3830,(R u85 Z1107 85)⟩,⟨Z1393,Z2579,Z4020,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1500,(R u120 Z2674 120),Z4060⟩,⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z1659,(R u121 Z2979 121),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z944,Z1958,Z3515,Z944⟩,⟨Z1213,(R u106 Z2373 106),Z3917,Z1213⟩⟩,⟨⟨(R u65 Z129 65),Z1541,(R u120 Z2791 120),Z4086⟩,⟨Z747,(R u100 Z1754 100),(R u121 Z3143 121),Z747⟩,⟨(R (R Z1014 u28 28) u52 52),(R u120 Z2051 120),Z3589,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u121 Z1271 121),Z2421,Z3976,(R u121 Z1271 121)⟩⟩,⟨⟨Z308,Z1580,Z2850,Z4132⟩,⟨(R u76 Z822 76),Z1817,Z3257,(R u76 Z822 76)⟩,⟨(R u85 Z1066 85),Z2170,Z3763,(R u85 Z1066 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2486 u108 108) u128 128),Z3999,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z531,Z1605,(R u121 Z2932 121),Z4161⟩,⟨Z921,(R u101 Z1892 101),Z3318,Z921⟩,⟨(R u21 Z1131 21),(R u101 Z2313 101),Z3854,(R u21 Z1131 21)⟩,⟨Z1425,Z2589,Z4029,Z1425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1513,(R u120 Z2686 120),Z4066⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),(R u121 Z3036 121),Z622⟩,⟨Z968,(R u101 Z1987 101),Z3525,Z968⟩,⟨Z1219,Z2389,Z3948,Z1219⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1546,(R u120 Z2795 120),Z4090⟩,⟨Z779,Z1765,(R u64 Z3173 64),Z779⟩,⟨Z1021,(R u121 (R u106 Z2093 106) 121),Z3620,Z1021⟩,⟨Z1288,Z2427,Z3982,Z1288⟩⟩,⟨⟨Z405,Z1586,(R u120 Z2892 120),Z4136⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1856 100),(R Z3261 u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2209,Z3783,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1384,(R u121 Z2516 121),Z4004,Z1384⟩⟩,⟨⟨(R u76 Z542 76),Z1633,(R u121 Z2936 121),(R u76 Z542 76)⟩,⟨Z925,(R u101 Z1898 101),Z3325,Z925⟩,⟨(R u85 Z1156 85),(R u101 Z2322 101),Z3875,(R u85 Z1156 85)⟩,⟨(R u76 Z1434 76),Z2594,Z4036,(R u76 Z1434 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
