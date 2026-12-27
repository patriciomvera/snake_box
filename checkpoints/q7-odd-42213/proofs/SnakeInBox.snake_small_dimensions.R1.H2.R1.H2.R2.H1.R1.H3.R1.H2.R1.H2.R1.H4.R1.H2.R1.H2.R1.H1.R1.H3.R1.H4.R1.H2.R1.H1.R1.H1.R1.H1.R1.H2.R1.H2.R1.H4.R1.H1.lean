import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2695793 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15772057652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 7584096337) (lf 210014103650366)) (node (node (lf 112711552966797) (lf 125359358771296) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833321) (lf 1008927827197264028) (lf 3375433)) (node (lf 47832446984199) (lf 103916399665309) (lf 8121032807) (lf 10939924496)) (node (lf 2080579601) (lf 125357547602052) (lf 132507192107185) (lf 117658348077086))) (node (node (node (lf 9463472261) (lf 138550679928886) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 1531274456545656852) (lf 3162371)) (node (node (lf 114910844559503) (lf 136354877866086) (lf 114910844559503) (lf 114910844559503)) (lf 12282388627) (lf 123710025162911) (lf 3424599)) (node (lf 118209782145159) (lf 35738356211759) (lf 136904835915945) (lf 85772107743256)) (node (lf 10625756948515482959888) (lf 5436383241) (lf 2056371) (lf 12886237248))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 16711868569) (lf 3473689)) (node (lf 7748434236364146507923) (lf 170427993604118) (lf 1876069) (lf 3457383)) (node (lf 102815008776339) (lf 864796144299262110) (lf 1941613) (lf 15771828248)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 16712130775) (lf 1925283))) (node (node (node (lf 2751668233) (lf 15033172052) (lf 2751668233) (lf 2751668233)) (lf 8781505959783715618958) (lf 1810525) (lf 3359031)) (node (lf 99516339626131) (lf 16845873339) (lf 128108608413863) (lf 3473785)) (node (lf 1302559) (lf 1597507) (lf 7584211047) (lf 125354795368476)) (node (lf 56627600613383) (lf 6376005711) (lf 1711436585126035516) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 132506252353743) (lf 141304224751809)) (node (node (lf 96216999387271) (lf 131956428636256) (lf 96216999387271) (lf 96216999387271)) (lf 106114751733905) (lf 53332690034775) (lf 3490121)) (node (lf 87421443301511) (lf 106115557138589) (lf 62129454227497) (lf 105562780467216)) (node (lf 6509813777) (lf 6912925767) (lf 9445818464107210014928) (lf 10604077086))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 188022797295638) (lf 3293443)) (node (node (lf 936845489248256140) (lf 16643981419) (lf 936845489248256140) (lf 936845489248256140)) (lf 103915996995749) (lf 1008928926708973774) (lf 3391835)) (node (lf 1677910037) (lf 4228341815) (lf 136905372803241) (lf 92369177608216)) (node (lf 1351843) (lf 1477237857751449608) (lf 1126035161941164210) (lf 688163))) (node (node (node (lf 11208351879) (lf 15302418532) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 136354475983000) (lf 3277083)) (node (lf 46731190509587) (lf 105015642742935) (lf 1062977070778040484) (lf 3285391)) (node (lf 1286173) (lf 4362592305) (lf 132507057823949) (lf 86871887822876)) (node (lf 99517413499013) (lf 7315628109) (lf 16577650871) (lf 16644333688))) (node (node (node (lf 84122371432581) (lf 1925204) (lf 84122371432581) (lf 84122371432581)) (lf 35737416572945) (lf 68725987057749) (lf 3506487)) (node (lf 99516339626117) (lf 16845856923) (lf 9076870068535266394278) (lf 3391869)) (node (lf 122606218076303) (lf 1630403) (lf 132507192058031) (lf 131951865233436)) (node (lf 127005338443943) (lf 14966989007) (lf 139105067180221) (lf 136350717116456)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 132506252353681) (lf 141303956250849)) (node (node (lf 113811198713999) (lf 15301697636) (lf 113811198713999) (lf 113811198713999)) (lf 7084346957107568115856) (lf 53332690001951) (lf 3260747)) (node (lf 118207768879239) (lf 139101174472861) (lf 66528037642281) (lf 117657408552976)) (node (lf 6509797401) (lf 127008023109831) (lf 9445818464106941382832) (lf 138549069316126))) (node (node (node (lf 13221666949) (lf 12885778496) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 14430134471) (lf 3482023)) (node (node (lf 1234000593027235859) (lf 136355548954736) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103366241173652) (lf 15101321437) (lf 3375457)) (node (lf 10268876937) (lf 106115691405471) (lf 1117024664621449384) (lf 10201096216)) (node (lf 1351717) (lf 1679555) (lf 991285) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 6376104027) (lf 3375401)) (node (lf 29138736029701) (lf 1107989974220161174) (lf 1892455) (lf 3457393)) (node (lf 86322065875085) (lf 141300197744829) (lf 139104127590605) (lf 98966515908636)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 16712130793) (lf 100066832859176))) (node (node (node (lf 684626317392527492) (lf 123159664394326) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751783081) (lf 105181121531399715726917660) (lf 3309885)) (node (lf 30238247673875) (lf 35738222026781) (lf 9076870067985174806694) (lf 3408255)) (node (lf 999903581552459926) (lf 5704884293) (lf 1080995317913600174) (lf 10940039198)) (node (lf 127005875364007) (lf 13893165199) (lf 1153060609606910172) (lf 12080144436)))) (node (node (node (node (lf 1409359877) (lf 12214689846) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 14430134419) (lf 1157563659344281824)) (node (node (lf 927837190414786694) (lf 138553766936676) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282405043) (lf 6376054863) (lf 3375445)) (node (lf 118209782145171) (lf 139100905906333) (lf 136904835916005) (lf 15771762704)) (node (lf 4362280977) (lf 1035945575865442498) (lf 2023635) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 138551351017536) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 14430036119) (lf 3490067)) (node (lf 14161191059) (lf 1499191) (lf 17248821469) (lf 3514795)) (node (lf 87421711769747) (lf 105015911309471) (lf 1941739) (lf 123155503644696)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 827477) (lf 15435874339))) (node (node (node (lf 1677795333) (lf 16644595832) (lf 1677795333) (lf 1677795333)) (lf 16040452263) (lf 14967070931) (lf 3522857)) (node (lf 46732801122309) (lf 4094124059) (lf 1612349146718330918) (lf 3252619)) (node (lf 990878240020267148) (lf 1153027620231151792) (lf 8855504637150434525356) (lf 13087506460)) (node (lf 30239724216359) (lf 15906611405) (lf 16980598971) (lf 11274977320))) (node (node (node (lf 95118293082253) (lf 15772336214) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 139103322218701) (lf 3547567)) (node (lf 47830433718279) (lf 95509714830349899516968988) (lf 57731273498665) (lf 3539327)) (node (lf 2080612377) (lf 97926681115943859833552900) (lf 13577312605488510992432) (lf 105563719991326)) (node (lf 8486322024707362447522) (lf 1712209) (lf 1153060608667254972) (lf 123157382692916))))) (node (node (node (node (node (lf 1106053) (lf 131953475846196) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 6510223377) (lf 210014103650366)) (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 1135030266232520860) (lf 3408201)) (node (lf 87421443301523) (lf 139100906021045) (lf 66527500754985) (lf 92368640737296)) (node (lf 4362330137) (lf 1630279) (lf 141303419363537) (lf 123155906297886))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 1761367) (lf 3187075)) (node (node (lf 792713258540826760) (lf 138553901154406) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550824083) (lf 123710025097375) (lf 3473751)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 136905372803301) (lf 86871619387416)) (node (lf 1335331) (lf 1477237857751449668) (lf 1859795) (lf 1597475))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 16711950489) (lf 3490073)) (node (lf 1220629) (lf 1396149973036613654) (lf 130307497681061) (lf 3506535)) (node (lf 120409073901723) (lf 864796144030826654) (lf 68727060930661) (lf 131951596797976)) (node (lf 99517145063557) (lf 5436448837) (lf 16712130743) (lf 16107044899))) (node (node (node (lf 84122371432583) (lf 15301640276) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 53332555817045) (lf 3408183)) (node (lf 86321931657349) (lf 12819325083) (lf 127008828350631) (lf 3506553)) (node (lf 87421577519247) (lf 565315) (lf 62129856897071) (lf 126454307012636)) (node (lf 56628540137479) (lf 5302181903) (lf 141304224768237) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 123709085573265) (lf 141304224686305)) (node (node (lf 113809185431687) (lf 136354475212896) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607913) (lf 6510338139) (lf 3539273)) (node (lf 100615985504407) (lf 139101174472885) (lf 8121032805) (lf 9664225296)) (node (lf 6510092319) (lf 5839052807) (lf 9445818464107210014896) (lf 15771877406))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 188022327394326) (lf 3326211)) (node (node (lf 936845489248256136) (lf 16644923512) (lf 936845489248256136) (lf 936845489248256136)) (lf 99517816152213) (lf 1008928926708908190) (lf 3440987)) (node (lf 1261021641035644936) (lf 4228309039) (lf 1117024664621465828) (lf 98966247473176)) (node (lf 1368227) (lf 1477237857751433224) (lf 1024121) (lf 1335380))) (node (node (node (lf 13355835527) (lf 15435874371) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 16644751512) (lf 3244321)) (node (lf 46732801122323) (lf 135802505322663) (lf 1044961022799544484) (lf 3375473)) (node (lf 4093878299) (lf 4362575921) (lf 132507057823917) (lf 10469269532)) (node (lf 125906229502117) (lf 14027432133) (lf 2039929) (lf 16912449571))) (node (node (node (lf 92918464454789) (lf 16107044948) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446953) (lf 53332555767837) (lf 3522871)) (node (lf 702645114753925252) (lf 9224227824150620029082) (lf 8781695141208057757862) (lf 3416479)) (node (lf 105014031999119) (lf 1728707) (lf 132507191861423) (lf 136349911810076)) (node (lf 100616656707719) (lf 16040730831) (lf 141304224653501) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 1080987069898670284) (lf 141303956250817)) (node (node (lf 96217938911367) (lf 15772450916) (lf 96217938911367) (lf 96217938911367)) (lf 8855301943827497320616) (lf 6510338127) (lf 3293515)) (node (lf 118209782161559) (lf 103915996946589) (lf 7584161833) (lf 123154966773776)) (node (lf 4362313745) (lf 118211393151111) (lf 9445818463007429755056) (lf 11274616867))) (node (node (node (lf 13221798021) (lf 15772155968) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 14430134423) (lf 3514795)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (lf 99517749035156) (lf 15101321425) (lf 3408225)) (node (lf 84122707067016) (lf 106115691372719) (lf 1925227) (lf 13087473688)) (node (lf 29140078370853) (lf 1794253) (lf 1024101) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 1558297154291458074) (lf 3424553)) (node (lf 46730922074117) (lf 1107986125593821334) (lf 61029942616103) (lf 3482023)) (node (lf 103914386137229) (lf 141300197744817) (lf 139104127590573) (lf 100066027552796)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 17249018089) (lf 105564391079976))) (node (node (node (lf 756688309476966532) (lf 125358687682646) (lf 756688309476966532) (lf 756688309476966532)) (lf 97318524493969) (lf 139103322218715) (lf 3375425)) (node (lf 47830433718291) (lf 35738221977645) (lf 1908841) (lf 3441023)) (node (lf 999903581552459918) (lf 6778626117) (lf 1076488969238724782) (lf 92369580261406)) (node (lf 127005338427527) (lf 16040845519) (lf 1153060609606910140) (lf 13087703092)))) (node (node (node (node (lf 2483200005) (lf 15772074038) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 14698569875) (lf 1157563659344281792)) (node (node (lf 927837191354310790) (lf 15435915366) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550840499) (lf 6376054815) (lf 3391829)) (node (lf 100615985488007) (lf 7084401006900703232156) (lf 128108608659625) (lf 131951059927056)) (node (lf 6509764625) (lf 963883583311200390) (lf 2023603) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 688195) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 9076798001593970114710) (lf 3178773)) (node (lf 14161207443) (lf 34638307581975) (lf 17248821457) (lf 3359079)) (node (lf 102815008792731) (lf 105015642808479) (lf 1958123) (lf 125354526933016)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 827445) (lf 15436374118))) (node (node (node (lf 2751537157) (lf 16912449603) (lf 2751537157) (lf 2751537157)) (lf 12819226767) (lf 14967070875) (lf 3244331)) (node (lf 83417800140907063963435012) (lf 1414164371881811994) (lf 1612345848116068390) (lf 3375481)) (node (lf 990895282651873428) (lf 140750441922748) (lf 9298240007368015970476) (lf 10469670940)) (node (lf 56628003282983) (lf 14832738445) (lf 16846119099) (lf 117659019165736))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 123709890863261) (lf 3178821)) (node (lf 47832447000599) (lf 106115557187765) (lf 66528037642343) (lf 83572547584016)) (node (lf 2080612369) (lf 125907840311429) (lf 13577312605488242360368) (lf 10603749406)) (node (lf 8486285992611741450374) (lf 6510223439) (lf 25636487262) (lf 125356405981236))))) (node (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 7583965201) (lf 141304224751857)) (node (node (lf 918828892453707908) (lf 15033262176) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607917) (lf 1135030266232406172) (lf 3424585)) (node (lf 100615582834835) (lf 139100906021021) (lf 7047274537) (lf 98965710602256)) (node (lf 6509813785) (lf 5839118407) (lf 141303419347121) (lf 125354929586206))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 52232641372183) (lf 3227907)) (node (node (lf 936828446616682632) (lf 16107044971) (lf 936828446616682632) (lf 936828446616682632)) (lf 6863008549520194945170) (lf 122610245099679) (lf 3490135)) (node (lf 7895918115861830975622) (lf 4362592311) (lf 132506789388457) (lf 10200834072)) (node (lf 303139) (lf 1477224662940811272) (lf 1859763) (lf 1335363))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 16644833494) (lf 3522841)) (node (lf 29138736029715) (lf 1396149973036613654) (lf 130307766132901) (lf 3539303)) (node (lf 981886983818403986) (lf 860289795624386718) (lf 110016824868412175078228012) (lf 136349643374616)) (node (lf 125906229469349) (lf 6241787981) (lf 16577781975) (lf 16107462768))) (node (node (node (lf 92918464454791) (lf 15435874388) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 51133398294557) (lf 3424567)) (node (lf 99516339658901) (lf 16845889723) (lf 131407143297191) (lf 3539321)) (node (lf 105014032031895) (lf 581699) (lf 7584211023) (lf 10469859356)) (node (lf 100617059377319) (lf 100949364644900102929432590) (lf 141304224768189) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 132506252353741) (lf 141304224686273)) (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 53332690001999) (lf 3162443)) (node (lf 118208171548823) (lf 106115557073053) (lf 7047258153) (lf 13087408144)) (node (lf 1946361873) (lf 6912794631) (lf 8892402629997261095088) (lf 131951999451166))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 936845489248239752) (lf 16912449643) (lf 936845489248239752) (lf 936845489248239752)) (lf 103915996881045) (lf 1843297) (lf 3277149)) (node (lf 10268893333) (lf 4228309023) (lf 1080992019110461608) (lf 100065759117336)) (node (lf 1466531) (lf 12175328519692063703106) (lf 991333) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 15436636262) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 16644833432) (lf 3227941)) (node (lf 29139004497941) (lf 855784546461073558) (lf 1062975421309026468) (lf 3408241)) (node (lf 4093878293) (lf 1441187619047702576) (lf 139104396091597) (lf 10940022812)) (node (lf 125905692565637) (lf 14832771277) (lf 25233924200) (lf 16912769148))) (node (node (node (lf 92919001325701) (lf 16643981396) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 68725987057693) (lf 3391803)) (node (lf 810733704834072708) (lf 1548349) (lf 9076843046387410583718) (lf 3359103)) (node (lf 855771350710796430) (lf 1859779) (lf 131407143362735) (lf 138548935098396)) (node (lf 127005875314855) (lf 14966972615) (lf 141304224522429) (lf 100067638165556)))) (node (node (node (node (lf 873787397950718084) (lf 125356540198966) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 1080978823360118928) (lf 141303956119745)) (node (node (lf 113810124955783) (lf 131956697071716) (lf 113810124955783) (lf 113810124955783)) (lf 8855234388183685070992) (lf 6510338079) (lf 3342667)) (node (lf 100615985488019) (lf 139100905971885) (lf 8121032745) (lf 125353990062096)) (node (lf 6509797393) (lf 127007486173319) (lf 2056439) (lf 11275624488))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 14967038151) (lf 3547567)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 17248821471) (lf 3440993)) (node (lf 10404368998033204142098) (lf 106115691372703) (lf 893035) (lf 10201235480)) (node (lf 29139809902597) (lf 1925325) (lf 1024085) (lf 15301640227))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 14967087323) (lf 3457321)) (node (lf 46732801155093) (lf 1107989974220062870) (lf 61029808136231) (lf 3506545)) (node (lf 121506572181645) (lf 141300197728433) (lf 130307497500845) (lf 105563585773596)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 140754200477928) (lf 11274838056))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849705) (lf 123709890977949) (lf 3440961)) (node (lf 30238650343447) (lf 35738221912093) (lf 62129454243941) (lf 3473791)) (node (lf 999903581552427150) (lf 6778691653) (lf 1974385) (lf 98966650126366)) (node (lf 127005875298439) (lf 16040714383) (lf 1153060609606779068) (lf 12080283700)))) (node (node (node (node (lf 4630683653) (lf 131953610063926) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 981902380672499858) (lf 1157563658807279808)) (node (node (lf 1187857) (lf 15772467302) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 123710025195679) (lf 3473749)) (node (lf 118208171532423) (lf 9298023808194401632412) (lf 136905372803303) (lf 136349106503696)) (node (lf 6510092313) (lf 4765294601) (lf 2056419) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 1597524) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 16711950551) (lf 3375385)) (node (lf 12013756563) (lf 170428463505446) (lf 1153045214564942032) (lf 3408231)) (node (lf 120407194837147) (lf 864796144299327662) (lf 1925347) (lf 126454038577176)) (node (lf 99517413531813) (lf 1794243) (lf 696373) (lf 1925155))) (node (node (node (lf 1677860873) (lf 16913031292) (lf 1677860873) (lf 1677860873)) (lf 16040583343) (lf 14698569883) (lf 3260715)) (node (lf 86321931657363) (lf 12819341499) (lf 13208364209916567142438) (lf 3424633)) (node (lf 990895282651873420) (lf 140750441922736) (lf 9298226494919463764140) (lf 117658213859356)) (node (lf 30239321546759) (lf 15906480269) (lf 1135045110511911098) (lf 123156577386536))) (node (node (node (lf 95118293049477) (lf 136353804124246) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 139103322218653) (lf 3227973)) (node (lf 47832446984211) (lf 106115557187741) (lf 7584161895) (lf 85771570872336)) (node (lf 4362330141) (lf 125358017388738) (lf 13577312604388730732592) (lf 13087522846)) (node (lf 8486322024707295297670) (lf 7583965263) (lf 25636487230) (lf 126455917625396))))) (node (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 62128917192721) (lf 141304224751841)) (node (node (lf 87420906365063) (lf 15772418144) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 1826911) (lf 3457353)) (node (lf 118207768879251) (lf 106115557138605) (lf 7584161893) (lf 100065222246416)) (node (lf 4362330129) (lf 6912860231) (lf 141303419314353) (lf 126454441230366))) (node (node (node (lf 13221568645) (lf 12885590080) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 188022797295686) (lf 3252619)) (node (node (lf 7674638247921714299016) (lf 16108052592) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 122609976598687) (lf 3539287)) (node (lf 1253401) (lf 4362592287) (lf 136904835899561) (lf 10939990040)) (node (lf 319523) (lf 1477237857080344584) (lf 1728691) (lf 1597603))) (node (node (node (lf 10134610055) (lf 15301640259) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 15034138776) (lf 3244315)) (node (lf 46730922074131) (lf 100617327796375) (lf 1062977070778040516) (lf 3309933)) (node (lf 981886983952621714) (lf 1581121) (lf 139104396091621) (lf 138548666662936)) (node (lf 125905424130181) (lf 7315529805) (lf 16577781943) (lf 16643981347))) (node (node (node (lf 92919001325703) (lf 876628) (lf 92919001325703) (lf 92919001325703)) (lf 62125695672361) (lf 53332555767885) (lf 3473719)) (node (lf 99516071190661) (lf 12550824091) (lf 9076870068535266394310) (lf 3187075)) (node (lf 105014032031887) (lf 1614019) (lf 132507192058063) (lf 15771861020)) (node (lf 96218610196615) (lf 14027448519) (lf 139105067180253) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 12214501430) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 123709085556881) (lf 141304224555201)) (node (node (lf 113810124972175) (lf 126459138850916) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607889) (lf 6510338135) (lf 3244363)) (node (lf 100615582834823) (lf 139101174472877) (lf 8121098345) (lf 9664364560)) (node (lf 4362313753) (lf 56630687883271) (lf 9445818464107209818288) (lf 136350046027806))) (node (node (node (lf 11074183301) (lf 126456722931776) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 14967038163) (lf 3449251)) (node (node (lf 1543675923) (lf 16913358972) (lf 1543675923) (lf 1543675923)) (lf 103366241173668) (lf 1585320401457348688) (lf 3318163)) (node (lf 10268893321) (lf 106115691405495) (lf 1117024664621465768) (lf 105563317338136)) (node (lf 1859747) (lf 1695949) (lf 991317) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 1794139) (lf 3309861)) (node (lf 46731190542357) (lf 1107989974220161190) (lf 1062977070777794724) (lf 3441009)) (node (lf 6241624093) (lf 106115691421873) (lf 139104396091565) (lf 92369446043676)) (node (lf 125906229436549) (lf 15906513101) (lf 17249018103) (lf 98967321215016))) (node (node (node (lf 92919001391241) (lf 16912449620) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446929) (lf 51132995575837) (lf 3277117)) (node (lf 1237015) (lf 35738222026805) (lf 9076870068535266164902) (lf 3383707)) (node (lf 999886538786652302) (lf 1613893) (lf 1080995317913796782) (lf 10603487262)) (node (lf 127004935774343) (lf 16040714439) (lf 139104127525053) (lf 105565196386356)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 14698602707) (lf 141303419248833)) (node (node (lf 113811198828687) (lf 136354743648356) (lf 113811198828687) (lf 113811198828687)) (lf 8855301943827497320592) (lf 6376087639) (lf 3359055)) (node (lf 118208171532435) (lf 139100905971869) (lf 132506789404901) (lf 126453501706256)) (node (lf 6510092317) (lf 127008023044231) (lf 2023651) (lf 12080021539))) (node (node (node (lf 1543577607) (lf 136352327729216) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 16577716439) (lf 3383707)) (node (lf 12013707411) (lf 103366241058964) (lf 15101305041) (lf 3490145)) (node (lf 10404369013426501156891) (lf 106115691307167) (lf 909419) (lf 117657945423896)) (node (lf 55528894308389) (lf 1695939) (lf 1024053) (lf 15302156388))) (node (node (node (lf 2751537159) (lf 16643981379) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 14832853147) (lf 3506473)) (node (lf 46732801187861) (lf 9076653868811560468630) (lf 1612349146718330950) (lf 3539313)) (node (lf 846763051944411276) (lf 106115624304816) (lf 139104127393965) (lf 10469531676)) (node (lf 1368103) (lf 13758931085) (lf 16980599003) (lf 13087604776))) (node (node (node (lf 95117487743109) (lf 14362173526) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783057) (lf 139103053766813) (lf 3522881)) (node (lf 47830836387863) (lf 95509714816837451367415836) (lf 7047274597) (lf 3506559)) (node (lf 8191210140077751713934) (lf 5704818693) (lf 13577312605488510992464) (lf 100066161770526)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 1139548160517701820) (lf 117659824472116)))) (node (node (node (node (lf 4630814725) (lf 136351656640566) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 6241820741) (lf 1157561459784024256)) (node (node (lf 97316511015049) (lf 131956831289446) (lf 97316511015049) (lf 97316511015049)) (lf 12550856883) (lf 123710025162959) (lf 3359063)) (node (lf 118209782210711) (lf 1564735) (lf 132506789404841) (lf 138548129792016)) (node (lf 6510092305) (lf 5436399625) (lf 2056403) (lf 12885426211))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 15101255833) (lf 3424537)) (node (lf 14161240211) (lf 170428463505430) (lf 15504023779) (lf 3424615)) (node (lf 120407060603027) (lf 864796144299327646) (lf 2056427) (lf 10201423896)) (node (lf 95119098552453) (lf 1925339) (lf 16712130791) (lf 1335403))) (node (node (node (lf 2751602697) (lf 14362001492) (lf 2751602697) (lf 2751602697)) (lf 16040452239) (lf 9224371956933029675162) (lf 3309867)) (node (lf 99516071190675) (lf 12685107355) (lf 131407277777063) (lf 3449251)) (node (lf 990895282651824268) (lf 140750441906352) (lf 1957999) (lf 123155772080156)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 2072701) (lf 125355600674856))) (node (node (node (lf 112711552835717) (lf 138552827412566) (lf 112711552835717) (lf 112711552835717)) (lf 97318390276241) (lf 139103053652125) (lf 3342661)) (node (lf 47832447049751) (lf 139101174472891) (lf 62129454243881) (lf 86871082516496)) (node (lf 6509813789) (lf 112163408068740) (lf 141303419363565) (lf 10603888670)) (node (lf 1384489) (lf 7583965261) (lf 25636356158) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5245bc389084d 0xada166c2cd0b36 0xb5607481c90626 0xada45cc29905a1) (w 0x17fa45dc0e90386 0x13c1fb48bd865a 0x94c0a384a302ea 0xac245fc225049e)) (q (w 0x1bbc34f48c18612 0x136a462c6811187 0x18c635186310d82 0xe2428281df085a) (w 0x23263778660918f 0x22f2465c2bf0c7a 0x1bac37448cd892a 0x166c2d284e88dd3))) (q (q (w 0x23462b085fc919f 0x5640af82df028d 0x234e461863c85bf 0x1a8431786f30bfd) (w 0x128c24e83c091ab 0x236607f82be91af 0x236e06f80e70029 0x5246ec6ef0dd9)) (q (w 0x1d446fc1030212 0x238e07f842a91c3 0x126c472c8d50851 0x151c3fd48e781fe) (w 0x218a474c803100e 0x23ae435886f0a8e 0x23b630486071055 0x23b444686151071)))) (q (q (q (w 0x23c62ca85f091df 0xcc619883370459 0x108434f86ef0d31 0x1bbc3584699884e) (w 0x1bb42ff48f38dda 0x23de33988f58c6e 0x1a8a47cc4fb0af5 0x180a47dc6c10da6)) (q (w 0x23f635f862f0de6 0x20b247fc6eb0d35 0x24063e988370a4e 0x1bda481c6b90d6d) (w 0x224c11649058c66 0x241e0d481bd038a 0x14a484c3250bfd 0x1bbc339490b83de))) (q (q (w 0x243e2cd82b0921b 0xd7a488c27d0459 0xf742fb49138516 0x245e33082bc922b) (w 0x1aec48cc6ef0d95 0x24762a385f89237 0x1a4a48fc5a10be5 0x8641d6865f0d5e)) (q (w 0x248e0f582d29243 0x109a492c29d0561 0xc2c2fa43e387c6 0x24a60f58052924f) (w 0x8b2495c3170be9 0x3943fa492d8bb2 0x1584300492f8eb6 0x24ce11b822c9263))))) (q (q (q (q (w 0x1ade35b89051211 0x21663e488590029 0x241623f854d0bf1 0x24d60f685c709dd) (w 0xb3249bc3170561 0xa6449b493983ca 0x243648686ec926f 0x84a49dc28b042d)) (q (w 0x1b7249ec1a90356 0x1bbc35d46dd8dbe 0x25062a38588927f 0x250e2cc85a705a5) (w 0xf024a2c5d708bd 0x197c10c494788ee 0x246648c86ec8cbf 0x7bc10a49498bfa))) (q (q (w 0x253623e892a9297 0x4fe20d813f08bd 0x158431b86bb09ad 0x9f40de82168837) (w 0x18dc34f8428929f 0x1dc43be801492a3 0x43408881070efb 0x210446f878092a7)) (q (w 0xb4a46fc9530f5e 0x6b43ce89538b92 0xc441af49558356 0x25662ae858c92af) (w 0x245a4adc5b70e8d 0xc9415e49178c6e 0x257e31b866112bb 0x258612a824d06ad)))) (q (q (q (w 0x12a24b1c3d50ab5 0x5d40b683ed08b6 0x176e2ed85a892cb 0x1a7c4b3c48f084d) (w 0x62c39149698c6e 0x256e4ad872a92d7 0x19a431986a5084d 0x25b6192848f057a)) (q (w 0x1bcc4b7c6df0d41 0x1a124b9c42712e3 0x25de35a89758dbe 0x1bcc332c6df0cc9) (w 0x25ee2ff82bd12f3 0x156a4bec05f0df5 0x25fe26384cb0486 0x156c11e8243042d))) (q (q (w 0x260e18a822c9303 0x1b3c329c6df0ca5 0x6c42be8201130b 0x261e26384cb0a82) (w 0xac44c1c3031305 0x18bc35084269313 0xb4417285dc9317 0xaca4c6c2a10b52)) (q (w 0x1bac341498f8532 0x16d43a3469b8d36 0x264e21184469323 0x16e439d4995895a) (w 0x266602a80aa932f 0x266e09e847708bd 0x65c0c587210e46 0xda41e084170bae)))))) (q (q (q (q (q (w 0x265439b83910e82 0x131a4cec6090e5e 0xdbc1ba873b0aa2 0x26862a884c8933f) (w 0xa8c4d1c5d90b51 0x70400a822d0547 0x154426384c906f6 0x16fc1b481e9132e)) (q (w 0x1cd43a080510356 0x2924d2c4e109c6 0x15437d872100f6 0x195c102819f032e) (w 0x9ac1d186890c66 0x10c44d287290a26 0x75c1c1899d133e 0x1cdc39a84e309c2))) (q (q (w 0x1004304872f132a 0x265a4cec6050e86 0x104c1e583cf098e 0x1384256899d133f) (w 0x1cdc1c8873509c6 0x8b24cec605132a 0x267a182c3050632 0x11fc4a3499f895a)) (q (w 0x155c01883de928f 0x2d41e0822d002a 0x57c0ae813d0276 0x4fa1efc947060a) (w 0x1d41e080150bae 0xf7e4a383df00f6 0x1c824d2c1970e5d 0x26c4cf89a507be)))) (q (q (q (w 0xda44ce82570132 0x138c27080510356 0x1cdc1c887350e82 0x26763028609132a) (w 0x8b400a802f0491 0x57c0ae85d9016a 0xf3c1e880a10bee 0x26c18283df0826)) (q (w 0x251c0d582570132 0x28647985fe8137 0x5d40b782e30679 0xf7e316862a816b) (w 0x258a315c29d0181 0x85c265823d0b0a 0x8b22c2c1c50992 0xacc1588339047e))) (q (q (w 0x16a2316c2991172 0xd1c30e4947853e 0x10e40ba4963895a 0x1bdc48184ae933f) (w 0x269e4668495134b 0x267639a899d1321 0x19a4352c6b90d49 0x249607089249353)) (q (w 0x17fa4d5c8bb002a 0x8024d6c2d1063e 0x8b2284c509036e 0x3a449b49af853e) (w 0xa64484872c9363 0x175c31785a90de6 0x109c25486a108b2 0x1cda22cc4870846))))) (q (q (q (q (w 0x18243978459086a 0x16f42da872b0e8e 0x16fc4ce83ed0706 0x116639a84e3095a) (w 0x1cd2317c5d70b51 0x16d439a46a18b7a 0x26ce2df85d4933b 0x116622c89b589c2)) (q (w 0xb024dbc0ab0e11 0x1ae434449b99352 0xea44dec6571377 0x9ac2898401040a) (w 0x191631a8644937f 0xcc24e0c5b70fe9 0x270e1af835d061a 0x24e2c0cf0ea1))) (q (q (w 0xd62312c6270c4a 0x1572313c255049a 0x15762c58591079e 0x22544e3c061137d) (w 0x5c24e4c7df105a 0x12543c049cb8276 0x105c2ed49cd891e 0x7c44d782d08bb7)) (q (w 0xed44c649cf8356 0xcc00a837f0766 0xaba4c6c4c70992 0xb942d449d18532) (w 0x6ac11689cf053e 0x18d432c49d383e2 0x18d631a866a8cb3 0x8b2335c29d0029)))) (q (q (q (w 0xc7c2fe49d583d2 0x100428983a893af 0x27424edc06113b3 0x274c1a889dd8396) (w 0xf541bf49df9172 0x161426484cb004e 0x10041d149e1838a 0x196e32d821893c7)) (q (w 0x22524f2c061074d 0x1a3c1d649e78a1a 0x27a618489aa8d1f 0x8b24f5c2fb0459) (w 0x19aa4f6c3130602 0x19ae15b82b10386 0x2262368c6d30da1 0x141c1d149ef8b72))) (q (q (w 0x4f422f49f186ea 0x27d620089f093e7 0x5411684190545 0x20b2151c1c70382) (w 0x9ac28449f78b72 0x1a2c32c82028a13 0x20d4030851313b2 0x16e444a49f98fa6)) (q (w 0x27f601782b093f7 0x27e24ffc02500e5 0x6c40eb8383033a 0x11644da86050c12) (w 0x280e11f82b09403 0x8b2502c19d1069 0x268e0de829d1346 0x16e4503c5bd0ff5))))))) (q (q (q (q (q (q (w 0x282e2de87ee9413 0xed429c837f098d 0x14fc2d442a38546 0xa8c504829d1346) (w 0x6ac2df8369002a 0x7a427184e100a2 0x70c0e38a088547 0xa8e2188a010546)) (q (w 0x17524d1c6050ba9 0x18145024a018c12 0x280422c85d5140b 0x16a2506c5bf09c2) (w 0x2d2507c2af0bca 0x20cc3aa87790136 0x12b40ce8191030a 0x1a1e36986868137))) (q (q (w 0xa924e2c0d51389 0x16f43f640bd817a 0x10d421c809a9423 0x7b41c8805106d2) (w 0x16fc2708a0103d2 0x26e22c8a0d0aea 0x1de40ba80ef0581 0x1a0431b8661030a)) (q (w 0x6743e9806113b2 0x271c3e84a0d8706 0x6443aa4a139012 0x9545064a15833a) (w 0x6ac15c81f704ae 0x284c21a81d700a2 0x2b2506c38303ae 0xdfc013802d0826)))) (q (q (q (w 0x1c244e484cb1342 0x8140cd81b704c6 0x15d4256836913f2 0x1a2431986570a26) (w 0xe0c3e9806113b2 0x17542188a0e9393 0x28344e487ef0532 0x13840eb85bf033a)) (q (w 0xa8c22c839109c6 0x174381409b8136 0x280404d42a380c2 0x132204dc4e10b7e) (w 0x3d416149c98aa6 0x17543048a0493f3 0x138422c809b0b7e 0x188c31080008137))) (q (q (w 0x188e2de88068c43 0x67441c86131369 0x6443b64a059166 0x6ac311836913d2) (w 0xcb44fc49e980a2 0x19844cf879113f3 0x95c12a86810c6e 0x1fac0fb806113b2)) (q (w 0x6ac1c1843513d2 0x2084502805103ae 0x27a430e85d493d3 0x15d427084ad0b7e) (w 0xcd41ab49e9940a 0x6144c68791048a 0x27424c6c1b71132 0x274c4c68807060e))))) (q (q (q (q (w 0x6c413184390862 0x18cc32b8203040a 0x1844ec88390d12 0x7b43f589c70a26) (w 0x26c4578a0513d2 0x16fc1c183690b6a 0x138402881d70356 0x10aa04dc45909c6)) (q (w 0x12b422346339372 0x195204dc09b131b 0x271e32086558da6 0x1ac24e9c38312cd) (w 0x3ec160496992d2 0x281609e83c093d3 0x1d4a31fc6df0c7d 0x16f43fb4a0d92da))) (q (q (w 0x284e4b6880e941f 0x116450bc19d104d 0x28664da86090136 0x251e11685e3128d) (w 0x19aa50dc40110f5 0x28760d581e91306 0x6ac0fb82991311 0x287e4b687da9313)) (q (w 0x2562510c69f0855 0xa7400a861d039e 0x25662ea82b1056e 0xc72510c0fb1441) (w 0x218a511c24505c2 0x67422c4a258b66 0x7a44f689aa944f 0x1a044ed49ab8356)))) (q (q (q (w 0x209c309886b0706 0x7a43ec89b5144e 0x267a514c4590136 0x95412b885f086a) (w 0x18dc37688cd0efe 0x26c0f8880f1452 0x203c51486371442 0x26c22c838303e2)) (q (w 0x21a44f08a2488b3 0x277c512463790de 0x10e4218863703ee 0x1440d5836910be) (w 0x13842df886909c6 0x21bc4da8a27104e 0x264c22c809b1432 0x16dc4374459895a))) (q (q (w 0x11643fa8a190c6f 0x3bc4b2409b8136 0x1bb603c80a888b3 0x2a24cfc3911435) (w 0x4e406049df850e 0xe8c1b789869433 0x27c413585130ff6 0x1bbc0f686810f9e)) (q (w 0x10044b6869f0fda 0x182440187ef12ce 0x1fd440387f70c0a 0x1104271838303ae) (w 0x1c1a50dc09b09c2 0x26fc02a805f0156 0x25b440e87d11443 0x17c0558710944f)))))) (q (q (q (q (q (w 0x1f6c43d89bf00aa 0x289e3028441144e 0x276402a805f136d 0x259c34f86ef0d02) (w 0x289c3e98829106a 0x28744c4824d03e2 0xe0c0eb86050c12 0xe6c1f883e70776)) (q (w 0x1440d588db0882 0x25824dbc3690136 0x27843b681f70612 0x27c4257889908d6) (w 0x1a7c37786810d62 0x6ac41c848f12ce 0x1c7a34fc40110de 0x26fc02a805f0156))) (q (q (w 0x75c0fb87eb049a 0x65c3b649e18356 0x1a7c4f089ab143b 0x138402883690706) (w 0x25b441c469f89c6 0x208434f88b30c26 0x107234fc38303ae 0xb8445c85a9020a)) (q (w 0xac411f822d05ba 0x1a7c14c81f1131e 0x286c46d89b710fe 0xeec1dc83e707e2) (w 0x16fc0d584410736 0x26c271805106d2 0x1a7e27085bf0baa 0x21ba4d5c6ef0d01)))) (q (q (q (w 0x110404d49b78b7a 0x286e03480a493c3 0x251a513c5bd0d3d 0x1426489c9083a) (w 0xdf61be837f0066 0xa7c002841d0b51 0x178c2a9822d03a2 0x218a4a3c4c70996)) (q (w 0xdf44a38a298b76 0xebc1dc8a2710de 0xda40d589e10736 0x7b40f882a700a2) (w 0x16fc27084e30d3e 0xdf627085bf0baa 0xdf41dd84410735 0xdf604d805106d2))) (q (q (w 0x195c35c868913e9 0x1bbc32849478a12 0x1f42330c66113eb 0x25b440e4a1f943e) (w 0x23840524a2790f6 0x1c1c470c0b500de 0x65c0cf8777141a 0x6ac0eb896d0316)) (q (w 0x28361a383690706 0x1e043ae88e10e21 0xd1c0c58197033e 0xf9c1f681ab141a) (w 0x1441b4839b07e2 0x27841be809b03d2 0x28364b68a2091c3 0x29c4c3802d06fd))))) (q (q (q (q (w 0x17c4a3871110e6 0x26fc289885f00aa 0x289c1358a0d133e 0xf9c1d783690706) (w 0x18142c8494787e2 0x287c1268947130f 0x6ac0eb88e103ee 0x139427184e10706)) (q (w 0xe6c1f3837d0d3e 0xdf6028836913c2 0x209a271c32d11cd 0x175430488e18b7a) (w 0x1a7c27085bf06fa 0x239e2de885e86fb 0xdf61be89b70d3d 0x16dc1be469f8b6a))) (q (q (w 0xba417385a8928f 0xb144d4842a933f 0x5cc0818144858b 0x16d43fa49a982ea) (w 0x251e4a3837d137f 0xc724f5c30713d5 0x25840fb4a0d847e 0x236c33582b10532)) (q (w 0x287e1b480510356 0x203c4d389a90efd 0x8b43ad81f108da 0xc1c18482fb06a2) (w 0x184c4358401143e 0xdf40d5869f104e 0xfc41f683b90776 0xda404d89470736)))) (q (q (q (w 0x284a34fc05113c2 0x1d6a4d4c1d703e2 0x26a44f68a13832e 0xe6c1dd83830356) (w 0x217c34f805106d2 0x25624d4c94713c2 0x540fb81c9049a 0xadc158829d0532)) (q (w 0x26a20e4c1ab0cd6 0x1a7c1a381c90b6a 0xe6c1dd83af07ce 0x26c0d588db13c2) (w 0x139425685df128e 0x16fc1b4805109c2 0x2ec20e409b86fa 0x26e04d89b48393))) (q (q (w 0x5d40b883f11409 0x13221bec36911ae 0x1a7e265866b87aa 0x81246bc9bd074d) (w 0x5d43c148db930a 0x126c19385fe928f 0x261608582d092b3 0x8124d4c391088d)) (q (w 0x278628989b580c2 0x14f442881c90b51 0x4920e4c53f077e 0x10b2502c011001a) (w 0x28861c48a1f8936 0xd741ad827713d5 0x28ae0678752944f 0x28b62f984c5055d)))))))) (q (q (q (q (q (q (q (w 0xaba517c0b301d5 0x8f42f985a1046e 0x28ce20283a89463 0x17ea51ac08d0155) (w 0x24642bd4a378ac2 0x1bca51dc5fb1473 0x25c43014a3d8dbe 0x175251fc4290c07)) (q (w 0x16fc28e8a418c22 0x86c10f83409487 0x146425f84ec948b 0xc0924a478b7e) (w 0x1a6c1d54a49800a 0xa644fe89d08d37 0xc2c45789ea93fb 0x293635c86c29497))) (q (q (w 0xc3617e830d0459 0x1372527c36f0999 0x23ec2154a518ac2 0x29343444a5389ba) (w 0xa6c0e982ae8d13 0x1441694a4d843e 0xbc42c4a55809e 0xa6415889d10166)) (q (w 0x29661f7857094af 0x13a252dc8c5074d 0x1b7c3674a5d897e 0x298635f857914bf) (w 0x1362531c6cb0af5 0x29862b0854314c2 0x135a532c49b1179 0xccc1864a678ac2)))) (q (q (q (w 0x1362534c35d06be 0x28f435f48fd91fa 0xd7c1428330947b 0x1b4c3604a6b86b6) (w 0x1b4e08989548d83 0x28324aac9f50d75 0x27d615982b105ba 0x1a12506c0e5056d)) (q (w 0xeac2be868594be 0xd7252fc05f080a 0x27ac1988a6d849a 0xa0c1984a6f860e) (w 0x982538c35b06be 0xcc413b8261811a 0x29c418389eb14de 0x29ce2d082b094df))) (q (q (w 0xcbc19982850459 0xb3a53ac35b06be 0x11f40754a7783e2 0xc005860f0bea) (w 0x29ee197822c94f3 0x10a2175c13b05d5 0x9415b4a7d92e2 0x16bc4374a7f8046)) (q (w 0x151c2f94a818b56 0x2a162f988ae9507 0x2a1e435856110c9 0x2532544c56109b1) (w 0x93c4994a8b8c1e 0x2a3602284ec9267 0xac415b829b1265 0x16941574a8f86be))))) (q (q (q (q (w 0x2a4e20283aa9523 0x254ac5a50565 0x16d443643df87be 0x145c2e284ec952f) (w 0x8f42664a99897e 0x2a7602f83aa9537 0xb3a54fc27913d5 0xb4a550c33314da)) (q (w 0xccc4f54aa383ea 0xb12552c35f06ba 0x3fc3c64aa78712 0x138c3c74aa9903a) (w 0x2ab604681749557 0xc72557c2dd0681 0x73c1594ab1844a 0x2ad612c82ce9567))) (q (q (w 0xa6445c825505a5 0x16542ec822d156f 0x15ec34283a89573 0x29da55dc4050ac2) (w 0x171c45c4abd8b8e 0x22e455b8aae957f 0x280e50182b2955f 0x2b0613582690e35)) (q (w 0x19da561c2e10b51 0x95c0ba46778cf2 0xb3233cc33b059a 0xe2426d4ac5849a) (w 0x126c53e8958958f 0x2b2e11b82929593 0x3bc0858ac90f1d 0x2adc3168aae959b)))) (q (q (q (w 0x1d0a567c2990562 0x294a568c6fb04da 0x21aa529c5610712 0x28a569c70f04da) (w 0xd7256ac0430092 0x26ac1d34ad78662 0xc07546bb8d76 0x13416749ab8016)) (q (w 0x1afe36f86be95b3 0x8b236fc2b90da5 0x139a56dc30f05fe 0x2b141ae4add897e) (w 0x17c5194adf8666 0x1bcc24d898a9467 0x1e4407f88209317 0x2a9454f8a7495c3))) (q (q (w 0xc1c142835e953f 0x168429c85f2954b 0xc2c1ad82b1151e 0xac12081d2951f) (w 0x6ac0fc4ae38352 0xa960d682a483f3 0x15ca2eec53f0bb9 0x14ec2b745738a76)) (q (w 0xe661b483988adf 0x10721cdc3690735 0xd9c1bf441d86d6 0xe061b3838086ff) (w 0x7f20fbc1ab03ed 0x6ac0fd41fd8356 0x15c629d857083f7 0x156a2acc5390ab1)))))) (q (q (q (q (q (w 0x6a40e9455b8a72 0x7460d481d083a7 0x22e20eac1a903a9 0xb9c05e4ae58b86) (w 0xb9e2e185d4817b 0x24ca511c5e91445 0x14ec52c49338352 0x230607288c094b3)) (q (w 0xde22a2c5350a89 0x6940dc437986c6 0x6ee0d281ba8373 0x2b1a4c2c5c31309) (w 0x3dc5104ae789ee 0x28c618a8a309443 0x26024e7c5c7139d 0x8a452649818a72))) (q (q (w 0x13d627a8a60949b 0x297a1f1c49907c5 0x13f45294a5f84da 0x94612888be94a7) (w 0x2aea316cab70c59 0x18a400048bf89fa 0x2c631c80b08003 0xb6a10cc65d0431)) (q (w 0x1a341d642db8cda 0x18e634883ac8c53 0xeb232ec6930759 0x1a5c1f243ad8d2a) (w 0x19b6354845287cb 0xf92229c6ab08a5 0x1bac16d43e58dde 0x19b6375866c85b7)))) (q (q (q (w 0x2c2321c6b90c85 0x1b9c31440b18d72 0x193636c864c8c53 0x86233ec6d90cf9) (w 0x1b2431c42198d92 0x635780008c73 0x5232ec6af0cb9 0xedc00a468d90a2)) (q (w 0xdae1b58014876f 0x521b3c3670029 0xd8400a46918f46 0xda61b4801486c3) (w 0x521b6c36d0029 0xef400a43b18762 0x1a4e3eb8014877b 0x5234ac8490029))) (q (q (w 0x209400a4697907a 0x1aae42e80148d53 0x52357c8550029 0x203400a46b99082) (w 0x1b6642680148d93 0x52373c7330029 0x1fcc00a46eb908a 0x1c3638680148ddf)) (q (w 0xf0200ac7590029 0x1e9c1e040138026 0x2600483c08e67 0x1cca007c00f0781) (w 0x1f0434643c18f82 0x2f60d680bc8d1b 0xd82348c1a30d21 0x6bc1b643618f4a))))) (q (q (q (q (w 0x1a4e3ca869286db 0x1a5a34ac7b70d29 0x1e8435446978f56 0x1aae3e686aa8d53) (w 0x1ae2357c7c50d5d 0x1e7436446b98f5e 0x1b663dd86d88d93 0x1baa373c7270dcd)) (q (w 0x1e6437746eb8f66 0x1c06380870c8ddf 0xb3200ac74d0029 0x144c52f470d939e) (w 0x94600582508e67 0x1aa22c2c5270b09 0x74a3acc10f020a 0x1e8e1598a03004a))) (q (q (w 0x24007801310b1 0x4141b347a79156 0x41442c47d7821e 0xc8c46c47f3821e) (w 0x20962e384ec901b 0x18d415f483d83da 0xc72422c6f91083 0xacc264829b0a96)) (q (w 0x14940e28a95056e 0x156412285f49093 0xa5e1278296909b 0x21462d785ad10c5) (w 0x1ff242ac3890ff9 0xaca42ec8030ac2 0x218a4e7c2990386 0x21342f84a5f8a16)))) (q (q (q (w 0x9dc1418a7a909b 0xd72530c35f06b6 0x2b6c13b8a7b8666 0x2b541694abb94c2) (w 0x28a574c5c90242 0xaba575c24f04b6 0x293414d8aed805e 0x28c4127822d149b)) (q (w 0x2bbe547835f06b6 0xadc578cae302bd 0x2bd620083aa95e7 0xabc1ec82430ab1) (w 0x16542cd85f30bea 0x17d411e892c87b3 0xc2c577492d8bf2 0xbc12181d295df))) (q (q (w 0x17d42d082af0562 0x75c1004af78bf2 0xa6c52682b095f3 0xa0c13b822c949b) (w 0x15840ef84d895f7 0x2bfe070869695fb 0x15e2580c85110d9 0x802581c5350a6e)) (q (w 0x266a582c1a7034a 0x266e2eb84a5082e 0xa7420c81170181 0x225a08bc0e10272) (w 0x2c044288b078b72 0x197436385449613 0x197619a82d08a8b 0x172414c86c7823e))))))) (q (q (q (q (q (q (w 0x2c360d882b49617 0x81a587c2531595 0x17642fa4b1180aa 0xbdc10c866e9627) (w 0xbde11b81d28433 0x1802337c1df09b5 0x1e9a58ac32d092a 0x1aa2252c4a7094a)) (q (w 0x2c5e004800f0026 0x14a58cc1dd0581 0x1e40514b1b95aa 0x28944374b1d810e) (w 0x2c8614c82b0963f 0x260a130c33b04c1 0x2c8e0d5853b04b2 0x2c960d381a50405))) (q (q (w 0x2c9e18583090ed9 0x1b92594c30b1641 0x260c15a4b2b8c8a 0x2cbe18589d0965b) (w 0x2cc615a85a10be9 0x14dc2fd4b338616 0x2cae59585cc966b 0xd9a59bc0610751)) (q (w 0x153c0e94b398066 0x4c00786949677 0x49c2264b3d8012 0x22e25a0c4ad167f) (w 0x26ec3714b438b92 0xc2c3e68a4a968b 0x2ce60d48b389497 0x13a258bc833162d)))) (q (q (q (w 0x1ae25a3c56903e2 0x21e40098009001e 0x25de4bb83aa9693 0x1e9a5a5c5b910d9) (w 0x17da5a6c47f08ee 0x232415f4b4f8bb2 0x25541024b518ce6 0x2d4e1c884f092ab)) (q (w 0x23325aac1df0405 0x17ca466c9f912f2 0x27f40e94b578bb2 0x16d444c4b5993a2) (w 0x2d761b783a696b7 0x2d625afc9f7104d 0x2b945578b61948a 0x2d8e19282be955f))) (q (q (w 0x18d43624b659192 0x2da637c85fc96cf 0x17f25b5c6350579 0x245c3284b6d91ba) (w 0x2dbe4af8650922f 0x2dc630283171209 0x13e40ef895509b5 0x279e28989e692ab)) (q (w 0x2925b9c5b910d5 0x9744f5416b82d6 0x29be5388a6f144e 0xa1614282790459) (w 0x2dd60d681a9055d 0x2d6a5bbc5b310dd 0x2de658f8b5b8b72 0x13b25bdc28506b1))))) (q (q (q (q (w 0x2c7a5bec43b0b46 0x25dc2574b7f8c12 0x2e060ce8b5e92ef 0x2e043048b5b16fd) (w 0x16e43b04b419682 0x1dfc537870e96ff 0x2dd25c1c7ab10d2 0x1e125c2c74d0612)) (q (w 0x2e260c28b878b72 0x2e2e4538a6f0e35 0x16e44498a6f0e29 0x2e045c18b851712) (w 0x6440c2819b1682 0x2e2613d80a89683 0x203c5c6c5b91029 0x4c00786ae971f))) (q (q (w 0x18bc1e04b91914e 0x2e4e1b68369035a 0x13b4273825903ed 0x2e5e2d988ae972b) (w 0xac25b9cb731129 0x18d44ae4aed95da 0x2bf60ef8afd0d8a 0x9ee13d808d0151)) (q (w 0x217a5ccc33b14ed 0x29345bd4b9b8b72 0x2bb459d82ae96f7 0x2cee2ca859b0be6) (w 0x111a5cec6610405 0xfac2b84b9f824e 0xd941b183a29743 0x2ac01080a89747)))) (q (q (q (w 0x2e9e0f282ce974b 0x10725d4c2e50bb9 0xecc2414bab8176 0x840424483890a) (w 0xac2242c0a90156 0x8941a14bad81ca 0x554042433f867e 0x2ac11d802907b6)) (q (w 0x183c5474029814a 0x8ee2a385f082ab 0xbfc56d828514f5 0x171c551434394ea) (w 0x22fe1c488be94eb 0x7ea546c0431519 0x1396028825909ca 0xf621a1c60d0685))) (q (q (w 0x237453243d99676 0xacc50181d29677 0x152c0e584c8975f 0x2ece2a387e69763) (w 0x2ed62df851d0ba9 0x2ede273809b09d1 0x180e45b85610c05 0x13225dcc33b1309)) (q (w 0x148c2ea4bbb897e 0x38c0348132977b 0x146425f84c6977f 0x28a5e1c5411783) (w 0x2ad25e2c08d049a 0x7d45234ab584ba 0x170c56c8ae4978f 0x28f426c4ad98532)))))) (q (q (q (q (q (w 0x2f2e3028bbc9793 0xb325e6c04d03f5 0x2bec4e14bcf83ae 0x13434942fd85fa) (w 0x2f4616882cf0166 0x16fc28c84bf176d 0x2f5628c85d497a7 0xf8c1f24bd78b7e)) (q (w 0xf8e4618565070a 0x2f2a1f2c8fb09ad 0x15da478c54711e2 0x158451b89199232) (w 0xbf617e8a7097b3 0x22fa5edcafb06ad 0x1745494bdd80ba 0x2f86461842a97bf))) (q (q (w 0x7ea5f1c32f1265 0x2f8c4e84be5849a 0x2f9e34083a897c7 0x2fa6166804902e9) (w 0x277251eca3d0bf9 0x3a45594beb8626 0x2fbe08d82d297db 0x10aa5f8c1a70579)) (q (w 0x1743854bf381f6 0xd941fc8411074a 0x12fc2d443a586c6 0x2fde2da883a97eb) (w 0x216a5fcc5bd1075 0x16f43f84bfb8b6a 0x33c235842097fb 0x123c19288d497ff)))) (q (q (q (w 0x300e2af8bd29803 0x212c4f88601108e 0x301630186870dee 0x1a9a603c36517e5) (w 0x18244934c099082 0x30362d7883a9817 0xada607c50f0b99 0x123c46a4c11838a)) (q (w 0x2d141d34c1392ce 0x305612181d0968b 0x19ba60bc3110bf1 0x230c5f9466f86ca) (w 0x15442fb4c198db6 0x307618b8aec9837 0x253260fc5b9108d 0x2fe43f84c218c0e))) (q (q (w 0x211c2dc883a97f3 0x309603781329847 0x2ffa613c441107d 0x14143374bff91fe) (w 0x30a65fb885a8cdf 0x278a4f2c9e50fa9 0x10ea4f1c36306ca 0x268c42d4c2b823a)) (q (w 0x30be2a384c8985b 0x2684618c37f0995 0xe9c4628bf29867 0x16e45ea8846986b) (w 0x299a61bc5bf1076 0x4240ba4a6789fa 0x30ee0ef896c9873 0x259a61ec36512cd))))) (q (q (q (q (w 0x164261fc6c30d4a 0x157c3858853051a 0x135c1fc84030802 0x16461b183650746) (w 0x208c385c48f1211 0xd944b389710c26 0x310e03382149883 0x10ea622c5af10ad)) (q (w 0xcc41ab4c478726 0x312e36d85cc9893 0xd72626c5d90509 0x2d5a627c20f04aa) (w 0x12fc2654b578a8e 0x314e192834c98a3 0x315628e866f1095 0x156a62bc0fb16c5))) (q (q (w 0x106c3404c59848a 0x1b0c4dd8ba28837 0x317627e84d718b7 0x8b42ce82371391) (w 0x94c4c18b570be6 0x151c29185890b26 0x181c42787a5074a 0x16fc533884a874b)) (q (w 0x149c4f24a6786ca 0x214c53385d509e6 0x181c2dc8847074a 0x1b042de87f11852) (w 0x1cc45f986a30d0e 0x10f4221883f1076 0xd8c1b28c0d10ae 0x316c33743a59016)))) (q (q (q (w 0x202c61185191096 0xe94421840109e6 0xd9420d8ba293cb 0xe94421840109e6) (w 0x27943ea85211096 0x24fc53385d48837 0x26cc42549e58836 0x27943408ba309fa)) (q (w 0x106c1d288430802 0x2796135857a8837 0x1a8c35284011809 0x123c1b284271076) (w 0x13f44628ba294cf 0x136a602c401116e 0x158462e4c5b927e 0xc942fe4c5d86ca))) (q (q (w 0x308a630c80b18bf 0x2374630855f17a6 0x31744258ba30d02 0x208c1d288430802) (w 0x106c5fb885b0c12 0x318607782be9747 0xdfc2f58031056d 0x71426584c91342)) (q (w 0x211c25f8bf918c7 0x13cc28985070faa 0x100462e884b1746 0xe944218bf710b6) (w 0x31042ea441b8836 0x106c4298441107e 0x2e8e40583a51086 0x214c5d18523183d))))))))) (q (q (q (q (q (q (q (q (w 0x2ff25d1c83b0836 0x211c2a384c9038a 0x216c3ea859109ee 0x1a1c36085b50cde) (w 0x174442589670d46 0x31045d185970b7e 0xd94220883f1076 0x214c1d288431016)) (q (w 0xa2c1ae45918836 0xafc18f8c011046 0x310460386a70c6a 0xe94421841b10a6) (w 0x1644398880b01f6 0x19bc61b884a9047 0x1a8c36088230faa 0x214c4058c41180e))) (q (q (w 0x210c2c887310836 0xc5c48e466f874a 0x2e8e18b8bfa9047 0x16842638c1d06fd) (w 0x151c5b88a830b3a 0x2d045d185b510b6 0x106c42985bd0fe2 0x210c41d81910eae)) (q (w 0xe962c88731074a 0x106c42986051851 0x1aec62a43a5874a 0xd9403083a509e6) (w 0x106c429880b06c6 0x30b21d2c5910e62 0x170441d85290b6a 0x106c429866f107e)))) (q (q (q (w 0x162a1d2c3a50faa 0x303442b441b8ad6 0x56a1d2c3a50b23 0x7bc109466f81ca) (w 0x1d5e0eb82048d77 0x168c2658c15098d 0x2dc60f682129017 0x15f25d1c48f1809)) (q (w 0x71c2654bf78a82 0x144c42587d5097e 0x214c4f18c0509e6 0x16d4248885b1796) (w 0x170c22188431076 0x1a8c3438c0d10ae 0x20fc07783650856 0x43c08283610226))) (q (q (w 0xd861d2810b0ef6 0x1c34429831f14cd 0x17545db82430afe 0x2f042658843107e) (w 0x213c22184410a32 0x12fc1d285c706c2 0x182c48e43618b22 0x16465e58bfa86cb)) (q (w 0x170c27e877b90a6 0x170c2c84a67874a 0x2e8c4294591874a 0x210c41f883b0b22) (w 0x303442b84430882 0xd8661183611096 0xb4a2c8c4431085 0xecc255483f83da))))) (q (q (q (q (w 0x2fe6131834c9747 0x268a5fdcc3d0b21 0x2f2c6114bfd8a3a 0x16d44f1885b10a6) (w 0x16441d285c31076 0x309c5fd86a30d0e 0x13dc53388468b23 0x144c5b887d4908f)) (q (w 0xcc264857f10a6 0x12fc27983a5004e 0xa7c12e822c90a7 0x7b40e082d3059a) (w 0x216e1d2884f0f4a 0x216c3ea85130ef5 0x1f5c1bf83d50992 0x2f4c25f85d510a6))) (q (q (w 0x210c423884b1846 0x170c2c884f30886 0x20ec1b083a50f4a 0x71406f82b286c3) (w 0x20ec1b08c448b23 0x1dee0e2898e86c3 0x3c00480130d2d 0x39c34b47d590d2)) (q (w 0x21c48547d781be 0x38c34b4843872e 0x1ec0ac484781ba 0x94c2b8484b88f6) (w 0x71414d82ae90a7 0x242e138891090b7 0xc142b482750b15 0x9d410a49118bf2)))) (q (q (q (w 0x171c16749e383d2 0xca4195892094cf 0x2fee01981d08657 0x8fe26484c7047e) (w 0x151c48e85f10b3a 0xc5c3aa4c058c0a 0x303625f883c980f 0x30560cf818b0dfd)) (q (w 0x2d3a4b5c19d12d5 0x1b9a60ec22d060a 0x1d04004800f0026 0x308e1718144983f) (w 0x309e280850f113d 0x2324614c0fb057d 0x229c0048b90985b 0xac010820c9723))) (q (q (w 0xbc011820c986f 0x308e611816e987b 0x280a620c609151d 0x15542664c4581ce) (w 0x303628d8c0c98ab 0x19340808b190371 0x6e632f865b0002 0x25b2326c48f0851)) (q (w 0x69c2df87b90712 0x25b63528bf28cb7 0xe2422186690e4a 0x196c3dc87b112ba) (w 0x10a232dc1a70b7e 0x236407f86690d4a 0x2c662da87a891b3 0xe2457388fb0859)))))) (q (q (q (q (q (w 0x31762dc87a891f7 0x27f415880b30d21 0x2b6416781e51306 0xa643de81a315ca) (w 0x39c5594c658b86 0x43c082869118cf 0x60c3924c698532 0x1ed2636cc6918d7)) (q (w 0x1dbc6368c5d98ba 0xccc55b833b0f3e 0x3946354c6d8b86 0x1e7c19c876f0562) (w 0xabc0e5822d065e 0x68c3de8c6d1306 0x1d2a635cc5d0532 0x1dbc3cf8c6b02fa))) (q (q (w 0x72c1168339065e 0x31b44c182af18ba 0x31ae14c87bd0346 0x31b63a5818f0f3d) (w 0x31be4fe89b10616 0x1c9456c80b30d22 0x31c66358ae518d2 0x31c4594893718d9)) (q (w 0x31ac5728c690e4a 0x1eb424a88fa98d3 0x110c089876f0f62 0x1dbe07781a70216) (w 0x1ee43b7818f0e49 0x24dc3cf81f10e96 0x2b645728b291312 0x31a43da8299059e)))) (q (q (q (w 0x170c6358c650f7a 0x1a4463787248e97 0x2b643a580b3025a 0x30f2348cc6b15ca) (w 0x2c643e5474b8472 0x2e9a348c6910edf 0x69c56347cb8666 0x2b1e2d687b491f7)) (q (w 0x1f1a58cc5af0f51 0x1a463d486910b5e 0x84a632cb190f8d 0x2b22634c1c30046) (w 0x7c452e4c6b81ee 0x2a2649f8a8894bb 0x1ee2636c5150f25 0x123c2fd4c6f91f6))) (q (q (w 0x7142a38bba98e3 0x142c28087b50f72 0x69c4ae4c7389e6 0x199c36084d898eb) (w 0x11e42ac85f298ef 0x31ee2218c6498f3 0x31ce2878c730f85 0x2574625c8c91895)) (q (w 0x1e7c28781a718fb 0x182c30787c70f86 0x31fe348879b0c0e 0x31b62e68c7318d9) (w 0x31ce63a88c90db6 0x8b448581e9041d 0x1e4c3dc81c510b6 0x154c3e1851109f6))))) (q (q (q (q (w 0xc2c3de81a30a8e 0xc7c5534c8189e6 0x1eb43dc80fb06b6 0xc2c2ea85c10b7e) (w 0x1c94348879b034e 0x2c643e38c7f18f6 0x175432d87ac9907 0x196e641879f087a)) (q (w 0x31fc348879b09e6 0x1e6a641cb190f8e 0x1f1c63f86910cb6 0x27a43d6465b9632) (w 0x80c32888c9087a 0x1e6c0d281a700c2 0x1f1c63d87250d22 0x1b0a0d2cc831632))) (q (q (w 0x1eb4573838912da 0x148421e87b50f72 0x196c0d287930a4e 0x31ec3928b190f8e) (w 0x696348879b034e 0x69432dc1271325 0x149c2dc87b492db 0x1eb42e085d50f52)) (q (w 0x26e4214496d92da 0x26ec4f887a89373 0x2b9c1c484010d86 0x14a43da87b90f86) (w 0x1ec40d385270a42 0x1c9422087ad034a 0x30bc3e14b1992da 0x23ec3da84fd038a)))) (q (q (q (w 0x109c35186c115ce 0x16fc3dc848f0712 0x1eb458c85d50b2e 0x69c4b687250882) (w 0x23ea4b6c1a50f62 0x1ee42828389187e 0x17542e085bf0f5a 0x2c660e589c891f7)) (q (w 0x1e4c0d288fb0f61 0xc2c1af48fb92da 0x14746374c3f84c6 0x30fc3cf826b0f86) (w 0x199c32a86c1160a 0x23ec279896d0f26 0x1e7c185835a987f 0x30fc5f8831f18ea))) (q (q (w 0x1f0a61fc6910f36 0x148c32887b91512 0x1845a08b250a32 0x1ec40d384410e4a) (w 0x13cc4b68793034a 0x1c9661f87ad11f6 0x2dea3d6cc7d0f3d 0xc2c1ac8a830516)) (q (w 0x1f1a47dc7bd0346 0x2a26392896d98da 0x68c47d8c4d06b1 0x2fc247dc30b0f7a) (w 0x31d43cf88fb063e 0x1e6c54486e50c6a 0x31cc3cf48fb8d22 0x32046258bf09513))))))) (q (q (q (q (q (q (w 0x16841ac85f3063e 0x71442d82af1216 0x1a443cd87bd0346 0x2b1c18587250f8e) (w 0xd620d1c7250f8e 0x2fc4582831f04c6 0x144437286350cb2 0xc2c0d1879318da)) (q (w 0x23ec3e186910f36 0x1e6c54487250f8e 0x68e39287c70d22 0x15c2392c0651085) (w 0x118425747bd87ea 0x68c3048c649087 0x2a2635f84d891f7 0x69c46885611791))) (q (q (w 0x157c5e98c5c958f 0x2fc431a86f90bfa 0x6943d886910f36 0x187c1928ac70f72) (w 0x68c0d286910f36 0x69647d879f0aea 0x181430687ad0f8d 0x1e6c0d381a50f86)) (q (w 0x1f0a0d2c1a30d22 0x1eb60d1860509fa 0x141c3da84bf18c5 0x68c30287c309e6) (w 0x1eb60d287ad0f72 0x1f0c3d685130f25 0x232436d896d0c0a 0x6940d181a712ba)))) (q (q (q (w 0x1f1a0d3c6910f36 0x183430487c30a1e 0x69c3cf41a38346 0x17f20d1c1a50346) (w 0xf541bf41a592f2 0x1dba348c027034f 0xbec42d41a38346 0x1e4e1f7839a8edf)) (q (w 0x19c099479b89d2 0x1eb62af85768f3f 0x1ec65e9855f18e1 0x15623dac29f059d) (w 0x1e5a3dcc3dd048e 0x12ba0d1c1a30b7a 0x11f42fa4797891e 0x68e0d187a88f87))) (q (q (w 0x29723d4c2731469 0x8f42ac47c78b8e 0x164c1f5857291f7 0xcc1bf45738b16) (w 0x1534206859292db 0xd861b0873092f3 0x2e62398c5bf176d 0x16fc5fa4a358b8e)) (q (w 0x23c630288f094bb 0x278a392c11d0e49 0xc2433749e38a3e 0x9461dc82508cdf) (w 0x2e2a2a2c5350a89 0x9c46274ac78f8a 0x2aee3078aba960b 0x318a1f1c49907c5))))) (q (q (q (q (w 0x147c48844998a4e 0x13ac2cb84ee9223 0x13be14e859089d7 0x180a2c8c5231809) (w 0xff41f14b25891e 0x2abe2e18aae87c7 0x2dee1e983d702b9 0x208a5c5c1bd165d)) (q (w 0x29cc495482388fa 0x1844be4b99862e 0x17e43dc815e92fb 0x2ede48b82008f73) (w 0x2f262eb84771255 0x13225f8c5291345 0x2fd62a38a830b3a 0x17e2602c52316bd))) (q (q (w 0x234c5f94c3f87aa 0x3ec03083890256 0x31361e9896c91a7 0x23c42638c4f8992) (w 0x16e44168c5d8a8e 0x30142ea8597104e 0x14a41734c058c0a 0x3196293820e98c7)) (q (w 0x4aa26bc38909ad 0x126c3c24c6d81f6 0x2cf64498b3c98df 0x31ce2a783150bf1) (w 0x31d6188847d0f71 0x31ee03381eb0425 0x36a63ec3890855 0x36e0d186210c76)))) (q (q (q (w 0x22aa310c5b31125 0x142c44a463b8b56 0x16b442c4c7f8a1e 0x16b44554c818d2a) (w 0x10a2642c8931907 0x2232643c0ff0936 0x6543a44c898b56 0x62437e4c8b8dfe)) (q (w 0x1c020c4cc8b02fe 0x1c6400780090026 0x3f408080da9917 0x11f42fb4c8d81f6) (w 0xc945a8834c991f 0x28e651c860096a3 0x22648c4970bf5 0x17c2649c40f0816))) (q (q (w 0xf7a64ac84d0aa6 0x68c31243df8346 0x60d180008c4b 0x248232fc1a30cbd) (w 0x68c10c49218346 0xcae0d1832a8433 0x223a0d1c1a30371 0x1cd20dcc5210a4e)) (q (w 0x21aa64bc85f0882 0x318a64cc86f0c0a 0x233c1694c9b8c0a 0x7b428d84e8993b) (w 0x100451c4c9f897e 0x328e200857a9943 0x4c004800f0dd5 0xf7c1d64ca5910e)))))) (q (q (q (q (q (w 0x30fe1e98c3e994f 0x32a610a8025041d 0x13b24eac1ab13a9 0x32ae2e281ef072e) (w 0x1a3a06dc0af01b5 0x26ba244c48d0912 0x170c16682d103ca 0x26be1b88ca6891b)) (q (w 0x2e5a41fc5c7107d 0x32b629c853f0be6 0xed41df8bd7167a 0x32be1a783530776) (w 0x3292658c5b31679 0x16c44554cb39682 0x229c14587e4996b 0x32e60418156996f))) (q (q (w 0x17ca65dc5ab115d 0x132265ec5390a7e 0x33062638cbf92da 0x32f44578caf0c75) (w 0x3302657c353069e 0x330629e8539076a 0x2a12661c1d709e1 0xd4c29c853f0b56)) (q (w 0x33164558a85869e 0x331e28a850f196d 0x17fa664c5c7193d 0xa3c4534ccb939a) (w 0x1141cd4ccd8e32 0x33462d788aa999f 0x139a669c1b7040d 0x14f429d84e900a2)))) (q (q (q (w 0x335e2d7886899ab 0xe5c6154cd99156 0x336e2dc88689857 0x21a266ec44119b1) (w 0xe246094cdf8b6a 0xed46628443194a 0x21e418f83bf0776 0x304e657889d19ba)) (q (w 0x2002662c1b71679 0x43c3464cdd8b62 0x16f4434468d820a 0x338e2b08ca299c3) (w 0x32de27d8503196d 0x32b2672c8dd11a1 0x30a2656c353069e 0x170443c8561034a))) (q (q (w 0xb9c45385d51036 0x307c18f828b0a4e 0xed41dd83bf1826 0x224c1a98caf113a) (w 0x339e54288ab195a 0x33a60ef891713c1 0x10f44434ceb863e 0x28846518b4919db)) (q (w 0x1bcc37a896f0da2 0xcd43c585610bfa 0xed427f8ceb1036 0x288618f83bf0776) (w 0x229c675c5231981 0x224c67387e51442 0x307c54288ab195a 0x98c657889d1826))))) (q (q (q (q (w 0x28861df83bb076a 0x17ca527c1b1149d 0x16c445788010616 0x2a1629c853f0b56) (w 0x32b66758c139156 0x22ac656860d1975 0x3540954cad99d6 0x13442e5852e995f)) (q (w 0x32ec2e988aa9977 0x14e410081b10992 0x1f9445384ff0a7a 0x339e2e9852e9977) (w 0xcc3468061183d 0xeec1da8ce70992 0x134429e8539077e 0x1f940ef881b059a))) (q (q (w 0x339c2634ceb83ae 0x134429e853919d6 0x1e2c08f8b4899cf 0x158451d8495091e) (w 0x14bc30a8ca50802 0xefc1dd83b504c6 0x1f9445384ff09a2 0x33ae322812a9477)) (q (w 0x81c0d88a3b0991 0x77c40d82cd19ce 0x14e41318cbb03ae 0x229c27f8a210a7a) (w 0x28ee3f28893195a 0x22ac30a8ce31949 0x196437086d70b9a 0xed41318a3b0caa)))) (q (q (q (w 0x229c27f83bf0776 0x28ee3f28893195a 0x32f41858ce11001 0x337c65dc8af195b) (w 0xb3a51dca3b19c3 0x77c1024ce383f6 0x33be2dd880099cf 0xb42678c6091979)) (q (w 0x22ba679c2cf179a 0x184c30488a709ea 0x2b6414c8ce289eb 0x16d44574ce38b86) (w 0x22bc5258cbc99eb 0x13d466f8a4b844e 0x98c671881b03be 0x1f942688a21044e))) (q (q (w 0x2f3416744f59476 0x320a5e6c2991172 0x120227aca3b09ea 0x13d46774c838622) (w 0x1b742e644f59476 0x329420388f90d9e 0x98c65b8a850c1e 0xefc1dd82891916)) (q (w 0xa2c4538561076a 0x32ea203c8af09ea 0x22bc20388ab0c12 0x32c42938cc0880f) (w 0x18ec1df83bb076a 0x33ba203c4f5080e 0x2cf42e985b31496 0xefc1dd83b50a32)))))))) (q (q (q (q (q (q (q (w 0xe6a27ac407113a 0x139c66a873119da 0x14f41dd853b09ea 0x18ee203889d0b7e) (w 0x1f9402e82890e31 0x22ac6638b370752 0xca40d147198c76 0x100c66641a3818a)) (q (w 0x18ec60948f98802 0x81c52783a69477 0x14f429c853100c2 0x3372525c7e509e6) (w 0x22ac5108a670532 0x293e203889d0c76 0x75c10589e10fc9 0x161c4538263149e))) (q (q (w 0x28ec2e686e50cb2 0x307c31d88ab09e6 0x293e1da83bb077e 0x68a542c5ad1679) (w 0x30a463681b3036a 0x171415788791002 0x292c1c184f10b36 0x75c0ec82070362)) (q (w 0x14c44f080610982 0x14cc29d82630fca 0x229c1aa884f0a7a 0x196432286350b0e) (w 0x173437189bb0dca 0x13cc51d8407113a 0x18ec4558a4f1036 0xed41dd83bf183e)))) (q (q (q (w 0x68c28d8a848347 0xeec1df863b1156 0x68e203889d076a 0x171440d89e910f1) (w 0x13ac273883d03ae 0x229c20287190706 0x14ec144828b1916 0x1b9431a81a30a7a)) (q (w 0x331c2e686e31376 0x18ec4558407113a 0xed41dd83bf183e 0x132466288008367) (w 0x75c0d888cf055e 0x1f940308205040e 0x173437286590366 0x14e429d8263198e))) (q (q (w 0x22ac51d83550a7a 0xeec1df8c1f0c76 0x68c203889d076a 0x110c3988ca48347) (w 0x14e429f85f08367 0xd5666385cc836b 0x18246788c830369 0x14642218621115e)) (q (w 0x14ec1aa88ab0366 0x14f41df83bb076a 0x6d60d18407113a 0xefc5a484410345) (w 0x131a1aac3b50776 0x32d2299c4c917f6 0xeec1da853b0366 0x101c44e853d077e))))) (q (q (q (q (w 0x13d465a41b38346 0x38c09941b38366 0x322c02f820481c7 0xed41318531051e) (w 0x1b9432c83bf0776 0x1a3463381d7036a 0x13cc3f285c71172 0xa6453381ed09ea)) (q (w 0x28840d181b31002 0x287a147c407113a 0x1e2c14784e70706 0x3bc089810b10f2) (w 0x14f429d85c71172 0x68c203889d1442 0x20040da86db1186 0x12c0ba428f8366))) (q (q (w 0x37c0a243b5809e 0x26404f813301ca 0x8ac113817102ea 0x68c51083bf0776) (w 0xe6c0d1810d086a 0x6cc40040998776 0x2cec40d40998132 0x21e40da828f0db6)) (q (w 0x10fc04cc0990f16 0x37c099409f8346 0x13340e78369020e 0x1541b783751126) (w 0x221c47c83a90746 0x14f429c87c1013e 0x68c0d988010706 0x331c0da86e31376)))) (q (q (q (w 0x26421183551156 0xed43c5409990d2 0x230c21388e3090e 0x6d414786db1036) (w 0xe5c43c83831442 0x266203889d0132 0x334204fc5bf19a1 0x14ec04f84e709ea)) (q (w 0x14f4203889d0132 0x10442c4409990d2 0x14ec39888870c22 0xa4c66c853d0a72) (w 0x89c04c82210522 0x123c600842c813f 0x5162d68892820f 0x27c28e85171909))) (q (q (w 0x26411382210526 0x148428d8c84813f 0x241c26441a3813e 0x14e411582271126) (w 0x2dac37241b38a7a 0x16b40d98800836b 0x22ac115c09f0b62 0x221c29d81a30e62)) (q (w 0x146c0a241a38a7a 0xe6a0a2c09f0456 0x3354273822b887a 0x51445585bf0a42) (w 0x27c29e83bb0a76 0xa64167409f8346 0x68e0868132828b 0x170c14c81c905a5)))))) (q (q (q (q (q (w 0xa3e0ce88328393 0x21a466085b91125 0xd5646188b68523 0xc721bac19d0e81) (w 0xeee15782b301ca 0x2572203c5bb1125 0x13d6372863503be 0x37606e81031849)) (q (w 0x72621181c919dd 0x1842c3c4430e81 0x98c0e4881b12aa 0xe2429188930fca) (w 0x89c04c82210526 0x72604f889d0522 0x206c169829919dd 0x27c44e83891876))) (q (q (w 0xdd2310c0991066 0x18840c5878b0216 0x22741c48c3b1036 0x224c04c8833013e) (w 0x30ec40d85c30a46 0xa4c1c481c9110e 0x1f9414882270442 0x264419809f113a)) (q (w 0x88622087408393 0x20cc0e48879033a 0x72443c8ced0132 0xa4e66d88928393) (w 0xa440e486218a4e 0x47c4a1843a8393 0x7260e48cd88523 0x81a31dc59b055d)))) (q (q (q (w 0x13d42e6468d80c2 0x82c10484c88e33 0x1e2e0e4853d0a72 0x7241058cdb0365) (w 0x20043c584068367 0x67444341b38366 0x20cc220843d0e82 0xa642d4841d0132)) (q (w 0x7e42e1853d0a7e 0x335c45585bd1002 0x89c0d981fb0016 0x21a41df809f0392) (w 0x3ec53e8c708133 0x170443c8561091e 0x14f4398889d0baa 0x14ec04c858b114e))) (q (q (w 0x227204fc7410a72 0x221c43c8731164a 0x229c29e84430882 0x14e429d80990b16) (w 0x20cc192809f0133 0x63c3b3409f99c2 0x14e429f85f108fa 0x20cc19280990e82)) (q (w 0x26604f888719c2 0x26404fccdf115d 0x264173881a8133 0x2643048cf48133) (w 0x23144f841b390d2 0x10041c488b71126 0x1cc444e88691982 0x1814453853d0a76))))) (q (q (q (q (w 0x221c2208879091e 0x135a0e4c0990c0e 0x211430041f9927e 0x82e24780fb064a) (w 0x6cc41981c906e9 0x2e5c04c8607110e 0x26466088928133 0x41c26a897a8133)) (q (w 0x3ec192820b091e 0x27c3048cac820f 0x77c07d8a528367 0x1bcc4b788b68393) (w 0x1e5a105c48f18e2 0x188404c42278802 0xefe48d84d686eb 0xa4a1bac3750fc9))) (q (q (w 0x101e04c88a70a46 0x88611081b3051d 0x158465183550d95 0x13cc1498519113a) (w 0x101c1ba826b0132 0x21e424781b31066 0x211448442218442 0x17c2147c32501f6)) (q (w 0xa4e29c853f08fa 0x2cda1bac973146d 0xa4c04f44078d0a 0x63c3b380990ba6) (w 0x88444381b31066 0x26611088870b0e 0x33a204fc38906e9 0xd320d9c26b064a)))) (q (q (q (w 0x4aa110c8d1121a 0x3342149c0f3018e 0x15942bd40998132 0x1841d5437587c2) (w 0x26604c886887c3 0xf7a26ac26b0699 0x15da29cc0f301f2 0x28da118c57b0462)) (q (w 0xf142be453b91ba 0x183c23e8c16878b 0x38e03680e28a7b 0x229fc02706fd) (w 0x8d42be458783ba 0x162e1508a18846b 0x188607480e10d29 0x197a0a6c14d0699))) (q (q (w 0x182c4a642338466 0x18e435684708e83 0x1ab607080c088e3 0x1d9e18b847d15e5) (w 0x3aa3c5c30b180d 0x1e5e5948b2f005e 0x208a01ec03d0405 0x15dc45247c18c16)) (q (w 0x205459488988fcb 0x7d406f86ea9003 0x3941848af29037 0x20ce07289369047) (w 0xd7a0ddc1bb0401 0x2ae2422c30b0c1e 0x7d4276484f8132 0x21e62ca89ac90d3))))))) (q (q (q (q (q (q (w 0xcbc19981ab0459 0x221e04c82d105a6 0x6e00c801b040d 0x224e043806300a5) (w 0x133244ec3290bfd 0x21c02948a78aa6 0x1d4c18888089157 0x1e4423e8748915f)) (q (w 0x1e845968838918b 0x1d92471c0990fde 0xf247cc88508fa 0xdc10140398072) (w 0xde01c842b0076 0x114423883c90789 0x6ac167403986ea 0x77c26e403b835a))) (q (q (w 0xdd608786aa807b 0xafa1e2c517098d 0x154c0e843c981fa 0xf1625f83c488a3) (w 0xcc2116c0990459 0x26438643318132 0x18b604c862c88e3 0x1612386c0991385)) (q (w 0x2642ae45858132 0xc1604c83048abb 0x25fa483c09913d9 0x2644f5490d8132) (w 0xc3604c830c9287 0x26221bec09906f9 0x26453449558132 0x25fe04c8a6a92e7)))) (q (q (q (w 0x24ca4c4c099153d 0x26453849338132 0x270e04c8ad6935b 0x260a4f4c09915b5) (w 0x26456749838132 0x27b604c8a2693d7 0x2bba004c0990011 0x26453049f18132)) (q (w 0x24b604c892c9433 0x3a50fc09915f5 0x264009400f8132 0x288604c8a6e8027) (w 0xd0a142c0990509 0x2645ed43438132 0xbf604c82fc944f 0x2f8a51dc0991575))) (q (q (w 0x2644854a4b8132 0x244604c89109217 0x324a527c0991839 0x2646244a618132) (w 0x123604c848c94d3 0x80a04cc09913a9 0x46c16649d5979e 0x29be135857c94d7)) (q (w 0xc2c538cb7513e1 0x2a7e06f86a8950b 0x2ae600480130d91 0x1aaa55dc56113c9) (w 0x3c36c4acf8026 0xaca56bc0090026 0x7f256dc1ad0352 0x2e145474aef80ce))))) (q (q (q (q (w 0x24009869295f7 0x1dbc2ec8c78965b 0x9c4518890b125a 0x2cee18588451226) (w 0xd7c1ad832f1215 0x27a44858a7a967b 0x5d253dcb3d05fe 0x2dae08480951846)) (q (w 0x2e5e3f680d50e59 0x2b3a5e7c51b18a1 0x197a567c009001e 0x1fe2177c2ef05e6) (w 0x1bf2179c73901aa 0xe2c2154bdb8332 0x1d0c06a880297c7 0x1c8406b872a97f7))) (q (q (w 0x35439d40d7938a 0x1ec2ac4c078ff6 0x304e0af85f700f2 0x2f3a5f1c10117c5) (w 0x28141694bcf838a 0x2340514a058356 0xe0c6068854982f 0x9d4140822c983b)) (q (w 0x1e409d822c9847 0x30a6182815f02b6 0x8b2624c1c513a1 0x304a63cc33b0672) (w 0xac415b85a1038a 0x20cc3e74c13862e 0x2742641c7d10e9e 0x24c0294c85837a)))) (q (q (q (w 0x28ac396405383ce 0x38407486e69457 0x13bc3804c8b8e42 0x19c037806d0e2a) (w 0xdd61ba88209927 0x20fa656c0410419 0x3c5964cb18542 0x2ae60078ab8965b)) (q (w 0x15ea65ac32f0459 0xa6441f45638ac6 0x20c2d08914996f 0x57c1588c13037a) (w 0x299a48ac8bb056e 0x183c59d4c1383da 0x6a459787cc9677 0x29ae0f58a6a9977))) (q (q (w 0x249a65ec31f02e9 0x24e2660c30b14e6 0x331618a898318f2 0x331e03381090265) (w 0xd6c1af827d0661 0xbfc48589c284fb 0xccc65a4ccd861e 0x33465ba8b3a996b)) (q (w 0x274266ac5c7156d 0xddc4d74cd79306 0x45408d86ea935f 0x31c06983de99b3) (w 0x226449b876087bf 0x33766628c4899b7 0x1eec45189831891 0xcec49c4cdf911e)))))) (q (q (q (q (q (w 0x260c127820c99c3 0x7bc28d821299c7 0x31460e28c5099d3 0x171c6068a59193d) (w 0x182c20484bc993f 0x31e44e5822c99db 0x33be4f4835a9397 0x1eea678ca5b084d)) (q (w 0x1c2267ac1ad107e 0x9c41864cf7831a 0x1e6259ecb3d12e6 0x2e9a67cc1a9131e) (w 0xac4501890718f2 0x21625d3c2990b86 0x13b267dc11b022a 0x13a23cdc5210f36))) (q (q (w 0x33c3a24cfd94b2 0x45400a4cff8ed6 0x1db40cb888c9a03 0x1d240cb87829a07) (w 0x1a9409484289a0b 0x1d2406787229a0f 0x10a418f88d49a13 0x280c44389ea9a17)) (q (w 0x185459e4d0d8532 0x1f2e3e589429a1f 0xcec63c89071909 0xab61568ce2990b) (w 0x4140878ac90ef9 0x2e9c0e18ab701de 0x2eb467c898f120e 0x2e9e2e1829901ca)))) (q (q (q (w 0x32141278cad0249 0xa6448381e5059e 0x1d2c63c4c858b86 0x32b63088c628e97) (w 0x2cc001810f01d5 0xac44c189f499c7 0x2e165c287a093eb 0xc1c4a18cb51271)) (q (w 0x1f2e14c87ca9273 0x8523e1c6070f85 0xfbc1168281199e 0x233c41e825d14b2) (w 0xa7c2d282cd0a42 0x2562688c5c305a6 0x2f7438e498b9316 0x98c13988a11162))) (q (q (w 0x31a461e8a350a4a 0x338c3a280eb024a 0xa642118acd0166 0x262a566c1e50ef6) (w 0x262e450878f0712 0xc5c5668cb7198a 0x20dc3e48c491306 0x22d444b81c5165e)) (q (w 0x30f63bd8cda959b 0x225408d8c6f013d 0x1f32637c88f0d2a 0x7146248c85062e) (w 0x331629089b2990b 0x32b46378cdb8c0e 0x1e140c5888098df 0x226434a811b18de))))) (q (q (q (q (w 0x3a40708423190a 0x1882637c149187a 0x6ac0f589071892 0x31bc689cab705a6) (w 0xa640a48ba7187a 0x1b0426b4ba78b86 0x31be63e85610d46 0x225430382e70372)) (q (w 0x294c66f4d159132 0x31a40eb81e503da 0x2cc30380eb1166 0x149c3bd82e70886) (w 0x34560778cad1a2a 0x1d8468bc1971101 0x111a68dc5b91a33 0x345468d877b025a))) (q (q (w 0x16d42dc8acd0846 0x33743c64d1d8b5e 0x340a66ec8951166 0x337429489a3195a) (w 0x1b0437a895911a2 0x75c0d5838909b6 0x2adc169831f19be 0x2e9c68e8cb715ca)) (q (w 0x16e456685c30532 0x2b625d3c5af0b6a 0x2204310848f1a16 0x38421180ef190a) (w 0x30f46898149187a 0x18862e182990292 0x123c44a856111f9 0x23f644c88811936)))) (q (q (q (w 0x343c5c58d15110d 0x149c48088990f6e 0x16bc25688ef05ce 0x24062e1829903fe) (w 0x2cc09686210f2d 0xae444c882d1002 0x20064c188388c43 0x1c63487cb03ca)) (q (w 0x2cc0968c8501d6 0x1884293877b1892 0x2002310c5c30846 0x6ac47e8c491272) (w 0xb4c18f8cdf03ae 0x188465b8ae5156e 0x170c14c8ba71202 0x16bc2da85b9159a))) (q (q (w 0x17ec60187fc8c43 0x7044e4477b946e 0x25bc60e84269003 0x1fe4247877b0de6) (w 0x149c40182e70c0e 0x201440387fb1936 0x16bc2da85b90c42 0x40c08488588c43)) (q (w 0x24062b484e891fb 0x24e6205840f0f4d 0x2fca566c275042d 0x5fc3c74ba78c62) (w 0x30dc2078084983b 0x9cc0f480ab0146 0x30de4c18315011a 0x33b261ec4a30f4d)))))))))) (q (q (q (q (w 0x2dac42c4c698946 0x10a2642c0df01ce 0x1daa600c48f1802 0x3376230846b1256) (w 0x83266fc0fb1801 0x71438e8c9304e6 0x1b442c4ced912e 0x2c72681ccc70266)) (q (w 0xe145f34b1d80ca 0x182c11d4d0b87c6 0x75c52988a09a1f 0x260c38e8ced186e) (w 0x14942644c378f92 0x31f44504ced8a8e 0x283618b8a0c9a27 0x5d268ac5530459))) (q (q (w 0x14c156839907da 0x14e4c181e70126 0x834156c24f02e9 0x12d411681e70126) (w 0x34762fb85f50aa6 0x11e42588c850f4d 0xabc2d08d1d08e6 0x19c674805310b6)) (q (w 0x1f2468180e710b2 0x14e0e28a0d09de 0xdfa642c9c90459 0x64c61b43d387a6) (w 0xadc54a8ced1162 0x3bc47e80e700da 0x28343b5842300a6 0x2cec41b8897038a)))) (q (q (w 0x3fc56440538f92 0x2cec41b80530f1e 0x3212029c81f0f92 0x9344c1885b1522) (w 0x111242dc213042e 0x1daa029c42300a6 0xc2c18b8837031e 0x1a9468948fd8e8a)) (q (w 0xafc26586690a36 0x20dc2a8832506fe 0xa740758a8b191e 0xadc54882af0b42) (w 0x7142da88b511fa 0x1d1407d85b9112e 0x186f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,10920940892388331790341),(20,8154397711225463095432),(27,103374078517964623246032903),(28,500916249433730844350698202408922258997276),(29,135252682399907),(30,108202919607636518030991401),(41,5132063702996161440887772566814807),(76,1040433780048076967),(77,1121523314164293729),(79,62129319952471),(80,23690199102),(88,1932058535269662739),(90,67102467358087024028598414),(94,100067639189659),(107,810733705034899477),(109,163423802254450953630540414980),(110,6235715655576511996049),(113,761194658957279365),(131,3800466176181140906009),(139,968373436358566035),(159,9224371956933029240979),(162,1107989974220185766),(166,11806208975237974040597),(170,9335065917328211591316),(181,62871189992352237745176712),(196,86871888756833),(209,968361341327933576),(210,20871757886),(211,15906414724),(217,4169428067157797052441),(218,207262103035942),(220,1121524411662123108),(221,49187358565167906820731697376048496644),(228,4169428079252424957977),(232,810742502202318980),(233,1026915284316102788),(234,1026919682631049348),(251,819750800968704134),(252,1860047126223708247),(253,1035923583082487942),(254,1035927981531652230),(261,60480052535383),(268,307041168527758110209454997532),(272,4169428067158266970160),(275,1585329197751697495),(277,1121520016099434630),(278,102266259734690),(280,13577312605488242360365),(281,14905446626656816316453),(282,111225344837124888237309997),(285,9445872513900143747292),(287,71335183677961894706446504),(296,68009752131199995640766599),(304,71937838568131166416920721),(317,8892267488468435869836),(318,9445602263832808669343),(322,1085473625552068770),(327,423386198091161625),(328,74357129229051205103435935),(329,10330568541175852195848),(331,8855301951524280041616),(337,92368640614409),(338,837769598330101906),(342,8191151602079024464014),(354,3210048754887929675798),(358,104465886920854),(362,99517413433477),(365,1878035133500973082),(367,66498963570875804693971084),(371,140754200363191),(373,75564874335441879278280861),(375,14905446628856040955950),(377,8264952076524132671509),(379,1026918033095172228),(382,9445602249538486378641),(386,1139514621251829917),(390,869298643609600157),(405,262470492037476332793527459884),(408,869299742987010207),(415,105565935550622),(417,1139543209829392546),(426,227056064118871),(432,548888),(434,9335137994716412084412),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(442,76167972019532010070442038),(444,11953940565911115702276),(446,68009604521225754697244822),(447,13691822212),(448,15302434948),(460,126458200178887),(461,117661570228358),(466,1491011),(470,15053020595190753755202),(472,923326993851793540),(474,999908531435200647),(475,932334193106534532),(477,623979815102177205570130706585),(478,986377388634980484),(479,1661888742619406423),(480,119860593524899),(482,1085497268072390852),(484,1396163717401862163),(489,14832672900),(492,77380587620352029118341288),(495,15089819494548301324294),(496,12101532530699741241369),(497,227056735150159),(498,1544795152307773510),(515,13614165544744058691609),(525,77380144848956864486310063),(526,119861130453138),(552,76473302878739515617616004),(553,1891563526716874778),(556,67707742001203571594477591),(568,1040435979809554582),(577,138553499295900),(578,62871669684270893469147278),(580,119687567288493311217205314),(582,75262642858011976906588310),(588,77682819084263437972709545),(594,9150589481488032718968),(618,11806425149670295044137),(619,1612349146718330967),(625,5838921759),(626,131404995559591),(629,1071984270166769830),(631,1031423831812808851),(634,1697913688730034217),(644,89464680070542517336350758),(665,71335183677961894102401192),(668,15089828501747556081668),(669,227056735281246),(670,1139540463197888669),(671,13691822217),(674,307042076661112988414421516332),(684,1080994217999302828),(685,1135039063399170220),(686,633901471333153050184327233708),(689,111225344837137533896097839),(695,131957436235950),(696,131957436039342),(697,77380144848956866029813934),(706,636377351706831180215142916232),(707,122406174453919455710953476),(709,63475357754257671850197139),(712,76473745654667421699965096),(749,9076816018191838306482),(750,138555311210682),(769,508963389050642494),(784,6752269496495165317172),(785,138550545711189),(786,1787965337157812228),(787,1153027620096827559),(788,14352044320389790793794),(789,7748447747163028619411),(790,74355690229871275607769236),(791,9335160511064878760114),(792,1544791853705510950),(793,391851654179504150),(794,3547447),(795,16912121909),(796,14794766178158820032578),(797,135802303979684),(799,3449113),(801,3514649),(802,3547417),(806,188022998622230),(809,3449129),(810,3481897),(812,3547433),(813,15033098265),(814,9076667379610442522774),(815,1819512527466643500),(816,2548009),(818,3449143),(821,8560320698774472663204),(822,1878052727834763290),(823,8117436686676624883865),(827,3547457),(828,999899734335545494),(830,3252549),(834,3023177),(835,3481929),(836,2941257),(838,10920940892388331913241),(839,14610298737421724516418),(840,15906414729),(841,756685010740740136),(842,1026900988382969956),(843,80273342496852),(844,28413151353713249686683668),(845,1535784652907249672),(847,1044961022799618212),(848,10200981528),(850,3514711),(852,864771401797632064),(853,1134987379439861884),(854,63475284052849770200481939),(855,1080944183911415920),(859,194070111068215),(860,963850593599782998),(861,8560329674634894049415),(863,3449191),(864,3481959),(867,9076766464300138512543),(868,819735405523927094),(872,3481969),(873,968374536138596406),(876,1035908187637710950),(878,3449209),(879,118209782243481),(883,684627416702812184),(884,3416445),(885,1008886589873487968),(886,7674638263315883761806),(887,810728206269186100),(896,657604719426961424),(901,1720428389808480311),(902,9445602257235269116061),(908,4464580496828169379881),(914,8523364128893101547655),(920,9187550532977523703905),(921,508966136084504593),(928,9335178533710127866013),(933,3874408230946910919270644692721797),(939,10921224649951651635208),(940,7084373967159050666048),(947,76472970819332340091953300),(951,1031430430090764457),(957,945861454095721036509874995252),(958,711649014467035166),(965,1139514621720789020),(969,131406002446470),(971,76471679358095995268432018),(973,616568497025439369822693802118),(975,761192459732680839),(977,8412530547011919970441),(979,1117012568181407864),(980,7674633757517367353480),(982,13577880060690827116624),(984,14094433995630274420823),(986,1107989974488637606),(988,633901773527669423098173825172),(990,131957435777167),(992,9335137994716411764893),(993,9335178538108174434461),(995,8781695141208258961583),(997,74356059200793093166407842),(1002,119860593524820),(1003,815235655193903188),(1010,111230030337156604477898832),(1017,9150409303414520447096),(1024,9335097462319832473769),(1029,70126147096801536703266948),(1030,1396163717603188767),(1037,4685791270896170439204197865914464),(1041,68916889154720540321357977),(1042,8560329705973257527462),(1049,1139511323186667673),(1054,8560329705973257527465),(1055,1040432131183288470),(1056,238048428613654),(1057,1585388571379613776),(1058,1139534413736353968),(1059,707149264137011284),(1060,623994626029937016361509421204),(1061,8301958157414907936913),(1062,77380587633869427754893516),(1063,76473819180408546650243222),(1064,1867897),(1065,131957436039345),(1066,1035926876180766772),(1068,1116972980930379896),(1069,626467786025364097802358243464),(1070,1080990366486618164),(1076,74357498236005667501957255),(1084,14094442976437827977310),(1091,9076667379610442629270),(1097,59847953106113079178043527),(1102,210013029621815),(1107,9335083949869669654692),(1109,59847953106111429574983815),(1111,9334903781686459678748),(1115,188023401332823),(1116,1107989974220185750),(1117,846776247090651269),(1118,210013029589023),(1119,4169428079251954999304),(1120,869294245831483545),(1121,3383639),(1122,8302030215556687446044),(1123,3800452665381587591190),(1124,3383607),(1125,154485544902678),(1126,436879402975092761),(1127,1071984270166614182),(1128,210014305050686),(1129,3800421122591070298132),(1130,23019110462),(1131,1337626268631859208),(1132,423386197889835039),(1133,13614165527149926465544),(1134,3383679),(1135,689133764974657566),(1136,12885426229),(1137,475422778704764485921533329460),(1138,51682885484566),(1139,14362001461),(1140,8744567407048492089396),(1141,1067421288924741716),(1142,1157564209166024768),(1143,1157562001754161216),(1144,1139547611097506012),(1145,3137889),(1146,27716730942),(1147,21542715454),(1148,1139532208941039644),(1149,1080994217999302833),(1150,9335169497920617775224),(1151,3416405),(1152,74357830281905344559308966),(1153,3514721),(1154,9445872508949925167261),(1155,851279847053607069),(1156,210013029670967),(1157,869296994543542434),(1158,76171182117838041390874820),(1159,135802303979668),(1160,5192923329041194566386265514852509),(1161,1153054008711545001),(1162,626470203544993465528732590228),(1163,163281637924902),(1164,14130714927699797540944),(1165,3023207),(1166,9445872508951536042172),(1167,1153060608666992819),(1168,262470492037476332793191841836),(1169,9076622340864785694855),(1170,103366241001619),(1171,9445872513898734166197),(1172,59848580340445931772117127),(1173,9445872513898734067869),(1174,77380587498732848208527522),(1175,689132662241525788),(1176,1720437186975481918),(1177,105015844151461),(1178,8781695141206178586793),(1179,1139511323186667668),(1180,9150598490336890331256),(1181,8892375584755768656008),(1182,127554691555464),(1183,3383655),(1184,77380587593335931865440464),(1185,869298644079460514),(1186,9335052421375286984858),(1187,67708037108554362927185950),(1188,24764071998),(1189,8560329678483520290951),(1190,9445872513899069612189),(1191,8560158544446727987336),(1192,227055460081686),(1193,968374537145335958),(1194,76471236595698683505442950),(1195,1153060605781213341),(1196,210012559908895),(1197,138550545940504),(1198,170428664832038),(1199,227053513662502),(1200,106115489980583),(1201,1157563658806239297),(1202,67707742001203571594543246),(1203,188022998622278),(1204,194070312575046),(1205,86871619936321),(1206,13691822245),(1207,3449175),(1208,3137879),(1209,9445602261084499361949),(1210,3449161),(1211,31435650401719606072344584),(1212,77380587593332632860598448),(1213,51681207705638),(1214,83572547723273),(1215,9445818439364976591007),(1216,76171182140357687318487176),(1217,1139514621721690274),(1218,9187334333253817720985),(1219,76473745654672370307825840),(1220,9445818439364641202338),(1221,9150620975343705186369),(1222,14362542177),(1223,100617461989524),(1224,138548666343448),(1225,15033630807),(1226,10201342039),(1227,125354526810136),(1228,936845489248256009),(1229,1139531116677685405),(1230,10201571352),(1231,1108009767241474203),(1232,9335097462319832735908),(1233,1139547611433148648),(1234,1724931989905834064),(1235,436899746758975519),(1236,1040454673118060696),(1237,85772108734599),(1238,9445602263832338882705),(1239,262470492295739758674184388614),(1240,1139511323186667653),(1241,140754200363239),(1242,10920940892388331929625),(1243,16912449589),(1244,423386197419933718),(1245,3514697),(1246,2695465),(1247,12080619572),(1248,12080619604),(1249,9445602257235940229279),(1250,810733700538114069),(1251,2433305),(1252,9335097462319832473764),(1253,549700692219197857197899096214),(1254,117658348167263),(1255,824258248953725061),(1256,103366375415972),(1257,188029843808343),(1258,732917933985560745725237952520),(1259,25637150830),(1260,12101573072442370629640),(1261,12101573072442370629657),(1262,1031427681043259565),(1263,8892267487367984693388),(1264,10920981424784978264089),(1265,1085494515534733448),(1266,111225344864159681416273961),(1267,131956697014313),(1268,1139516821281816738),(1269,74356022280282247196229780),(1270,9445602264933125603473),(1271,138553766936661),(1272,77380587534764394274947234),(1273,75566055071195379098968221),(1274,475426707971995715189270085780),(1275,125357211164736),(1276,1396146123605008409),(1277,131956697071701),(1278,103366375415941),(1279,756695457309204614),(1280,1139547611433074881),(1281,99517749108884),(1282,74356833937019841216233624),(1283,125356405981269),(1284,15302295637),(1285,105565196558400),(1286,1139510222534189209),(1287,117659824472149),(1288,100067638419510),(1289,85768417214529),(1290,105563586043929),(1291,105559626514457),(1292,9445602263833748193425),(1293,7674534665130284777605),(1294,1134992876326625345),(1295,869296994543485073),(1296,9445602259984048185489),(1297,1130533811484336284),(1298,15301845076),(1299,7121298999747663904913),(1300,15301509173),(1301,6715317487940734992405),(1302,633901773896626827518304231602),(1303,702645114888167556),(1304,1153060604975915181),(1305,12101573076290661326865),(1306,1040432131183337631),(1307,210014305050718),(1308,34156213156235533949059120),(1309,9335065917328345809041),(1310,24092983358),(1311,495447641896239126),(1312,1121531563320606945),(1313,136905372786913),(1314,105565935476894),(1315,1121523316177813670),(1316,963857191877664901),(1317,7121303503347090104497),(1318,1026924081684324520),(1319,76473265944715673285705885),(1320,13208377720715449253926),(1321,508963388580478998),(1322,1107994922022486151),(1323,74960337616136971368841336),(1324,131957435981998),(1325,1544791851490902024),(1326,9224493560170953719986),(1327,125352446599252),(1328,1013429776952729733),(1329,15200626083974682902576),(1330,210012559826975),(1331,1040435979809603750),(1332,7121289985950399873183),(1333,855784545857036423),(1334,1153027620231045287),(1335,111225344855152482161532969),(1336,77380587534764394744815784),(1337,138001327235220),(1338,1040432131183132807),(1339,9076838520244908998831),(1340,626473226044032464684051505287),(1341,9445872482560169549986),(1342,210562785665046),(1343,103366240837765),(1344,2064505),(1345,9445872513900143747260),(1346,9445872501802294223016),(1347,131956831281236),(1348,1896075923242672166),(1349,9335178524911887360157),(1350,9076843046387410083975),(1351,9445872482560035274900),(1352,124807187701924),(1353,12101573076290526912520),(1354,124806717800596),(1355,16644022392),(1356,8892371100950437871782),(1357,8449626707038779580580),(1358,12101532530699741241361),(1359,58035117751989548841205824),(1360,9445840957362778030255),(1361,9076838516396282527879),(1362,1153054008711487661),(1363,3800421126440300625942),(1364,8855256897381701705751),(1365,1116979577060253751),(1366,8191210148874180280465),(1367,616563055420211393316076634262),(1368,9298023808193663434908),(1369,1031423832416747653),(1370,1108016912255041711),(1371,1107986125795221654),(1372,981897982156128310),(1373,111225344837137533896237097),(1374,1040435979809603759),(1375,1040435979809628310),(1376,1080943079768596521),(1377,9076816013242291151026),(1378,855784546394038422),(1379,77380107761785892322017296),(1380,47833118138390),(1381,8855301943827497287845),(1382,8892375574860164006024),(1383,1135026966690889852),(1384,8855121781692070961176),(1385,1080943081043664937),(1386,792725353370058887),(1387,1035947774888738918),(1388,1121500773102297223),(1389,12148039828),(1390,9076870068535266418886),(1391,1153027619761283222),(1392,9297978755151536250903),(1393,125355601207437),(1394,1121500773102297238),(1395,1612345298226176038),(1396,64986515114354796263473287),(1397,860283745827127432),(1398,103366241173637),(1399,69519950026403262925840521),(1400,68916889132195395157598356),(1401,68916889132202542184505492),(1402,12101573076292473487368),(1403,77380587534779238151790760),(1404,10921224649951651635236),(1405,9445872482560035160092),(1406,4169432591648816554025),(1407,6678428501746964791380),(1408,16644866132),(1409,1657386792460812336),(1410,9445777906967457898660),(1411,136354743648341),(1412,2031844),(1413,968380035039142047),(1414,846776247694557221),(1415,8855513621256522236069),(1416,10921089541962830520356),(1417,1153060607593251003),(1418,1720435537305067551),(1419,981897982156210240),(1420,9335097462319832539309),(1421,490277453827749954677296398471),(1422,53199119397688945929232519),(1423,16913301588),(1424,103366375415956),(1425,1139542110049312935),(1426,508963389251969086),(1427,869298644079050780),(1428,1139516820879220884),(1429,18858582120),(1430,981897982156013608),(1431,1139516820879220900),(1432,77380587498732848476881044),(1433,77380587498735597255950484),(1434,25636462686),(1435,12101532530699875459097),(1436,108312969494662),(1437,9335065917328211648674),(1438,9445602261084029599901),(1439,16644833305),(1440,125356473065497),(1441,968378385771700374),(1442,1697914238821498888),(1443,74357830281905344559374511),(1444,981902380337037398),(1445,16643981413),(1446,9335169515514481582200),(1447,1139540462862303419),(1448,292766964819296278),(1449,74357719596934553157623974),(1450,89464348038150891455676424),(1451,9445872508951535780027),(1452,8412562074958963245224),(1453,16913301589),(1454,1477288986652753928),(1455,15302393920),(1456,564558693400977921058842935454),(1457,170428664832022),(1458,227053513662486),(1459,2941239),(1460,28991930430),(1461,549711271537546043973914738823),(1462,27716862014),(1463,163281839251494),(1464,8560329682331811217544),(1465,16107995248),(1466,12617949347),(1467,16912261204),(1468,2064612),(1469,923346238124040346),(1470,609136625549340423124380074134),(1471,125354795245596),(1472,125357211263001),(1473,9445602259978812637200),(1474,99516741582876),(1475,125354929463326),(1476,8892267488467496321164),(1477,9334921796642577686697),(1478,125356540076086),(1479,15302311990),(1480,1080983771162443888),(1481,5132058759699407531524040141357188),(1482,609136625549358428175966994566),(1483,6715425574331791884309),(1484,9445872497403442208916),(1485,14362124374),(1486,11474343210751126437896),(1487,15034138649),(1488,131957436063918),(1489,1008928925903593630),(1490,936845489248256133),(1491,31435871731111196889497625),(1492,138555311210687),(1493,119861130453143),(1494,846776247694631065),(1495,8412530547011919970436),(1496,8892375604550803300525),(1497,9335119980314076512296),(1498,140754200436967),(1499,31434358953969869062979620),(1500,9187302805307445731481),(1501,1062977070912282788),(1502,1153058410315260133),(1503,707149264204210309),(1504,1121526065091354820),(1505,1121523316177797229),(1506,6457112614357020278920),(1507,9187519006128649724039),(1508,1153060607526084765),(1509,1139547611433148645),(1510,74357424264358147300638888),(1511,1040457421158785193),(1512,609123930057148854216512536616),(1513,1121527164602982497),(1514,1153058410315178213),(1515,140754200355045),(1516,4169450606599632306256),(1517,702640711069302809),(1518,4169428079251955064849),(1519,12101573076290526978065),(1520,227054990180374),(1521,188022327271431),(1522,1035925232349929606),(1523,1855540226450571272),(1524,8191210153272226791559),(1525,1031424932129906845),(1526,1031423832416821381),(1527,9076622340864584441991),(1528,1139547611433148585),(1529,1540278906014588953),(1530,77380587593332633128894628),(1531,13577871053491303743536),(1532,1441249191900201020),(1533,8855247886883912065045),(1534,1139547611433148647),(1535,15385021453371428806681),(1536,436896996973273110),(1537,1121523316177100897),(1538,1139547611097202752),(1539,8412526029114077519893),(1540,188570405363734),(1541,9335178538107838931125),(1542,1040457421293019305),(1543,25233924209),(1544,1031427680908943508),(1545,1040435979809603753),(1546,86871083065409),(1547,6494042131301458346120),(1548,1697904892972556313),(1549,9335178527112722751676),(1550,1116979577060335645),(1551,981897982155882520),(1552,9335178538108174377117),(1553,1085469776657326242),(1554,761192459732680849),(1555,131956831363177),(1556,626464157218677831915835392145),(1557,74357461301979076927676551),(1558,1860034479021023257),(1559,9335137996365948010660),(1560,8560320698774405283972),(1561,9335097462319832400004),(1562,31435281358738545006813192),(1563,41210631859678590631454524131397771319),(1564,8191210140077684539527),(1565,31133418915278655752429609),(1566,74961702855362755492569208),(1567,1153060606586691772),(1568,9335174003719268483220),(1569,8560081976655523029127),(1570,815249400700018821),(1571,74357129229057803783684231),(1572,1031427681043259561),(1573,20871848040),(1574,14832672933),(1575,8707908163813708112069),(1576,8560329707622390735017),(1577,1441187618913443888),(1578,8449626711987856973988),(1579,1396163717603188761),(1580,1135039063399170237),(1581,1860043827621445670),(1582,9335174030110970650850),(1583,210014103412791),(1584,170434436251703),(1585,1153058409979240617),(1586,9187509969790390550692),(1587,1031423832416788613),(1588,9335137992517053178015),(1589,47833118138393),(1590,10330568524683177787400),(1591,508963939410436118),(1592,210014103674967),(1593,9445872508950931742893),(1594,633901773527669425847288438932),(1595,1400679964231917606),(1596,860288145685758111),(1597,8560113501852780404871),(1598,188023401275414),(1599,131956697145449),(1600,1117018061712441476),(1601,76470756885714495001133084),(1603,188022327271455),(1604,138553498476640),(1605,6678405983748827086872),(1606,215421516141055859897210675204),(1608,210014103625815),(1609,6678482547141717557264),(1610,77380587633869427217891501),(1611,136894969708568),(1612,1157562001754292308),(1613,1139547611097129129),(1614,74357719601440899416244374),(1615,8855477612800871088297),(1616,34156213156237184156024880),(1617,13577312605488242499632),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,1044931881915957381),(1621,8560329705974398263431),(1622,1121528813467394217),(1623,10330559516384411435016),(1624,1040432130579153043),(1625,68917036841276866993496089),(1626,869299743725289634),(1627,1040432131384615062),(1628,505136361888344150899965427844),(1629,869295345544487036),(1630,999886538518151231),(1631,8707908163813707972805),(1632,9445872497404247711892),(1633,9076870067985174806567),(1634,140754200354985),(1635,761195758468890759),(1636,1071983720276615337),(1637,1720492716003696702),(1638,77380587377136207488368799),(1639,117661570228361),(1640,9335065917328681509033),(1641,89464348029142593159110664),(1642,1040432131384664214),(1643,9334876759546322518178),(1644,8264965591174996852832),(1645,1139547610426384553),(1646,5192923331761720157141988404863061),(1647,436896996973273113),(1648,824254950418931862),(1649,824244503850426503),(1650,227056735281214),(1651,89464348038150891925479432),(1652,8523427179288220205191),(1653,1950072384023330824),(1654,9335137994716478775460),(1655,9445872482560639352994),(1656,3837346153530013548552),(1657,74357424264358147099312296),(1658,824251651481321574),(1659,864770297587539993),(1660,100616253898804),(1661,9150409306713055330424),(1662,609139043437913678974176051366),(1663,9150287705672744869909),(1664,55314223014629288371585052),(1666,1008893188419100702),(1667,1932095923027124245),(1668,5829873772402676318229),(1669,4169432582853730361352),(1670,9076622342513583374484),(1671,9335178533710396661980),(1672,616563962926232836933973983382),(1674,9335119980315284979874),(1675,1026943867054202909),(1676,1026943870812586049),(1677,1026943870812463169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695793,get4 s2695793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c428d8c6f1141 0x2a440188ced0996 0x3ec0e288fd056e 0x207c61b85af0e8a) (w 0x16e444b85b5116a 0x108c02984490b5e 0x16bc2dc85b5116a 0x40c36440538c42)) (q (w 0x2b362948acc91fb 0x30de03680670d55 0x241c116829b1759 0x3216663878498df) (w 0x175418e86130ab5 0x166c14d824507aa 0x2a5415984cb0992 0x323e0e285271822))) (q (q (w 0x132c681c1a70991 0x39448382b69a27 0x3f431284889a3b 0x31f4213837106ee) (w 0x1b0c47f86a50842 0x228c1c484db0d7a 0x39c355803519d2 0x1db4647846b0186)) (q (w 0x75c126888d1a3a 0x30dc10b82130886 0x226429381c509de 0x16d42dc88210f9a) (w 0x12260298621074a 0xabc14d890b06bd 0x1b0e185860916ea 0x223a61bc4431a2d)))) (q (q (q (w 0x20b235dc1b90d76 0x110c44086c3032e 0x1b0e2dc8a0d0ec2 0x13a43cd82531885) (w 0x31bc5d681e90b4a 0x14840de81a9062e 0x323e2af84e898df 0xcb46424ce98bfa)) (q (w 0xa744478695164a 0x108c18b8bad18de 0x225422188810386 0x25a41134bad97e2) (w 0x89a637c89512d3 0x1824416848f0d6e 0x31bc1c481b90baa 0x6e65f8889508d6))) (q (q (w 0x6e43b080e51759 0x1d820dcc4431102 0xc2c18b882d186e 0x181451046b7921e) (w 0x1e1444a882d0e2a 0x5fc4b48197032a 0x1d84221888108d6 0x223c1c486b701ca)) (q (w 0x16e440a81b90b7e 0x14c31086c30352 0x17ac26446b78912 0x216a361c2b7152a) (w 0xdfa42dc1c5127a 0xdb461949699342 0x13bc42d806d00ce 0x14c35b8527038a))))) (q (q (q (q (w 0x14a452044898912 0x29062b0820a8d6f 0x25c663e897111a1 0x29ca5d6cceb0d4d) (w 0x1d84619cc21062e 0x20b261bc0c3019e 0x30843b08b3b031e 0x158444a8bf10b2a)) (q (w 0x181c662888f0f6e 0x31f435186c109ae 0x3ec3038cc5111e 0x16e440a873b088e) (w 0x14c310842316b6 0x1a442644b3b8912 0x12fc6288cc50b0a 0x156a348c1c50a4e))) (q (q (w 0x166c12283d50d6e 0xacc15b84cb0992 0x2d6e0e28527152a 0x132c2648031034d) (w 0x1b0437a88d0834f 0x158439784d7064a 0x3146396873d0e86 0x2082637c5b51145)) (q (w 0x1540954c858b6a 0x1b0426d81d70426 0x2fcc35386a30c8a 0x31bc1c48c8501f6) (w 0x185406181c518a2 0x69c2cb86b70baa 0x1a440e2852716b6 0x166c0d382b28d23)))) (q (q (q (w 0x181c34846b78b2e 0x71435b85d5088e 0x18842118b3b0a4e 0xb12029c48900a6) (w 0x83a1c7c38f03c6 0x1cc44c18b2304a6 0x8b2244ca95056e 0xac415b829b037a)) (q (w 0x223254ac9070d23 0x9fc58e4b3b8b6a 0x2d6e2dc8880963b 0x182460585950ba9) (w 0x11d423d80129817 0x14c2da880698a3 0x345e2dc87fa99d7 0xe841fe8293135d))) (q (q (w 0x15840f185771922 0x131c2a088e914a6 0xa4e26080fb06de 0x135c2af894110b9) (w 0x165c14983a307f2 0x1bdc68b85270baa 0x191434386c10da2 0x2fcc35386a30d4a)) (q (w 0x1ff442a84430e56 0x1fb41d28607198a 0x201467585df0c42 0x345a149c5af00a6) (w 0x71c1e9494180a6 0x2f2c2cb8ced098e 0x177c40188e911e2 0x2d2478c5270982)))))) (q (q (q (q (q (w 0x15c468fc3f307ea 0x33143ba81e90c12 0x3bc07f8a4717a6 0x259c214838310aa) (w 0x201447885750fda 0x135a690c48f0b5e 0x1dea691c7fd10ba 0x3484352877b8dee)) (q (w 0x16bc40288f1091e 0x1fe467586211282 0x1fba029c0530526 0xa4e3f680fb1802) (w 0x296a310c40b0105 0x30d24a0cbe30716 0x25041ef83ad070a 0x25061bf890c870b))) (q (q (w 0x13241e581c706fd 0x149c2f8859d098e 0xf961f2842694b7 0x30d60778ab71305) (w 0x1752675ccbb0f41 0x348629381c50d6e 0x33b4036806706d9 0x714277852510b6)) (q (w 0x304454881a69a4b 0x301418589129a4f 0x2402694cd2113f6 0x16742ec822d0132) (w 0x30266048c7c9a57 0x17cc1ad85530661 0x34be2de80529a5b 0x3442698c55f09d5)))) (q (q (q (w 0x66438e4d3383da 0x34de1c58ca69a6b 0x12fc69cc1ed0f35 0x31e42464d3b8b86) (w 0x23f608488fc891b 0xda251eca3d09b1 0x9340fe4d3d94aa 0x34fe0eb82c083fb)) (q (w 0x350608a811b0d55 0xc8e248832311b1 0x2dc2248c0ef1801 0x2f845f348d98a36) (w 0xdbc5e14be78712 0xd4c3da4bc38aee 0xcec16b47b59216 0x2aae555881e9a87))) (q (q (w 0xb9a69cc5c31a71 0x4141694d458a4e 0x352629385d49a8f 0x34c23cdc5bf0f35) (w 0x9cc1164d318706 0x11e43d3427f84fe 0xe6c2784d4b88e6 0x9f6666827c9a9b)) (q (w 0x1aa2666c1830f1d 0x2f4a081c1030212 0x110c44146a994b2 0x33b43e24d4f998a) (w 0x29f458a4ced8352 0xd6a53ec48f01fe 0x93c4964d518662 0x1ca422187dc9aa7))))) (q (q (q (q (w 0x220c5eb88809aab 0x356618887c29aaf 0x356e3b18bd70ec1 0x35762b6862709d1) (w 0xe2e0ee838b0c65 0x139c0eb83830c65 0x15b468f463389d2 0x97c4b28a469a3f)) (q (w 0x357e2b8825904ba 0x17544d985c3102d 0x2a4e02f8a929ac3 0x358e28e8523111d) (w 0x204c3a988af0f85 0x345a457c5950b86 0x2a3c3954d6587b2 0x16e46b14d678e4e))) (q (q (w 0x345c56d89f09ac7 0xac4262891e9ad3 0x29044014d6b856e 0x35ac6b6c7fd0ff2) (w 0x17546b48bcb0a32 0x29043fe4d698886 0x345c5e585191006 0x35a46b5c30b0ff2)) (q (w 0x1fe26b4c5d50886 0x23a46b7ca410886 0x17cc3fe8d170982 0x16fc2ca85df121e) (w 0x23a42994d719ad2 0x130422187f91482 0x148c6b788029ae7 0xc2c3fe8d171ae6)))) (q (q (q (w 0x165c2df8d71061e 0x359e2ef8d671ad2 0x21141ad8a310661 0xc2c39387231ad3) (w 0x35bc24d83e49adf 0x1d0c39e85610712 0x111c4f88bcb0a32 0xf9639384230baa)) (q (w 0x111c52980ff1add 0x1cb454181df0e86 0x16fc2e183d90e7a 0x1cac18583e50b2a) (w 0x345a1f2c4230e52 0xa6c5164a7194e2 0x2dd4518822d0bb2 0x2f2c28c8d6d145b))) (q (q (w 0xd6c1af824f14e2 0x17542218d6b0baa 0x34b407f877494e3 0x1fb447481df14a6) (w 0x177c3e787990ffa 0x1e1a6b5c4c10be6 0x35be6ab876302fe 0x207455481df0589)) (q (w 0x3fc52942c58fce 0x204c3ee878303be 0x35bc1c482c51482 0x110c696835b063e) (w 0x2a0c6b58b7501ca 0x16fc2ca8d650982 0x35ca162ca710b86 0xc2c3fe8d170ba2))))))) (q (q (q (q (q (q (w 0x165c2df82c5061e 0x177c6b383e514e2 0x27da1f2c5bd1a5e 0x20d4520882f0a32) (w 0x110c41585d5180a 0x2904221882a8ba3 0x20d42e885bf105e 0xf961f2872f180a)) (q (w 0x2e522e8cd1f1abd 0x2ce426347938f26 0x272c09c85531392 0x15b41fa83f302de) (w 0x29c608584bf0a32 0x15c41cd8259148d 0x2962538ca711abf 0x7d45e382cd0676))) (q (q (w 0x282a538c10b14e2 0x1b0a6b2c3e50c12 0x17440968103039e 0x108c4048a7d0ef2) (w 0x146430486070c0a 0x40e4768bd30abe 0x29644f58bc7153d 0xa646338ab50eb2)) (q (w 0x27dc5e981030f42 0x40e47686090c0a 0x35940818a41105d 0x18243978605106a) (w 0xf942e783e511da 0xf96256865b0207 0x1c543c282fd0ec1 0x3ec46345cf8f6e)))) (q (q (q (w 0x231e3fe87ed0eb3 0x7ec54fc0b305a5 0x359e3048a849acb 0x291a6b5cbad0851) (w 0x31f26b7c38303ae 0xbfc50f4bad975a 0x286619a8a1906ba 0x35c607b849b1ad5)) (q (w 0x26ba677c03b19dd 0x2b7c677436386c6 0x2712677c33515bf 0x33c0618afb18ea) (w 0x18245ea86091486 0x12465e82c295f7 0x291c5ca81d7009a 0x2324461842b0706))) (q (q (w 0x4ac3ba84870c7a 0x146425f8d711ad6 0x1fb43fd80fb00c2 0x175428c89f098eb) (w 0x16e463a830b16ea 0x14f257dc60915f6 0x1fb44e281c911d2 0x31024e2c5df0ffa)) (q (w 0x2714620c30b16ea 0x2eb263ac0c30b72 0x234c3f64cbd80c2 0x9dc51648d38ffa) (w 0x28b26b5c30b108a 0xc2c422835b066e 0x35ce0e4878c945b 0x35c451687870eee))))) (q (q (q (q (w 0x27c45e58d6b12fa 0x234c1858b750baa 0x108c2238afb18ea 0x2bee2de8609024e) (w 0x1f843b9832d1811 0x3ec4f88519145a 0x1e543ee87d10baa 0x16f43048afb0f9e)) (q (w 0x14645428d16945b 0x24b257dc6090baa 0x11f44b985a11542 0x33e43a883110f86) (w 0x182406180cf1652 0xcd40778ade925b 0x2a863fe8775175a 0x1314443853d145d))) (q (q (w 0x2cbc6b389fd0396 0x2a8418582991652 0x49c0308afb1ae2 0x24b649686090baa) (w 0x27f45e881cb1969 0xa645948b2f13e2 0x18243e787950616 0x16f45168447125a)) (q (w 0x49c697842307ca 0x123c46343e58206 0x24b66968786918f 0x1ddc0cd8a210e0d) (w 0xf640c2892d0eb2 0x1824463830b16ea 0x123c2e185bf0b2a 0x16f41f281031a5e)))) (q (q (q (w 0x61469687728e0f 0x1f3c3ca830b07b2 0x40c69785bd0e0e 0x1c1e1f285950c12) (w 0xf66304830b07b1 0x34b43c148c79a2e 0x1fe418587590936 0x24b630487b31106)) (q (w 0x30c6968d710f0d 0x1eec18582b100c2 0x234a516c6090ffa 0x126c6b948d3938a) (w 0x2dd454187591a5a 0x24b451688d30616 0x165430488c70982 0x1d662e185bf0b36))) (q (q (w 0xf640bc8d2d0eed 0x1fb4457879d0616 0x18240818d2f0eb2 0x1c1c1f285c30b2a) (w 0x5e43b947598b7a 0x2a2c1ec874f1a5a 0x1f3c3ca87dd0616 0x165438385bd0eb2)) (q (w 0x18240818d2f07ca 0xb3c3138cf287b3 0x20ac539894c87cb 0x33c3aa878b0186) (w 0xf642de87ef0206 0x28dc3d8882e8e0f 0x341c2dc86f7105a 0x20d40818707091e)))))) (q (q (q (q (q (w 0x20ba383c3d9180a 0x1bdc51b85fb1806 0x17ee24784290d4a 0xe0c4048d3f148d) (w 0x230c28c842b05ce 0x2eb431e882f1192 0x16e441680610256 0x34bc3e981030e0e)) (q (w 0x72c4fb470787b2 0x2adc63c898313a2 0x20243bc875995ca 0x1c1c07780fb01ee) (w 0x16f43f787a10206 0x17ec416470787b2 0xf6460288350b72 0x20222fdc70711da))) (q (q (w 0x17ec07780fb0eb2 0x1e8408181850ef2 0x23b41ec85bd0fde 0x72441a45fb8e0e) (w 0x170c4178809180a 0xf643e985fb0b7e 0x2292081cd2f0206 0x14645e5889b1482)) (q (w 0xf662dc88908393 0x20c430485d50392 0x33bc3c441c98206 0x3bc07d80f71032) (w 0x17ee221873f0c12 0x30c06788f91981 0x1f8c65e889a8e0f 0x16e44488d210a32)))) (q (q (q (w 0x1cfc30485d50e0e 0x17ee44285fb0886 0x17ec383c5bd0ffd 0x72608188310392) (w 0x16e444881c50589 0xc2c2cd82b10c76 0xb1630485bd0ffe 0x1efc0c28d510f11)) (q (w 0xb1431d873f0486 0x16f43ff830b0be6 0x28fa162c5950c12 0x35443c4849b065a) (w 0x90c221873f01f6 0x1ffc185863b0be6 0x206416288850b7a 0x18240e485950b86))) (q (q (w 0x40c3df85371062 0x40c2798a008207 0x12fc0d384888393 0x1f4c416882f038a) (w 0x20d4289850709fa 0x282c3d084f3180a 0x8b20e4c1c90206 0x90405442c585d6)) (q (w 0x72447685d48bf7 0x1cf20e4c10309e6 0x1ff23acc8830886 0x1f84690878b8b7a) (w 0x223c62e889f0a26 0x18242df859709e6 0x13f462e87e68f63 0x281a457c4f30fbe))))) (q (q (q (q (w 0x23c2463c4fd1a52 0x348427e88d38b7a 0x1ec428288af118e 0x18240e485970206) (w 0x13f441a47b18b72 0x13dc41684f318ba 0x16fc41785970206 0x26e2081c1c90f62)) (q (w 0x20120e4c10103ba 0x7d442c41dd8b7a 0x22be0728a8e8f63 0xd7c51883311839) (w 0x1dac18587c906b6 0x16f440287c9115e 0x22be08185af0e8a 0x28c45258d511555))) (q (q (w 0x2014185884506b6 0x1f24457888b0b7a 0x1112422c1030b5e 0x40c21188450c1e) (w 0x131c22884ca908b 0x13602684ec88a3 0x299a457c4e31025 0x242c10a48c7853e)) (q (w 0x16f439548ed927a 0x23e667e84ec91e3 0xb12496c48f11c9 0xb162e382d703e2) (w 0xb02496c0fb1259 0x104038493d98ee 0x271619a803a929b 0x49c500c4230895)))) (q (q (q (w 0xa12422c8450206 0x7146934a0b96ae 0x28fe2d78836945b 0x17d2081c103108a) (w 0x8b43d385d908ee 0x24143e485690ace 0xb1663c82c4908b 0x293a2a7c54f0459)) (q (w 0x3272527c57f0ad2 0x15ac2c44a738b8e 0x12fc6278bc09517 0x8fc5414aa18a46) (w 0x18142a385950b2e 0x63c3af423f8a46 0x175c23b85f695bf 0x2f460eb8d3095f7))) (q (q (w 0x8b260ec3891875 0x2d1e2ce85d9168e 0x131c2648c3f12d9 0x151c3028a830b3a) (w 0x8fc2ea4c3b8a46 0x7743028a090a46 0x282628b8bba847f 0x14225ddcc7908e1)) (q (w 0xc8619081d9122e 0x17c248bc5d91a29 0x1cf2627c55108fe 0x31d62af856117a6) (w 0x23f42e8c5d117a5 0xf1e1e3854491fb 0x213263bc0030f25 0xdfc405484d879e)))))))) (q (q (q (q (q (q (q (w 0x14640d6800714ba 0x17d448b85f89017 0x21342f84917860a 0x2074191878c909b) (w 0x357c027837c8647 0x350a1bec56d148e 0xdf43e34c9d83e2 0x32541828c7903e2)) (q (w 0x11f462785f51016 0x46c6af437d8a32 0xcec3e382d70ada 0x202e28c85bf03e2) (w 0x1c0d4896908a1 0x313e1bf845092d3 0x7d41cd4c958006 0x33062b884e909ce))) (q (q (w 0x14dc58183bf1135 0x1744248881c877f 0x40c1a3842314e2 0x12464448bd30f8a) (w 0xff41f1856514c5 0xe7c3ab8a468acb 0x1b4421389e50706 0x1bcc37a865912de)) (q (w 0x9ac2898c910df2 0x65c5388750873f 0x32843ba83250fda 0x1fec5e9855f0316) (w 0x108c0ce872b0b72 0x123c081826b0f32 0x200c28984ad1ada 0x298e4de8af48eaf)))) (q (q (q (w 0x202a538c47d122d 0xdf61be8a710b42 0x181c2dc8bd50ff5 0x16f43e787570ff2) (w 0x1a24691480b8b7e 0x3e407989af074e 0x1fc43ff8061175a 0x21543fe88030a26)) (q (w 0xfe420389e48fe3 0x1fc406b847d097a 0x121c24b84430e56 0x21743fe8855013e) (w 0x1d5c3fc86071016 0x1f3c289826b0aca 0x8fc08185bd1006 0x32723abc1dd080f))) (q (q (w 0xdfc26647f18b8e 0x1f6040824100fa 0x1072040c45b028d 0x216205fc0bf08ba) (w 0x97c6a6424180c6 0x319a04bc0970126 0x182c4bc445b8532 0x202e0d78cec88bb)) (q (w 0x339a1a7c34f1495 0x17145be48558a06 0xa462e4829092f3 0x281206dc36101b5) (w 0x2b6c54a49af835a 0x292e2898a92940b 0x18b2348cb750d21 0x2c5b5462d95b6))))) (q (q (q (q (w 0xe3e080838e9527 0x25a54ac52318b9 0x2b6c4f5409784ae 0x21e62d0887893d7) (w 0x24524facadb13e9 0x183c4f84915862e 0x2df61fe8d0a96d7 0x249201ccb030071)) (q (w 0xc2c6684b03862e 0x2a4e1dc8a9297ab 0x122262ec60f04f9 0x16fc5fe44898a42) (w 0x319e0308c6c97fb 0x3ac63c80b305a1 0x27444fe82b10396 0x243a636c2990b86))) (q (q (w 0x2a52648c31701ca 0x223a54acbcb0b2e 0x11f457b4c9d8b72 0x2c6b24cd1862e) (w 0xac45ac80eb0436 0x339e14c85c313fa 0x2744676c4c50bf1 0x1362677c31708fa)) (q (w 0x16fc5e5491b9236 0x342e2dc87de99fb 0x34563028d6305cd 0x2adc16981ab1305) (w 0x339c68a8bad01de 0xa645fe8a9519a2 0x339e30281270b86 0x196c6738a951719)))) (q (q (q (w 0x63c3b04ce780c2 0x146466885b91a2b 0x196c30382e70206 0x2eb461a8c6c9a47) (w 0x49c44f87c50f1a 0x63c6ad4c358b86 0x19644da4d278982 0xb4c1d381d70d16)) (q (w 0x3bc07980f906c6 0xe2404f8bad092e 0x9ac5be83bf1a4e 0x348c2968cef186a) (w 0x170c14c82e709e6 0x181c081818300c2 0x139a61acce70cb6 0x128c2b684bd07ce))) (q (q (w 0x29c42fc85511572 0x1e7418b8bc908fa 0x63c3a9479d897e 0x181c2df85190f3a) (w 0xe9c0fc86808f3b 0x125c07980f906c6 0xe2404f8bad0ac2 0x16e440a879d102e)) (q (w 0x1ddc40e851316fa 0x339c32d8c351032 0x3ce081818300c2 0xc9407d88cb18cd) (w 0x1d82079c10301e6 0x20cc68d40f9832e 0x40c211844703f3 0x1e7654a8b8d152a)))))) (q (q (q (q (q (w 0x27ac1698c451035 0x1ecc14c810b1776 0x3cc0fc89969037 0x65c3b441f98206) (w 0x4b41684ab99112 0x2f1c276831f12aa 0x157c55a8a591942 0xa642e1848f17a6)) (q (w 0x1e0a4aac4bf0a32 0x25543af881b02fa 0x20cc55c851304d6 0x40c1a38423088e) (w 0x1d0a40dc1f90b86 0x1ce439e89559482 0x30d60cb8762975b 0x2772622cab91482))) (q (q (w 0x26145dc8c791306 0x1ecc04f849b0f06 0x20cc55c8c450eb2 0xa640fc881b175a) (w 0x7e608180f30f3a 0x28345c681cf11f9 0x27c40b83470846 0x40c40e8813091e)) (q (w 0x65c3a9481b8eee 0x204c40dc18b1036 0x40c3ce81f90e5a 0x2a544cb41f981e6) (w 0xb9c28c89968f3b 0x7e422180f30c0e 0x3bc0eb8a5291fb 0x260c63c8ab7059e)))) (q (q (q (w 0x1c8c6368bad862a 0x1d64677809f0936 0x1e743a188fd0a5a 0xa6422182e70e4e) (w 0x181c25680f30b86 0x110c396479d83f2 0x7e607981f90f3a 0x358c2dc8c1d1101)) (q (w 0x2a540818c911346 0x40c4c98a951a36 0x28e463a89968f3b 0x123c200851304d6) (w 0x23f619287390e86 0x174c0e982430be5 0x157c0998731004a 0x123c6008ca101de))) (q (q (w 0x9ac5ad8103064a 0xac42d085a513f6 0x23f418b80e5141a 0x7e43ce89e70206) (w 0x16e407c49fb81e6 0x2ee602d8ca681f3 0x27ec68d4c4587fe 0x12443c649fb8206)) (q (w 0x123c6018ca098eb 0x42454681329807 0x9ac60187830dd6 0x2c0c0e78c750a26) (w 0x16fc08180e5141a 0x2be263ac4bf0a32 0x157c37c84e90cb2 0x132c1cf81b11212))))) (q (q (q (q (w 0x14642df836f06c6 0x9ac2898565097e 0xc9447280fd0202 0xd340a78420873f) (w 0x1be4378867711fe 0x11945dc4af98c02 0xe0c34c8cf108de 0xe7c57c855f09ce)) (q (w 0xc94472810101fa 0x159425f85190b7e 0xd8a1cfc26b0a26 0x196446183c9006e) (w 0xde36b86cb0c6a 0x230c1e48be306c5 0xe8410386511192 0x15040d8803714de))) (q (q (w 0x144c1b784c70996 0xf1c2bd403784d6 0x108434e86d10af2 0xe861a682f5029e) (w 0xe861d08b6d0ce5 0xf1e31a84590585 0x292c1d389990e25 0x93412a83c70d16)) (q (w 0xe6c0fb83e707e2 0x13a41c181d700a2 0xdc1d0855f09ce 0x1e0c3af839f092e) (w 0x9ac2b28c03110a 0x12fc63a8ab90a26 0x16fc4fd84c10a32 0xae41b084230bbe)))) (q (q (q (w 0x1e7447e84e3064a 0xe7e08180f303f2 0xf1e4448c1d113d 0x2d6c232cc1d1939) (w 0x73c03186d888df 0x3945068b030266 0x67c0778717186a 0x15ee0818c1d1802)) (q (w 0x1b2c1d080390841 0x1af449f836311fe 0x294c26e849701fa 0xe241c786030ac2) (w 0x15ec44183a183be 0x144c2b283bf0982 0xe7c1e3826b08de 0xd842ef879d11fa))) (q (q (w 0x40c0fc832501e6 0xe7c2218996873f 0xf1e54a83bf81e6 0xe7c237c60717ad) (w 0x15941d04603877e 0x1d0c39e851304d6 0xe8619283610e7e 0x1a6619288f70699)) (q (w 0x130430184430741 0xe7c25683c7077e 0x3cc08185df03f2 0x144c282889e81e7) (w 0x264c0cb8c8283f3 0x342a1cfc1030fba 0xe7c30389b30a32 0x342a1cfc0f3054e))))))) (q (q (q (q (q (q (w 0x123c04f87e7152a 0x31b45d687e68743 0x1dcc6858a9519de 0x110c2ea87290306) (w 0x1f841d087dd0c0e 0x1f442e18299073e 0xe7e07987950206 0x1dcc5fe85d11a15)) (q (w 0x1f7460080ef01fe 0xae407983470846 0x2cb21dfc103073e 0x17e425e85510816) (w 0xf1e18b847d1792 0x1c0c1e3818f0e9d 0x23940cc87df090e 0x181c19280fb0b72))) (q (q (w 0x3cc1cf8103077e 0x3cc1df84ad1aaa 0xefc1d087e0877f 0x25c45d943a181e6) (w 0x11f42dc85f90fbe 0x3ec0c7874f062e 0x1f84081839f064a 0xe843ee8607077e)) (q (w 0x110c394439f81e6 0x3cc1d087dd073e 0x17642a740f3880e 0xe7e18285f50bf2) (w 0x34ba1d0c3d91a5d 0x43c69d43bf8a0e 0x181c22343d99a66 0x296c13a85928a9f)))) (q (q (q (w 0x1ea425981748c07 0x13a4546804f04ba 0x7a4046879b148e 0x207234ec4bf0b7e) (w 0x358440a84fd152a 0x16e4223860705ce 0x1af609384231a5e 0x1af440c854f05cd)) (q (w 0xe8235ec1270846 0x30221d0c4f30a4e 0x157c5b4479d81f6 0x12fc15f86330c6a) (w 0x1fec3ce87fd0b7e 0x3ec2de85b9064a 0x1af608183a10d7a 0x34cc085818b0f09))) (q (q (w 0x123c44a809f111e 0x1edc40a88811936 0x341ec479d8846 0x13f43c583d99a76) (w 0x108c223879d11a6 0x1e2e50881030b72 0x181c22182e70e59 0x1e2e35e83a10f16)) (q (w 0x22141ec8a411135 0x326c2218891114a 0x34bc39f88190b72 0x1e2e35e84230f16) (w 0x1ea63fe8bfd1005 0x20565fe8a95111d 0xc8c44f84911571 0x40c40a88951112))))) (q (q (q (q (w 0x2a5450343238572 0x257426986008923 0x1a9c35286350dee 0x1244444848f12ce) (w 0x1e2c19283230712 0x108c22385b90206 0x124635d86948647 0x25bc21480ef0ba1)) (q (w 0x29f430087750de6 0x1ff4269cbd30abe 0x108c2478a070b7a 0x15d419282b9068e) (w 0x1a9c2de87f88d4f 0x40c3c5832309fa 0x34ba191c0f30b72 0xc8e07983230e0e))) (q (q (w 0x1af4191844311e1 0x4c42a7432381e6 0x216c0e28d210d86 0x108c3ce84468a9f) (w 0x37c09884908d4f 0x16fc0dc848901ce 0x2fc20dcc7b7111e 0x13f468c88951922)) (q (w 0x34bc35384470372 0x153c2dc88811122 0x122608183a10846 0x30842dc8d150e75) (w 0x181c2ea84430b2a 0xe84191854f0912 0x3ce211810301e6 0xc8e2f988fb06bd)))) (q (q (q (w 0x30f2244c0f303b9 0x108c2244491893a 0x65c3b5444981e6 0x122435ec8330d77) (w 0x222c224810301e6 0x1ec2224c0f3103e 0x27ac1698aed01be 0x228466a85c71306)) (q (w 0x1f2421488b701de 0x3cc50047078532 0xabc0e5884e8f17 0x2b123d8c2991506) (w 0x10242b5858f1266 0x11cc1bf87a7099a 0x213c2cb823b08f2 0x260c1818315156e))) (q (q (w 0x1e2c22d87f30f62 0x182c2dc88970a8e 0x3cc40f84890f92 0x2ab44e544498892) (w 0x7d41b5456b98f2 0x27ac16985a901be 0x116c25f87f310f2 0x1bdc2e385b9112e)) (q (w 0x1c1c04f86a51142 0x22c414c83470f92 0x207c3c581030892 0x2fa2224c0f30912) (w 0x16e444b81cb18f2 0xac457680df10b2 0x42c33c8983055e 0x1124243849b0f1e)))))) (q (q (q (q (q (w 0x1f2440f82990f16 0x1d12224c0f30912 0x3cc2248103051e 0x21145a68a4e851f) (w 0xc5c2758b191a3e 0x22843b58517097e 0x109c45b81970706 0x225c37981d712de)) (q (w 0x3bc2dc890912f6 0x1f242718c010f1e 0xc9415c8489068e 0x222c24781030892) (w 0x33b415a44eb81e6 0x1684072831709da 0x118466e876b0b2a 0x109c11381970706))) (q (q (w 0x1bdc25f896f1206 0x242444b81d70de6 0xa3c24485b912f6 0x22841a3861f091e) (w 0x222c27588b1164a 0x3cc0818449064a 0x216c4d0853e89d7 0x12fc0e2853f979e)) (q (w 0x16242b489828b2f 0x73c1bf840d187e 0x145c25f8a09098e 0x136a206c5470c16) (w 0x77c15e84db96ce 0x1fa445083890a0a 0x16e444b8d25081a 0x12243e488b10f16)))) (q (q (q (w 0x3cc0818449064a 0xb6411942bd89d6 0xe743368001040e 0x8ce20f837706c6) (w 0x4e403a889310b1 0x1dac072815b02be 0x292c230814f0e3a 0xbb41c182330842)) (q (w 0x25bc4ba834d084e 0x76433b865911fe 0x1be437886f303ae 0x24244bd80ef01fa) (w 0x22a414788e50392 0x1e3c192848910ae 0x9ac2b2844909c6 0x3cc15e85130206))) (q (q (w 0xd340a780388393 0x1b4433980398842 0x198c33388c911fe 0xe8c62283a68467) (w 0x1b5401c428f8a26 0x1a0c4dd867711fe 0x10941b1828f0d16 0x9ac28980fd0202)) (q (w 0x52c16c81368073 0xd3431c80b10c92 0x8cc339837106c6 0xafc1c586691192) (w 0x15940e484970072 0x22a42ef851304d6 0x13ac256832510ae 0x112408182bd09c6))))) (q (q (q (q (w 0x12fc29f403981e6 0x71427984fd1142 0x225c01c87e91a5e 0x122445482bd0b72) (w 0x3494583403981e6 0x3ce27f82008163 0x13f444b85971141 0x1c8209bc4f30a0e)) (q (w 0x1a2a0e4c197033a 0xe141ff83e11082 0x161c1774037806e 0x3412119c3210a12) (w 0x27ac08588330316 0x30c2e18103068e 0x1bac22d8b5a857b 0x27ac082810f057a))) (q (q (w 0x30c0818407068e 0xb664c985c30072 0x2ff408184651719 0xc8654a8d0b152a) (w 0x1c6c04a80631635 0x100c5c886af1552 0x118423f89770802 0x90c1c185f715f6)) (q (w 0x16840e98cf1046e 0x2b8c00b837700b6 0x283449280db0562 0x49c0618149062e) (w 0x279c08080ef054e 0x123c19288e501f2 0x342c1908b8d0206 0x3e640d8102812b)))) (q (q (q (w 0x15ec63a85d11a09 0xc9447284e301de 0x123c1a3842301f2 0x17443f040f98206) (w 0x300404f877301de 0x3e43f387d109c6 0x108c2478321012a 0x2d6a04ac103068e)) (q (w 0x77c5db40f9952a 0x283463a81b11106 0x22241358513064a 0x116421543218206) (w 0xe0c52c825f04ba 0x8040eb8a4709d2 0x14646ab86c30362 0x108c26885bf097e))) (q (q (w 0xdde26088890a26 0xe161c481df14a1 0x24fc32983771106 0x53433986751186) (w 0x1e0c5ad83210ebe 0x2224289826b09c6 0x1f74409832501f2 0x40c20382d9012a)) (q (w 0x25601c80c31326 0x3e6081819d0e89 0x2c1a16cc6bd0205 0xf5c0af4321812a) (w 0x12fc263837f08fe 0x151c60e88a10a2e 0x5c3b583170186 0xa9c093819701b6))))))))) (q (q (q (q (q (q (q (q (w 0xc9447280390202 0x40c16c848f103e 0xeac4de801a86ef 0x22c413584010a26) (w 0x36c00e801906ee 0x23940808321032e 0xa9c16c881f064a 0x40c07c81270eae)) (q (w 0x2543f4888b091e 0x33c3a6401d8072 0xc0c52640958e4e 0x3e6531820681b7) (w 0x2cc216ccc370e75 0x181c23e831715e2 0x265c0678b7e8643 0xc8606184430642))) (q (q (w 0xdde39480cf0e9d 0x101c00e83210071 0x2f8432882068643 0x356c3b4838904d6) (w 0xa3a1c5c0cf00c2 0x1a0424b828f86c6 0x2f8404f856503c2 0x3241c4826b14a6)) (q (w 0x1cfc39087590e86 0x1464077838b06c2 0x34345e581b109e6 0x28ac2e1898f05ce) (w 0x30c619809506ee 0x13040818607095a 0xfb41f384bc83c3 0x2e521c5c56d09ce)))) (q (q (q (w 0xe2c00780131726 0xe2e23e82b90c0e 0x12f21cecb9d0585 0x239438b84870816) (w 0xe740ef8ad70332 0xe2c192806103f2 0x2f2423e810301f6 0x30842ca859f0b3a)) (q (w 0x188425e438b8c0e 0x138c39184a302be 0x121c1e3439d983e 0xc940cc88e50e06) (w 0x29c41ce80fb0716 0x72c0e78551098a 0x2cc42fc81a90362 0x11f43e083171792))) (q (q (w 0x2a9a1c5c1030c0e 0x125c01b439d83be 0x1da428988e516fa 0x1d8c20684bf0a32) (w 0x3ec3b28061073a 0x25415c83a5019e 0x1cf201bc103064a 0x19cc49f846f070a)) (q (w 0x1d0c1358513029a 0xc9401b8721152a 0x30c0f0838b06ee 0x101c081801d0072) (w 0xde00e84430642 0x2c1a04ac2ad0169 0x124425e41e1806e 0x11f45cc8804855b))))) (q (q (q (q (w 0x30c3a28cff01aa 0xc8601b801d0072 0x260c68784b10cf1 0x1fcc50182b1109e) (w 0xdde3e4829908b6 0x207c0ef84db12b9 0x2284282838906ee 0xe4061823f081a)) (q (w 0x40c0f087e90f92 0x8fe1908037003a 0x20c156840b0f4d 0x17e40af81cf0aa2) (w 0xc5c5e4821b1662 0xab63e4847d14e2 0x19e41bbc487013d 0xac45dd89831142))) (q (q (w 0x1f2414c810b1406 0x125c212828e870b 0x25d45f182bf0bfe 0x19d446488c311ba) (w 0x207c192814d0ce6 0x1dac064814d870a 0x144c3ab8565055a 0x40c11f88b104d6)) (q (w 0x22a400e80390186 0x78401b87e910ae 0x5f43b5423f8642 0x40c271881f1066) (w 0xdc11f878f0642 0xddc450423f8eae 0x33ec63c87f102ea 0x207a147c7c90532)))) (q (q (q (w 0x1944464828f18ae 0x216411682070126 0x4e409d80610a26 0x73c0c1878f02b6) (w 0xc5c15b81b10396 0x30c3a28cff08fa 0x9ac0f087c90072 0x22c43f4860f106e)) (q (w 0xdc00e823f0c16 0x23d4328428f8eae 0x144c4728c8d0036 0x1f62a9807c855b) (w 0xafc53786d10ccd 0x1c7426684050a82 0x73c03a802d191a 0x5241538857002e))) (q (q (w 0x235c00d43218a26 0x323421283630032 0x32442784019815e 0x1c743438a328037) (w 0x11421580ab0d46 0x144c25d801b0706 0x93c00c860b1162 0x24c0f98c3904ba)) (q (w 0x8b41908859006a 0x7843e484bf00fa 0x56c09d813902be 0x159423e80c3062e) (w 0xab424b84870a26 0x207c19284e30f1e 0xa9c0a4828f1066 0x183c41b826b0eae)))))) (q (q (q (q (q (w 0x215c3f4860b1162 0x7411f80391152 0x641ce401b806e 0x125c00d88a1071e) (w 0xc942898565055a 0xe40a48833103e 0x20dc13588571152 0x182c45887e90c1e)) (q (w 0xa9c01b801d047e 0x228200cc28f0eae 0x15940a6401b91a2 0x215c45480c30a26) (w 0x1fa4307883704d6 0x7411f860b1162 0x1dac064828f0eae 0x1f601c80370032))) (q (q (w 0x1dac03e817d0f1d 0x8fc30788370032 0x55a00cc037003a 0x16e4603401d8272) (w 0x35414940378072 0x6408183471a8a 0x341c3bd407d8072 0x1f43028bfb091e)) (q (w 0xdc478803901aa 0x1ea201bc03905e6 0x14c603850709ee 0xe406a80190ffe) (w 0x2fec474860280fb 0x29c4260847d0bbe 0x2be30380d70f32 0x6643ba869d0e09)))) (q (q (q (w 0x2bc27e87fd09c6 0xb9c5cb807d14e2 0x1ffc3cc805309e6 0x40c00c842301aa) (w 0xe406b80370c0e 0x12cc4f98c1e80fb 0x261c634859d0b46 0x7a42b487231202)) (q (w 0x24442a682750b7e 0x2fec39e84e3073e 0x35c23e850709ee 0x181c1738b970e4e) (w 0x6439f8d2f09e6 0x2be03e8039006e 0x1a62064c5470c05 0x4137848705de))) (q (q (w 0xd402786fb02ea 0x13b404b869d04ba 0x12fc0f484e90f36 0x2fec27e873d0b7e) (w 0x92c27187230192 0x2e5c057873b14e2 0x32c06c84f305ce 0x1c9c39f872b1a5e)) (q (w 0x181c23e807d06c2 0x642118103006e 0x1a9a01bc03901ae 0x27c27b881d152a) (w 0x204c40c848f1a5e 0x1f608182e71ac2 0x123c20089191669 0x14d429b8885114a))))) (q (q (q (q (w 0xf643fd40af9a5e 0x200c27e85070ffa 0x13dc3fd40c99936 0x32e2ba8a950f52) (w 0x141c3fe84d30ff5 0xc94065880309fa 0x14c24780c90fda 0x108c2de87f90ffe)) (q (w 0x40c1a38019006e 0x222201bc0370886 0x2bc283881d057a 0xe43ce807d0c0a) (w 0x108c2a789930206 0x14a03ec019006e 0x1d8c3b080af89ee 0x2202064c1970eca))) (q (q (w 0x3244428d4f015e 0x18145fe89a31922 0x326211854f054e 0x153c03e85b90371) (w 0x6401b89930846 0x229405788948197 0xc9415380cb164a 0x108c2a780c900fa)) (q (w 0x6401b81031326 0x2204283805280fb 0x32403e88851112 0xdc15384230a9e) (w 0xe844c981030032 0x16e416c407d8032 0x181c69080390886 0xde00c803700fa)))) (q (q (q (w 0x24dc40f407d83ba 0x30c3a28cff19be 0x40c05880370072 0x16f4402888b0032) (w 0x4dc03e40af806e 0x6469780af1162 0x2452057c0371152 0x11f415885a10e82)) (q (w 0x6401c80c3062e 0x62057c07d015e 0xe40578cff0162 0x22c201cc03700fa) (w 0x34bc03e8039026e 0x6601b88a90032 0x259c0da8bd10c01 0x1b6c46e88c3091e))) (q (q (w 0xe61e5837e806f 0x24da00cc5af0031 0x8b203ec7211916 0x17d2057c9831626) (w 0x97464f40b18b3a 0x32e2dd87f48193 0x643fa80191451 0x151c550859081ab)) (q (w 0x3661c18b5c81af 0x181c3bf837d0eb5 0x12fc407886112d2 0x60c0c781038a32) (w 0x64211819d01ae 0x6443640d781aa 0x6439a80d7026f 0x53630489b281af))))))) (q (q (q (q (q (q (w 0x6428c81b9904e 0x35609b80d701aa 0x35e07780610255 0x640f0c5b10fe9) (w 0x6b40d582d2847f 0xa3e28a85cc8497 0x352149c1f10459 0x35600c87f50b62)) (q (w 0xab62e3824b1775 0x4f40b18a610149 0xaf6047817482c7 0x11e43ea42d98946) (w 0x354c1af42ef88e6 0x33d468842f386b6 0x20f2190c1ed09a2 0xd862908d39009e))) (q (q (w 0x8b21bbc1850ef1 0x336c436437d849e 0x35606a89930032 0x1d6a1c2c6091989) (w 0xda441e438b88fa 0x6fc5b8438f86da 0x46c08a838f18f2 0x3260648cc8837f)) (q (w 0x58a06ac23f01a9 0xbd432f416380ea 0x125c229439d85e2 0xe864e289ae873f) (w 0x245a1d1c0fb16c9 0x1d6c2dd88630d3a 0x60c0c7877f0716 0x1eac38785210c0e)))) (q (q (q (w 0x4ac02e886d104e 0x6411f80fb0846 0x2d8c413405d81aa 0x6402e863d1192) (w 0x18ca02ec0d501f6 0x17f4431855f097e 0x1be42df85210b76 0x67419286351116)) (q (w 0xf1e07d801916c6 0x1e6c027804b12c9 0x75c25f8a47063e 0x10a44dc882d11aa) (w 0x123c0c287790b76 0x108c1e388371056 0x35411f805d01f6 0x1741c2813680bb))) (q (q (w 0x17600c87f5047e 0x4da1e3c5191451 0x319c3ec4137847e 0xe0c5f9423f8032) (w 0x642dd8863148e 0xb040eb88c3026e 0x35407d863d1192 0x17602e80d5047e)) (q (w 0x17406ac0190fe9 0x8fe00c873480bb 0x8fa160c9d3148d 0x1674674405d80ba) (w 0x16c443643d98b2a 0xea41b98d3687db 0x4e434b43738756 0x100e0ad815f00ea))))) (q (q (q (q (w 0xbca203c0fb0c99 0x2182206c3110c1e 0x644138cdb033a 0xdca20fc137070a) (w 0x6dc1fc8207137a 0x126c0818863097a 0x20ec2118487092e 0x21841c5860710ce)) (q (w 0x643ec886b0a26 0x18428985650852 0x6443587d904d6 0x230c06680d1018a) (w 0x81c0db886286e7 0xdcc0c186510206 0x108c03085130252 0x21ac3ec826b019a))) (q (q (w 0x1032081c19d0032 0x1eac41384470716 0x2ff409b41298eb6 0x6421181290206) (w 0x107c02e80cd026e 0x1a741ec884c8207 0x121c61484bd03d2 0x1be464384290efe)) (q (w 0x19a431a870f0d4a 0x209c1928b630332 0x3ec2118521070a 0x4a600c86070f56) (w 0x146432a823310c5 0x9ac4d9866716a2 0xae41d2882716c6 0x1f520dbc7d910ce)))) (q (q (q (w 0x146453885511aba 0x14f43dc80b10bae 0x4a40db83111ab2 0x30c43086070716) (w 0x31406881370b7e 0x1d6c3d5810301f6 0x64435805d019a 0x17609b8bfd132a)) (q (w 0x352062c31105e5 0x4fc009405d80ba 0x40e02e823e819b 0xa5a094c1051961) (w 0x21c052413f948a 0x8ce25a8174836f 0x644308443026d 0x9544f441378206))) (q (q (w 0xb3a11fc35d06be 0x203214bc5990b4e 0x87c1a243739192 0x6143c243d98436) (w 0x1dda212c5bb083f 0x77c5734427830a 0x2cbc57681d28893 0x8b20e9c30b0532)) (q (w 0x17644008c230836 0x106e29285470b3a 0x6a40d6830b055d 0x11660ef8ba688a7) (w 0x11960ef8389174d 0x11be560897d040d 0x7e43f384fd0fc1 0x2be63980ae8913)))))) (q (q (q (q (q (w 0xdfa258c50508c9 0x27a2228c451075e 0x64439e44d384f2 0x6443a844db8ec6) (w 0x14261858af689d7 0x1e6229fc1f514cd 0x27c441454d96ea 0x15ee1ff89208a9f)) (q (w 0xd522c3c31715e5 0x12fc2974355891e 0x15040d884cd099e 0x2a742be820706de) (w 0x832267c26d00be 0x146c42d452f8512 0x14dc3f2458980de 0xf2c26345358a6a))) (q (q (w 0x231a1e7c413079e 0x1e12197c8ed065e 0x158426b45978b5a 0x114c3cc44d7927e) (w 0x168e635878488a7 0x7b40a2c5c70289 0x180e0c788368ba3 0x18860cb819f0df9)) (q (w 0x180e3b586030e89 0x14d645284010a69 0x22e4319c5b10ffd 0x136231cc1130b92) (w 0x18ca26cc5370a02 0x75c319c2d30532 0x136608985c909b2 0x1f8a319c5c90c65)))) (q (q (q (w 0x226c31981ed051e 0x1bcc36e86bf09b2 0x14dc31c831f0bfa 0x110445488190226) (w 0x22a42d7886689b3 0x2b7229bc877087a 0x8241ac46338ace 0x2c2c0ce88308413)) (q (w 0x19260778d0c8c73 0x21dc31c81850f11 0x219a31cc73f110a 0x14dc31c87ff0b7a) (w 0x136640c887709b2 0x14de44686111165 0x7da31cc5131945 0x14627484e700a2))) (q (q (w 0x25fc4e182fb0509 0x95453641f7954a 0x198e2dc88728c9b 0x782333cd0f10a1) (w 0x24ac0f0466d924e 0x21aa33cc5d708e6 0x1a2e52f850f0476 0x63c336c66d104d)) (q (w 0x175c33c87350eb6 0x11cc336467988e6 0x16243ec466d8bae 0x17c4426854114de) (w 0x135c20a8865026e 0x175c1d983b90aea 0x10fc42f84ad08e6 0xfe437086d10db6))))) (q (q (q (q (w 0x1624333886a8b13 0x1a2c33685cd097a 0x16262eb84730cf2 0xcf2333c05f0e1d) (w 0x60c37f466d84ba 0x643fb46798332 0x6434b468b8fea 0x1c00687af0d33)) (q (w 0x25f445f469d8022 0xd0c387886b15a6 0x643d588651476 0x1af622187348d4f) (w 0x29ec4f846bf90da 0x1b0c51487f48d87 0x1a9c3ec46c38c1e 0x1a9e081860f14f6))) (q (q (w 0xc2c0e58cb506b5 0x1b0c35386d5965e 0x1ae2353c7ab0c1e 0x16542e480b314f2) (w 0xa5431382cf059a 0x72c65a83591416 0xbc14c830b0c1e 0x32ec51d8b29165e)) (q (w 0x32ec5b586c38bbe 0x21b2378c6a70bbe 0x1c160f086ff887a 0x1bc635386f110be) (w 0x2e2c3cb8119110d 0x2cf438287078532 0x1bc442f87ab0b92 0x1c1a353c60f0d4e)))) (q (q (q (w 0x16bc42c46f18b92 0x32a403882148e0b 0x1bc42d781dc8e0f 0x10f4353860f167a) (w 0x1e642d887c883bb 0xd1c2ef81dd19d6 0x16bc3a241dd887a 0x183c6a286628de3)) (q (w 0x16bc43e47178032 0x1a9c00c87170e37 0x1b0c33141dd83ba 0x283c353801903ba) (w 0xbca38bc6a70032 0x177c0c0818d118a 0xccc4f483350c1e 0x74c51883588303))) (q (q (w 0x16f4402830b0d86 0x77435380190c1e 0x1c5c21e871d0302 0x1c5c21e87c91476) (w 0x60638b843d0e8a 0x12fc27881ab0525 0x1a9c2d7818083a7 0x77600c871a8303)) (q (w 0x643d542939602 0x2d2400c87d48d4f 0x1b7e36f869c8d87 0x6040eec44303b9) (w 0x29ec36a8a848e37 0x1b560c0860f0dbe 0x17c09b88bf10c9 0x21ac3ec8ad30e1e)))))))) (q (q (q (q (q (q (w 0x1c6c42f47418032 0x29ec51d86d50e82 0x60436f83430c1e 0x6060c0843f095a) (w 0x207a1a1c5bd0ddd 0x16bc40246d58b5e 0x1c6e20787d48dbf 0x1bba3a0c5bd10d9)) (q (w 0x16bc0f047518b62 0xa6467d82d683c3 0x1d6630f85f88eaf 0x16fc25f851909cd) (w 0x87c11282948ec3 0x1dde28f8d2a852b 0x1a5a3bdc5bb0d29 0x64407478b88d2))) (q (q (w 0x16bc41347979022 0x101620284ce8f3b 0x2182267c49d0b11 0x49c64b45898886) (w 0x1ec630989888f53 0x25bc49786490859 0xa9c4ac86f3032e 0x1ec44138389091e)) (q (w 0x170c3d4844310c2 0x24ba216c8650f56 0x1dfc085862d032e 0x21ac3d8842d104e) (w 0x218415388651482 0x1eac2e187a90886 0x18b40fa87d6885b 0x192614c810b05a6)))) (q (q (q (w 0x209c65a8a771285 0x1eac50182b10316 0x10b4324877f0532 0x192622188610b86) (w 0x19240968aa30fad 0x10b62e18299085a 0x1926221817f10c1 0x1dfc32e8197104d)) (q (w 0x170c22188610c92 0xb4c0fa88470eb6 0x182450c46498b86 0x65c387877f104e) (w 0x1ea63d5819502fe 0x16943d8c5190995 0x3b4018802f1452 0xa8421687f50292))) (q (q (w 0x10b406540ed8c92 0x15d42db8c988f73 0x11041f7825d1982 0x14645eb8bc714e6) (w 0x7d416687b910c6 0x170c076875b108e 0x19242d2842d0fea 0xf1c3fa40ed825a)) (q (w 0x7434b412d885a 0x42c0c5877e803b 0xf1c0dc8636878f 0xf1e096842d0fea) (w 0x7c4238825d14e5 0x10b44e044718436 0x18c034801c8c93 0x1dfc38782ad00f2))))) (q (q (q (q (w 0xc140c5819f0266 0x21bc0dc87a90eb6 0x11c407687ab0c92 0x762c4812d078e) (w 0x1fd42e18bcb1451 0x3b6324886f085a 0x325c096ca4110c1 0x7443281270886)) (q (w 0x219200ec0ed10d6 0x9ac11040ed9482 0xf1e05981248373 0x25ca216c01d1329) (w 0x1626184835b069e 0x192619a81790efd 0x27445ac823706b1 0x192416781f11286))) (q (q (w 0x1fd414c85890eb6 0x1c5c30a886f0b6e 0x7439a85c30f56 0x1cd21acc1ff0846) (w 0x1a5a324c01d031e 0x241c57687a9924a 0xa6456c82cf03e2 0x2fba3dcc5c30f56)) (q (w 0xb54492869703ea 0x1dfc51a8c79120e 0x32c14c87b90306 0xd6441386490eb6) (w 0x7439a85c30f56 0xd66431842d10c2 0x10b44308717163d 0x1a5a324c01d0846)))) (q (q (q (w 0x31e408d811505aa 0xa643d582cf05a6 0x241c208827a8e2f 0x1c3c4c789d102a6) (w 0x9ac13481b110d6 0x1843d589b50406 0x1c5c0eb801d0e6a 0x2b9c36286590b86)) (q (w 0x14342e1871703ae 0x1c5e0c7875a8d8b 0x1dfc2dd87f50d8a 0x219432488270306) (w 0x7439a886306b2 0x2dda1acc42d10c2 0x19263d581e51306 0x263c324874b059d))) (q (q (w 0x170c3d589fd0386 0x19244e846c58532 0x1eac24682d3037a 0x1a5a246c2990b86) (w 0x1b14246811b022a 0x21bc66d8864891b 0x1dfc24d8a25013e 0x2184656886b091a)) (q (w 0x218c1ac87d9085a 0x10b62908b7086b3 0x32e43183590195 0xe3a1acc0271301) (w 0x7b41098c7b00da 0x64430448d8252 0x6ac0d784ec8c93 0x1a7621e869c8d8b)))))) (q (q (q (q (w 0x6a40d6821d0775 0x16cc34a42298452 0x4436986c88777 0x1bba369c00d000e) (w 0x1aa4523474b8b76 0x1f5a354c2230356 0x6b415982290032 0x11043d781a9001a)) (q (w 0x1ee62db87cc8453 0x16dc34cc6990f99 0x11043d782290dde 0x1c00887270f92) (w 0x151c5044229801a 0x1c00886968fc7 0x8a43f2c5af001a 0x1fee2a884cc8453))) (q (q (w 0x13321e0c4170781 0x1ffe0d781a90a8e 0x78e0f1838d09b9 0x1c9a401c5bd0f55) (w 0x16d43e648058882 0x200c3d58453102b 0x16d43d548038452 0x6a434f48198f9a)) (q (w 0x13242ad869f835e 0xd1c0ce82289037 0xe441e08b929083 0x1eec35c85c509e2) (w 0x442af8561091e 0x6bc0d5800d000e 0x1cc452c86c48783 0x88e2df8223035e)))) (q (q (q (w 0x1b62422c5c90075 0x6b40088a671482 0x1ebc0d5800d000e 0x33ac3a84845908a) (w 0x4400688410b56 0x6143734751800e 0x211419a877d0da6 0x1c36488410f42)) (q (w 0x1d2a369c011001a 0x11840bf874d1046 0x254434a86b1044e 0x27c3dd83610d52) (w 0x3bc36987af0742 0x1d443e485c30496 0x211419a877d092a 0x1c00885750d92))) (w 0x21043d081af001a 0x743 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16979255381),(13,14094429491473576501310),(14,136901479833684),(20,8154397711225463095432),(27,113949818828313847023517751),(28,14027366532),(29,135252682399907),(30,108202919607636518030991401),(38,74357498236005667501695111),(40,609138438975003871658447847592),(41,6235476935654773530676),(46,9335092931777203462169),(62,76471310414191377426645016),(64,1004404982089474194),(74,67102467358088673296040078),(75,74357461319992923332534415),(76,1040433780048076967),(77,1121523314164293729),(79,62129319952471),(80,23690199102),(87,77380587593326032837787810),(88,1153060608063275196),(90,67102467358087024028598414),(94,100067639189659),(95,14363025563),(98,9445872497404247556253),(100,8855477612801408032937),(101,1121521663822454868),(102,75566055071188231870718099),(106,139100301221940),(107,1261090911543304212),(108,1477290092405784584),(109,1139536062601142440),(110,6235715655576511996049),(113,761194658957279365),(118,1035890043212456020),(121,89464680079540369936924708),(124,279805884528780543951089467400),(129,1139537711398584407),(131,3800466176181140906009),(139,968373436358566035),(148,1040432130579177619),(150,1008868445850886228),(155,1139537711398125655),(159,8855301951524279926928),(162,1040435979809628326),(166,1139547610493542593),(170,9335065917328211591316),(177,557121078272726585324201902213),(181,62871189992352237745176712),(192,139103321989303),(196,86871888756833),(209,968361341327933576),(210,20871757886),(211,1044961022799282325),(217,4169428067157797052441),(218,207262103035942),(219,7674561686727914750087),(220,4169428067158266970153),(221,49187358565167906820731697376048496644),(223,4706091014078297540169694620868744),(228,85772108308545),(232,810742502202318980),(233,609138438938101360918879723692),(234,1026919682631049348),(238,1139534415145410645),(240,1474681),(241,13208364209916567019527),(251,9445818439364506828959),(252,131956831232041),(253,1035923583082487942),(254,1035927981732978822),(260,77378373754336013704290469),(261,60480052535383),(268,307041168527758110209454997532),(272,4169428067158266970160),(273,9187559540176777928801),(275,1585329197751697495),(276,12886237208),(277,1121520016099434630),(278,102266259734690),(280,13577312605488242360365),(281,9482639868267144069262),(282,111225344837124888237309997),(285,9445872513900143747292),(287,9445872482559699771554),(288,74959046177398833338679416),(293,135252212474006),(296,68009752131199995640766599),(304,71937838568131166416920721),(317,8892267488468435869836),(318,9445872482559229968543),(319,837766848812695697),(322,1085473625552068770),(327,25233924137),(328,8191322751510859006111),(329,139104865779926),(330,1080966726785761424),(331,116011228913830),(337,92368640614409),(338,837769598330101906),(342,1040432130780553366),(350,8191286718314182787217),(352,103372345096056920938913879),(354,41543060570417834259477853543242899606),(358,104465886920854),(362,99517413433477),(364,8301967182756440096913),(365,1878035133500973082),(367,66498963570875804693971084),(371,140754200363191),(373,75564874335441879278280861),(375,1139534415615606868),(377,9445872497404247769250),(379,1026918033095172228),(382,9445602249538486378641),(386,1139514621251829917),(390,869298643609600157),(400,9187518997881305768086),(401,633901773896658352167013851324),(405,262470492037476332793527459884),(407,70126220802705890685010056),(408,869299742987010207),(415,105565935550622),(417,810728206269186133),(423,869299743725363377),(426,227056064143447),(428,623994324093810174514926264453),(432,75264155684703895750516887),(433,32039855016569794759639046),(434,9335137994716412084412),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(441,1860034479222349855),(442,76167972019532010070442038),(443,864777996383813657),(444,11953940565911115702276),(446,860289795288826018),(447,13691822212),(448,15302434948),(450,1139547610426122409),(453,1139534415614607388),(455,574474000446768720772995268740),(460,126458200178887),(461,117661570228358),(462,14905446628856040898589),(463,1891562427138105370),(464,89617781760054),(465,1860034479222349849),(466,1491011),(470,15053020595190753755202),(472,923326993851793540),(474,999908531435200647),(475,932334193106534532),(477,1026900988382969981),(478,986377388634980484),(479,6235508461952616292437),(480,76472085096356237915463775),(482,1085497268072390852),(483,7895918115861831000198),(484,1396163717401862163),(487,72544109497576526230200526),(489,14832672900),(492,105015575683230),(495,15089819494548301324294),(496,12101532530699741241369),(497,227056735150159),(498,5192905994554511962466671706652840),(502,16643686453),(513,544750442665860970481552769108),(514,500950148459655933253255014664146889547793),(515,1540284404713578521),(518,9335065932172423872669),(525,633901773933556344464017268898),(526,119861130453138),(527,1026907583170748441),(530,1026907582969061401),(531,819742000110026777),(534,9187518980837935972488),(548,13208332683068834242601),(552,626467786025566780677384634500),(553,139101174259764),(556,31435871731111196889522201),(557,1031424932129742981),(558,9335137996365679403184),(562,3837386685925653028889),(567,732933044414580774423776010276),(568,1044962119425319062),(577,138553499295900),(578,62871669684270893469147278),(580,131956831748201),(582,70126220757662197494333593),(584,9150598493085333971064),(588,77682819084263437972709545),(594,9150589481488032718968),(600,463918594066292761),(615,77380587521267887567216724),(617,9335137974922786513058),(618,11806425149670295044137),(619,1860048775491149911),(620,7181353014),(621,1035913686403563617),(625,5838921759),(626,131404995559591),(629,810733701343641625),(631,1031423831812808851),(634,1697913688730034217),(644,77380587534779238487335080),(663,7121204412059384684680),(665,71335183677961894102401192),(666,1657456611449176161),(667,9482761497890326970464),(668,15089828501747556081668),(669,227056735281246),(670,1139540463197888669),(671,1040435979809603719),(674,307042076661112988414421516332),(678,12617801780),(679,8486511142351774924887),(684,1080994217999302828),(685,1135039063399170220),(686,633901471333153050184327233708),(689,111225344837137533896097839),(690,508963938336628784),(693,549700692145365843257385468049),(695,131957436235950),(696,131957436039342),(697,77380144848956866029813934),(701,2292174755704786923710474099212332),(706,636377351706831180215142916232),(707,76472970796814341955100820),(708,9445602261084834906269),(709,63475357754257671850197139),(712,76473745654667421699965096),(715,125354929758238),(721,8412426921334100467737),(743,77379665039883584414122000),(744,1040435979809628329),(749,9076816018191838306482),(750,138555311210682),(765,7674638263316420632718),(769,1116998271174377592),(784,85771571437633),(785,138550545711189),(786,1787965337157812228),(787,1153027620096827559),(788,14352044320389790793794),(789,7748447747163028619411),(790,9076622342513382047892),(791,9335160511064878760114),(792,1544791853705510950),(793,74357830281905344760897734),(794,3547447),(795,16912121909),(796,13577312605487772336169),(797,135802303979684),(799,3449113),(801,3514649),(802,3547417),(804,139103254085719),(806,140750441799847),(809,3449129),(810,3481897),(812,3547433),(813,15033098265),(814,9076667379610442522774),(815,1819512527466643500),(816,2548009),(817,125358687567957),(818,3449143),(819,79170474680329),(821,8560320698774472663204),(822,1076465876877131958),(823,8117436686676624883865),(827,3547457),(828,86871082803225),(830,3252549),(834,3023177),(835,3481929),(836,2941257),(837,139102583685172),(838,10920940892388331913241),(839,14610298737421724516418),(840,846776247426293908),(841,756685010740740136),(842,1026900988382969956),(843,80273342496852),(844,6014296167251048366167),(845,1535784652907249672),(846,139104932864163),(847,127558718431395),(848,10200981528),(850,3514711),(851,16979877975),(852,9187559539626887897185),(853,1134987379439861884),(854,63475284052849770200481939),(855,1080944183911415920),(859,1112516666678747300),(860,963850593599782998),(861,1116978477548707905),(862,136904297840664),(863,123703111876632),(864,3481959),(865,1139530566855147724),(866,1108013067185733795),(867,9076766464300138512543),(868,819735405523927094),(872,3481969),(874,136351656353846),(876,1035908187637710950),(878,3449209),(879,136351522136116),(883,684627416702812184),(884,3416445),(885,1008886589873487968),(886,7674638263315883761806),(887,810728206269186100),(888,136349643087896),(895,123709487513684),(896,657604719426961424),(898,1116972980930379861),(899,70124191552762044587573382),(901,1720428389808480311),(902,9445602257235269116061),(907,85767544643609),(908,4464580496828169379881),(909,8302016732800855711828),(914,8523364128893101547655),(920,9187550532977523703905),(921,508966136084504593),(928,16643981365),(939,5030646705635671427502834873041016),(940,626472622134718654160500687036),(944,1121527164602982598),(947,76472970819332340091953300),(951,1031430430090764457),(955,626473529050466815860102471842),(957,1026900988382969909),(958,711649014467035166),(965,5387052824449413554269),(969,4990064567963310287404147288637574),(971,139102583701558),(973,75264155684703894810968198),(974,12885893184),(975,761192459732680839),(977,8412530547011919970441),(979,1117012568181407864),(980,6936791009568001917012),(982,13577880060690827116624),(984,9187519006130528878756),(986,636375536251859229494211821730),(988,16912769077),(990,131957435777167),(992,9335137994716411764893),(993,9335178538108174434461),(995,8781695141208258961583),(997,74356059200793093166407842),(1002,119860593524820),(1003,815235655193903188),(1009,1139543212379906212),(1010,1335417),(1016,8523220018653901873302),(1017,9150409303414520447096),(1021,9335083949870273822884),(1023,1139543212245418147),(1024,9335097462319832473769),(1025,1335320),(1026,136903627399192),(1029,1139536611148849264),(1030,1396163717603188767),(1034,16912769109),(1036,2064547),(1037,623994323909329235071898779811),(1041,68916889154720540321357977),(1042,8560329705973257527462),(1049,1139511323186667673),(1054,8560329705973257527465),(1055,1040432131183288470),(1056,10939539521),(1057,1585388571379613776),(1060,623994626029937016361509421204),(1061,8301958157414907936913),(1063,76473819180408546650243222),(1064,1867897),(1065,131957436039345),(1066,89464975227449398050234376),(1068,1116972980930379896),(1069,9335097462316812542088),(1070,1080990366486618164),(1076,74357498236005667501957255),(1091,9076667379610442629270),(1102,210013029621815),(1107,9335083949869669654692),(1109,59847953106111429574983815),(1111,1008906378532282399),(1115,188023401332823),(1116,1107989974220185750),(1117,846776247090651269),(1118,210013029589023),(1120,869294245831483545),(1121,3383639),(1124,3383607),(1125,154485544902678),(1126,436879402975092761),(1127,1071984270166614182),(1132,8523427186985137373320),(1133,13614165527149926465544),(1134,3383679),(1135,689133764974657566),(1136,12885426229),(1137,475422778704764485921533329460),(1139,14362001461),(1141,1067421288924741716),(1142,8560158547195238596744),(1143,1157562001754161216),(1145,3137889),(1148,74357793388417197140197542),(1152,74357830281905344559308966),(1153,3514721),(1154,9445872508949925167261),(1155,851279847053607069),(1157,869296994543542434),(1158,76171182117838041390874820),(1159,135802303979668),(1161,1153054008711545001),(1163,77380587539282836839481501),(1165,1661888742619406374),(1166,9445872508951536042172),(1167,1153060608666992819),(1169,9076622340864785694855),(1170,103366241001619),(1171,9445872513898734166197),(1172,59848580340445931772117127),(1173,9445872513898734067869),(1174,436896996771946521),(1175,689132662241525788),(1176,1720437186975481918),(1177,105015844151461),(1178,8781695141206178586793),(1179,1139511323186667668),(1180,9150598490336890331256),(1181,8892375584755768656008),(1182,4058752127205888016406),(1183,3383655),(1184,76171182117838041390874756),(1185,869298644079460514),(1186,9335052421375286984858),(1187,67708037108554362927185950),(1188,24764071998),(1189,8560329678483520290951),(1190,684630166153011332),(1191,8560158544446727987336),(1193,968374537145335958),(1194,8855121759155304194072),(1195,1153060605781213341),(1197,138550545940504),(1198,170428664832038),(1199,227053513662502),(1200,106115489980583),(1201,1157563658806239297),(1202,67707742001203571594543246),(1205,86871619936321),(1206,13691822245),(1207,3449175),(1210,3449161),(1212,70126220933327874010955926),(1213,51681207705638),(1214,83572547723273),(1217,1139514621721690274),(1218,9187334333253817720985),(1221,9150620975343705186369),(1222,14362542177),(1223,100617461989524),(1224,138548666343448),(1225,15033630807),(1227,125354526810136),(1228,936845489248256009),(1229,1139531116677685405),(1230,10201571352),(1231,1108009767241474203),(1232,9335097462319832735908),(1234,1724931989905834064),(1235,436899746758975519),(1236,1040454673118060696),(1237,85772108734599),(1238,9445602263832338882705),(1240,1139511323186667653),(1242,10920940892388331929625),(1243,16912449589),(1245,3514697),(1247,12080619572),(1249,9445602257235940229279),(1251,2433305),(1252,9335097462319832473764),(1254,117658348167263),(1255,824258248953725061),(1256,103366375415972),(1258,732917933985560745725237952520),(1259,25637150830),(1260,12101573072442370629640),(1261,12101573072442370629657),(1262,1031427681043259565),(1263,8892267487367984693388),(1264,10920981424784978264089),(1265,1085494515534733448),(1266,111225344864159681416273961),(1267,131956697014313),(1268,1139516821281816738),(1269,9076662876011016405140),(1270,9445602264933125603473),(1271,138553766936661),(1274,58035486812987758201766036),(1275,125357211164736),(1276,1396146123605008409),(1278,103366375415941),(1279,756695457309204614),(1281,99517749108884),(1282,815247201408360596),(1284,1085497268072390820),(1285,633901773564567400001813487778),(1286,1139510222534189209),(1289,85768417214529),(1290,105563586043929),(1291,105559626514457),(1293,7674534665130284777605),(1294,1134992876326625345),(1295,869296994543485073),(1296,9445602259984048185489),(1297,1130533811484336284),(1298,15301845076),(1299,7121298999747663904913),(1300,15301509173),(1302,1044961020249284777),(1303,702645114888167556),(1304,1153060604975915181),(1306,1040432131183337631),(1307,210014305050718),(1308,34156213156235533949059120),(1310,495453140528119846),(1311,136352327442496),(1312,62129319977047),(1313,136905372786913),(1314,105565935476894),(1315,1121523316177813670),(1316,963857191877664901),(1318,1026924081684324520),(1322,1107994922022486151),(1323,74960337616136971368841336),(1324,131957435981998),(1326,9224493560170953719986),(1327,125352446599252),(1330,210012559826975),(1331,1040435979809603750),(1332,7121289985950399873183),(1333,855784545857036423),(1335,111225344855152482161532969),(1336,77380587539285585618550941),(1337,8781695141205171814550),(1338,1040432131183132807),(1341,9445872482560169549986),(1342,495449291163623455),(1343,103366240837765),(1344,2064505),(1345,9445872513900143747260),(1347,131956831281236),(1348,1896075923242672166),(1349,77380144848956864553672879),(1350,9076843046387410083975),(1351,9445872482560035274900),(1352,124807187701924),(1353,8191286701271551254663),(1354,139104932995301),(1355,16644022392),(1356,8892371100950437871782),(1357,8449626707038779580580),(1359,9076622340864584360083),(1365,1116992773750194263),(1367,616563055420211393316076634262),(1368,9298023808193663434908),(1369,1031423832416747653),(1370,1108016912255041711),(1371,1107986125795221654),(1373,111225344837137533896237097),(1374,1040435979809603759),(1375,1040435979809628310),(1377,9076816013242291151026),(1379,77380107761785892322017296),(1380,47833118138390),(1381,8855301943827497287845),(1382,9187564012436163166344),(1383,1135026966690889852),(1384,8855121781692070961176),(1385,1080943081043664937),(1386,792725353370058887),(1387,1035947774888738918),(1388,1121500773102297223),(1389,12148039828),(1391,1008892084880941081),(1392,9297978755151536250903),(1393,125355601207437),(1394,1121500773102297238),(1395,1612345298226176038),(1396,64986515114354796263473287),(1397,860283745827127432),(1398,103366241173637),(1399,69519950026403262925840521),(1402,12101573076292473487368),(1403,77380587534779238151790760),(1406,4169432591648816554025),(1407,6678428501746964791380),(1408,16644866132),(1409,139100368904339),(1410,9445777906967457898660),(1411,136354743648341),(1412,2031844),(1413,968380035039142047),(1414,846776247694557221),(1415,8855513621256522236069),(1416,10921089541962830520356),(1418,1720435537305067551),(1419,981897982156210240),(1420,9335097462319832539309),(1422,6383334645262242160775),(1424,103366375415956),(1425,1139542110049312935),(1427,869298644079050780),(1428,1139516820879220884),(1429,18858582120),(1431,1139516820879220900),(1433,77380587498735597255950484),(1435,12101532530699875459097),(1436,108312969494662),(1437,138553498271829),(1439,16644833305),(1440,125356473065497),(1441,968378385771700374),(1442,1697914238821498888),(1443,5132071149981424160061995609325730),(1444,981902380337037398),(1445,16643981413),(1446,9335169515514481582200),(1447,1139540462862303419),(1449,74357719596934553157623974),(1450,89464348038150891455676424),(1451,9445872508951535780027),(1452,8412562074958963245224),(1453,125359358738517),(1455,15302393920),(1456,564558693400977921058842935454),(1461,76472970819338938034225314),(1463,163281839251494),(1465,16107995248),(1468,2064612),(1469,923346238124040346),(1472,125357211263001),(1473,9445602259978812637200),(1474,99516741582876),(1475,125354929463326),(1476,8892267488467496321164),(1479,15302311990),(1482,609136625549358428175966994566),(1485,14362124374),(1487,15034138649),(1488,131957436063918),(1489,1008928925903593630),(1490,936845489248256133),(1492,138555311210687),(1493,119861130453143),(1495,8412530547011919970436),(1496,8892375604550803300525),(1498,140754200436967),(1502,1153058410315260133),(1503,707149264204210309),(1504,1121526065091354820),(1505,7464543298107294035887320063410245),(1506,6457112614357020278920),(1508,1153060607526084765),(1509,1139547611433148645),(1510,74357424264358147300638888),(1511,1040457421158785193),(1513,1121527164602982497),(1514,1139534413736353961),(1515,140754200355045),(1516,4169450606599632306256),(1517,702640711069302809),(1518,4169428079251955064849),(1519,12101573076290526978065),(1520,227054990180374),(1522,1035925232349929606),(1523,3837386685927330594824),(1525,1031424932129906845),(1526,1031423832416821381),(1528,1139547611433148585),(1529,1540278906014588953),(1530,77380587593332633128894628),(1531,13577871053491303743536),(1532,1441249191900201020),(1534,139104932995303),(1535,15385021453371428806681),(1536,436896996973273110),(1538,1139547611097202752),(1540,463918594536169494),(1541,9335174025162362724533),(1542,1040457421293019305),(1543,25233924209),(1544,1031427680908943508),(1545,1040435979809603753),(1546,86871083065409),(1547,6494042131301458346120),(1548,1697904892972556313),(1549,9335178527112722751676),(1550,3800466176181140906025),(1551,981897982155882520),(1554,761192459732680849),(1555,131956831363177),(1556,626464157218677831915835392145),(1557,74357461301979076927676551),(1558,1860034479021023257),(1559,9335137996365948010660),(1560,8560320698774405283972),(1564,8191210140077684539527),(1565,1139547611097505980),(1567,1153060606586691772),(1568,1139547607875887252),(1569,8560081976655523029127),(1571,74357129229057803783684231),(1572,1031427681043259561),(1573,20871848040),(1574,14832672933),(1575,626467786025566779028117192836),(1576,1013431426018943123),(1577,1441187618913443888),(1578,8449626711987856973988),(1579,1396163717603188761),(1580,1135039063399170237),(1581,1860043827621445670),(1582,9335065917327406284959),(1583,210014103412791),(1584,170434436251703),(1585,1153058409979240617),(1586,9187509969790390550692),(1587,10330568524684251570196),(1588,9335137992517053178015),(1591,138553900974165),(1592,210014103674967),(1595,4990064567963310287404147288637573),(1596,860288145685758111),(1598,188023401275414),(1599,131956697145449),(1600,1117018061712441476),(1602,138550679609398),(1603,188022327271455),(1604,138553498476640),(1605,6678405983748827086872),(1607,9076843046387410321519),(1608,1139546507558756505),(1609,6678482547141717557264),(1610,626467786025566779028117192839),(1611,136894969708568),(1612,1157562001754292308),(1617,13577312605488242499632),(1618,1008926177124515936),(1620,1044931881915957381),(1621,8560329705974398263431),(1622,1121528813467394217),(1623,10330559516384411435016),(1625,68917036841276866993496089),(1626,869299743725289634),(1627,1040432131384615062),(1628,505136361888344150899965427844),(1630,3800421114893415137300),(1631,8707908163813707972805),(1633,9076870067985174806567),(1634,140754200354985),(1635,761195758468890759),(1637,1720492716003696702),(1638,1116979577060073497),(1639,117661570228361),(1640,77380587534781986460991645),(1641,89464348029142593159110664),(1643,9334876759546322518178),(1644,8264965591174996852832),(1647,436896996973273113),(1648,824254950418931862),(1649,824244503850426503),(1650,227056735281214),(1657,74357424264358147099312296),(1659,864770297587539993),(1660,100616253898804),(1661,9150409306713055330424),(1662,1139547611097522405),(1663,9150287705672744869909),(1664,55314223014629288371585052),(1665,8560320698773935521924),(1668,5829873772402676318229),(1670,9076622342513583374484),(1673,1044961022799282308),(1675,125356405858356),(1678,6678505071188846551193),(1679,72241841050086835198615702),(1680,1153058409173917865),(1682,9335137994713458876569),(1686,633901773896608793328585293983),(1687,761166618121920597),(1690,1116971880478679065),(1694,74356280534697629862477956),(1696,9297983259302731743356),(1699,9076622340864584392851),(1700,1153058410315161769),(1701,9335169517714511872120),(1707,9445854485198653915232),(1716,633901772974109457307273543839),(1719,1121523316176773159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695793 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac2df87ad09e1 0x1b4e2838401035e 0xf9c4ec83f11331 0x1b4c38083830736) (w 0x150c2be826304da 0x1e6c34986a70f9a 0x6ac00680070022 0x1a1c2118401035e)) (q (w 0x16b43e486a30da2 0x154297457d8a0e 0x66c1d487950e02 0x1b6440183890892) (w 0x3400380110afa 0x1e8420081ab0352 0x1a8c36086871082 0x10a621483a10a0e))) (q (q (w 0x1c043ca828918c9 0x200c1c4819b08b2 0x15d435486d909fa 0x6a400680070022) (w 0xe8442087a10356 0x206a144c4290f6e 0x8760d781a9043a 0x1c14485ab10b1)) (q (w 0x4434c800d0022 0x200a144c00d000e 0xa261d0828901f6 0x1a4c57a80611005) (w 0x1334279852706de 0x15042a187b7043a 0x1ad437489750bc2 0xbb423684af0d66)))) (q (q (q (w 0x114c5c2854d0f9a 0x1c00885750f32 0x10040d781a9001a 0x1f943e488410f42) (w 0x146451b86d88853 0x1c0088575043a 0x14ec36c4449801a 0x444ed8383148e)) (q (w 0x11660d5800d000e 0x1164297cd490f29 0x23744ba84490c12 0x100425786b10d6a) (w 0x1ae42e088410f42 0x3400880070512 0x1b62224c7e50f92 0x17e4354854117b2))) (q (q (w 0x1c00885750c12 0x1e2c3e64459801a 0x21043d0840108b2 0x1f240068011000e) (w 0x10a222cc4610fca 0x11ac34b45438f72 0x11642a18311002a 0x4400388410f42)) (q (w 0x1eea224c449001a 0x15d427984fd0446 0x1f2440284490447 0x1c14486b90fca) (w 0x443bd800d0022 0xa26214800d000e 0x10a63048311187d 0x112634984651005))))) (q (q (q (q (w 0x1c00885b90d29 0x14ba22cc7ab001a 0x201430485c100c2 0x1c008870488cb) (w 0x1e52297c7ab001a 0x201410e80610a4e 0x184349446588ca 0x6410e88030a4e)) (q (w 0x15d429784650f5e 0x1e8400680070022 0x119622c87ab1082 0x1b6427985270891) (w 0x1c00886a9043a 0x15d400c8705001a 0xe8400680070022 0x4aa10ec4590f56))) (q (q (w 0xeac1b183df01e2 0x191449f897503c6 0x15dc36b86cb0d9e 0x13342a085510782) (w 0x1efc3d281af0352 0x11943d583a10802 0x122c22c8223100a 0x87435c852f0926)) (q (w 0xa240068011000e 0x1a0c5ff801483c7 0xdbc1bf8af50852 0x1e8440284650f56) (w 0x1ae429782231082 0x340088007043a 0x25d41b883aa802b 0x15dc0f186cf075a)))) (q (q (q (w 0x1eac20087bf0f4a 0x124c245822308ca 0x13342a883c10a82 0x132c28c86d90512) (w 0x14bc0d781a9002a 0x34003801108b2 0x206200ac7ab102a 0x1c1400a87b30d3a)) (q (w 0x1c008800d0f56 0x75c27886d8802b 0x17f4161855f0ac2 0x10ec077811f0d92) (w 0x541b5836906da 0x16bc21e87a6835f 0x1a5c1d883b7077a 0x171436c41e3802a))) (q (q (w 0x88e2da8696843b 0x1104144c7050d2d 0x32940ce8c1f0743 0xec41db83bd03c6) (w 0x10f465243ad802a 0xf7e33282be8783 0x157c36c852109cd 0xda41b686011262)) (q (w 0x34c0004429802a 0x17041444449818e 0x119628c828888b3 0x13b427382590ae1) (w 0x964232877a84b3 0xedc1b6845906d2 0x32ca297c575002a 0x14bc3778c81087a)))))) (q (q (q (q (q (w 0xdb41b4825908ca 0xe8437384590aea 0x541de83b70762 0xb3c10489d088cb) (w 0xa22104c2990f96 0x16e434b4289887a 0x66c380452f8d2a 0xcb43be85439442)) (q (w 0xeb458b82090d92 0x11641d086e7063e 0xec41db8289194a 0x2c5a104c015077a) (w 0xe8437383ad0a86 0xec41db8289194a 0xcb43be8015077a 0x89418585dc8a87))) (q (q (w 0xa645e683e50b52 0xdb410485430d92 0xedc1d68b1706d6 0xc7c00a83b1077a) (w 0x1df2104c46508b2 0x17645134465830a 0x66c30c87010616 0xeb458b85750b96)) (q (w 0x32941d086e7063e 0xef41d883b70512 0xeea2a1c209002a 0xdb42ba85d3121a) (w 0x2c5c30486ab06ce 0xec41de83b7075a 0x150c3d3854d802a 0x11641b5836d0b52)))) (q (q (q (w 0x541de83b1076e 0x153410444598412 0xc2c51387008a87 0xa6c2a186190336) (w 0x2c5c2ba820908b2 0xe84373831f075a 0xec41db8289194a 0x1a5a104c015077a)) (q (w 0x82610486ef0b7a 0x3bc34b8061195d 0xa261b583690876 0x44c08f84650dcd) (w 0x1a5c58583428743 0x12b41d0843b0956 0x2c5c2e0836b06d2 0xec41de83b7075a))) (q (q (w 0xef41db83c1002a 0x1aaa1d0c0150762 0x1c043c58a210c12 0x2d021e0c19b095e) (w 0x24c436c82590a32 0x15d41e086b111ba 0xeb458b836906da 0x110437385c10412)) (q (w 0xedc21e8ca50802 0xf0600a83bd0762 0x10f425586970686 0xd0e00a83bd076e) (w 0x1be414484290d25 0xafc33486350c86 0x1b9c09183c10dde 0xd0c21d80ef0882))))) (q (q (q (q (w 0x1704104836b06d2 0x48e00a83a10d92 0xa2618582fb0bb9 0x1774172854d06b5) (w 0xef41db83ad162e 0xd7a1a1c0150762 0x17641d0c35b1266 0xa2415783430c12)) (q (w 0x17041b5836d0b52 0xef41db83ad162e 0xc8a144c0150762 0x542ba86091a5a) (w 0xd0e2da86aa8647 0x541d886970646 0x156c26683ba8647 0xc2c18382a90d56))) (q (q (w 0x1bbc14485a10646 0x12543be86970b7a 0x15d421e8ca50246 0xeb458b836706da) (w 0x541d883bd076e 0x6bc2798c4a8247 0x1df436c85c509ce 0x121c24a855f0ac2)) (q (w 0xda41b685ff0bfa 0x21640f18ca50412 0xef41db83b10246 0x96436c41af802a) (w 0xdb42ba84f309f6 0x87400a83b706d2 0x78e091885909f6 0x173436d88dd035d)))) (q (q (q (w 0x48e0f1812310b2 0x1b0c0d7c2230d55 0xef41d883b70246 0x8dc54d41e3802a) (w 0x8762518a928413 0x22d2111ca230999 0xaa600c82898b6a 0xc8e3e48c790ead)) (q (w 0x1ae21d6c5ab0e8d 0x1ae21ddc0df01ce 0x4ca1e0c105021e 0x18c35c442981ca) (w 0x1b435c445980d2 0x1794158446580ce 0x1944a544ab8b42 0x150e1c8863289f7))) (q (q (w 0x86c11b82430ae5 0x15363098bbc8487 0x152426345738b86 0x9ac07945498a46) (w 0x15f610d857081e7 0x2d522f0c26306bd 0x1345ca45e580c2 0x115e22b8146809b)) (q (w 0xde22ffc5150d19 0xc40af43798786 0x1674266837f005a 0x12fc3d843c38bee) (w 0x190e145820e8c03 0x882332c30b18b1 0x3544034221864a 0x1a4e220872a81ab))))))) (q (q (q (q (q (q (w 0x1a6606a87f7033a 0x1fbc3048d491a2d 0x170440387f50d32 0x29ca351c0d50fee) (w 0x1a9e21c847114b2 0x1a4a354c26b1471 0x13ae06a87f709d6 0x2f5c349cd170fe9)) (q (w 0x201c34c87ef0c12 0x1bcc0ef8a888d6b 0xc7c19a85fd0fda 0x21740c2877506b6) (w 0x1ad43fe85051876 0x110439584eb0622 0x3543fb88070c12 0x1fba06ac6a30f9e))) (q (q (w 0x35634980d50d32 0x1a2c06a843d0ff1 0x9bc5ee40d5900e 0x13ae4df80d48623) (w 0xd62345c66113f1 0x71c26484cb07aa 0x276c34484dc838f 0x2fc4cf43598a0a)) (q (w 0x13762e186c6817f 0x282a344c13d02e5 0x150a349c27913d2 0x172421d45438b8a) (w 0x15fc2fa4699823e 0x183434945f58bee 0x169c163843a8d27 0x1a8e1d78ba2858f)))) (q (q (q (w 0x6da2a1c5170a85 0xfec25746b580c6 0x146c65543fb8926 0x4740ba4493897e) (w 0xa8408c82d28d83 0xb8c1be46c78b92 0x1b4e12e85708d93 0x1ba625f851b1001)) (q (w 0xb601683d706fd 0x2cc01180410d2d 0x32dc08786968ddf 0x41434b472b8252) (w 0x8e41be474b821e 0x16ac437423985ba 0x10b446c8b0086fb 0x1d6a3a8c1c300d6))) (q (q (w 0x39c0748735031a 0x1d463a889cf0e1e 0x1eac13f82dd055d 0x60c3bf427f8532) (w 0x1a5c3e58115104e 0x8343778065056e 0x7b42e887ab04fe 0x1cac39a8cb70b8e)) (q (w 0x1d5e4a6820c84ff 0x9fc3ab823913a1 0x32dc0f685d10f56 0x217a13fc7510e56) (w 0x1a5c090872b8196 0x70c65b86910166 0x8e4127827f038a 0x71458087ab0ba2))))) (q (q (q (q (w 0x75c647427f84fe 0x8142af8cc28ba3 0x4aa3a8c26b13ca 0x16bc45a42a38546) (w 0x12fc0e58d128eaf 0x1dee12e82d68eeb 0x1e2e2e381f10f8e 0x2afa3ccc2dd1641)) (q (w 0x2e605c87990176 0xb9459080b3157d 0x171c05c85a905c2 0x1d1205cc299097e) (w 0x1dd411640bb831e 0x2e4008800503e2 0x1dd414c8a9e8eeb 0x91415a47998b8e))) (q (q (w 0x2a5a122c1cb0992 0x2ad4116479b8b56 0x1dd42748799048a 0x12fc2e380110172) (w 0x69c55940b98532 0x10745614775839e 0x152c1dc82b5045a 0x73c264839b034e)) (q (w 0xf4c263454b8006 0x260c2a38b470bea 0x13c1ca878b0ae2 0x171c0fa882509d2) (w 0xf4e25f8b190532 0xf4c34b80190d71 0x1f8c3e243d38172 0x1e3a2fac1a9002a)))) (q (q (q (w 0x21f23c5c77f0b5e 0x17d43e647998b56 0x15b41cd88248beb 0xad44c181f10f8e) (w 0xf4c00181cf034e 0x8b21e9c299097e 0x91415a855b0606 0x132c26481a706f6)) (q (w 0x7d41b481cf0a96 0x13a427387c70356 0x2e414c84bf0b8e 0x72c0d382448a97) (w 0x2092122c299097e 0x12fc2e381f514aa 0xf4c05c81af0532 0x6be14c84bf0eea))) (q (q (w 0x15fc17385ab0f91 0x543e285f50992 0x12fc2a581af0352 0xf4e0f186ae835f) (w 0x18428a8b45051d 0x171c1cb88688a97 0xc0c2b3855a8beb 0xdec15a84c90012)) (q (w 0x12fc1b380311672 0x1abc2a383428eeb 0x131c0e781230d2e 0x8b42ed87750996) (w 0x139c36281f1048a 0x2e414c85c709da 0xd0e25f81af0bea 0x7c448085e90ab5)))))) (q (q (q (q (q (w 0x176c20b822d0b52 0x69c1bd82b50012 0xda40e784cb0992 0x2e414c85c7048a) (w 0xd0c1c884bf0bea 0x1a7c61840b9835e 0x12fc05c80070352 0x6be00a87c48173)) (q (w 0x1464122c5af1161 0x18ba1a1c0b90a2e 0xdec3fd4417882e 0xd0c43545e98012) (w 0x17a21a1c0b90a2e 0x33343a245e9839e 0x48a357c8370c5f 0x105c2f481238d8e))) (q (q (w 0x138414c84bf0b8e 0xd0c1c883970172 0x1b1c5f68d3c8d8b 0x145c0d785c70532) (w 0x180a3bac0b909c2 0x13840a247a58b5e 0x14643d241458172 0x9223bac7750172)) (q (w 0x250c0e5855500fe 0x32d41a786c71a7a 0x5143ba82990666 0x138428b81af0b8e) (w 0x3164266407f8172 0x73c5598aed0062 0x12fc2e386c71a7a 0x138428b81af0532)))) (q (q (q (w 0x1fe362807f0172 0xdf2091c45b0245 0x19ec314844f0bd2 0x2cdc1bc83ff07fa) (w 0x152c2e686e31376 0x5c41d84bf0982 0x1cd443686c706d2 0xd0c091807f0fb2)) (q (w 0x108c1cb839109b2 0x146c28c84f30572 0x13841c18517035e 0xcd409240178172) (w 0x171c5338a5505a6 0x14e4215407f8532 0x2cdc00f83790cfe 0x196446189bb0bfe))) (q (q (w 0x173437286db0dc6 0x280a091c26b0a96 0x299c1698cb50166 0x1cd4091882700fe) (w 0x20ec1c182990b8e 0x1d2c169412390be 0x1f64436812308b6 0x13cc14c85c70982)) (q (w 0x145c0d7851b0a32 0x48e00b80b909c2 0xa6422d8d471a79 0xd0e0c78828828b) (w 0x641bec75d0e6e 0x280c65a85dd126e 0xff617281af0532 0x3a457680310445))))) (q (q (q (q (w 0x2cc03f8369039e 0xee45d585a907fa 0x299c52a82d30736 0x13840a28299097e) (w 0x171c05c8517035e 0x14643574017802e 0x4f424e816e8063 0x5e00b812280ff)) (q (w 0x145c00b824510d5 0xad200bc0b90a32 0x1dea091c1cb062a 0x171c11681d303e2) (w 0x2e428b81af0532 0x2ad40e94145802e 0x280c17d894303a7 0x6bc14c85c71642))) (q (q (w 0x88e00b80b90a2e 0x9162ee83b90ae1 0x27721fec1cb18a9 0x1d22215ccb51286) (w 0x43c53a444f8306 0x14fc55a842a89b3 0x2e428b81af0532 0x12fc2e381f509e2)) (q (w 0x2adc21544e1802e 0x145c0d785c7157e 0xc1c0e945398172 0xf4c57682fb1286) (w 0x88c27085390166 0x145c0d782990b8e 0x21aa0e9c0170172 0x13641e942238b5e)))) (q (q (q (w 0x2e428b829908b6 0xc04189814485f7 0x14e606f82fa89c3 0x35a29fc5af0fb1) (w 0x35e2e686e50c8a 0x155607080e907a5 0x1fcc29cc53913d5 0x2e428c85c708b6)) (q (w 0x167c162462983a6 0x4e415a80c10396 0x145c0d7829909c2 0x18a430180310172) (w 0x2e40e985191502 0x7d419186ae8063 0x171c0e781cb07a6 0x2e428c86290a2e))) (q (q (w 0x138430140c183a6 0xa6401880c1056a 0x2e428c8a810c52 0x33ec666403183a6) (w 0x20dc018898f039e 0x2a04314874503a6 0x1332018c0b90a32 0x2942a082c5805a)) (q (w 0x157c02080470af2 0x6c43b584f10aaa 0x63c38e81d707f2 0x10144da87510d1a) (w 0x190432a86870da2 0x9ac25f80ef0256 0x30c3f480611162 0x2a41bf8208899b)))))))) (q (q (q (q (q (q (q (w 0x15c45d08079075e 0x7d404384f10646 0x1dac3f880e90aaa 0x60c0c7871d0f1e) (w 0x1d1401884cd0332 0x171c54088370c52 0x145c2798299097e 0x5c05c851b0a32)) (q (w 0xebc1e1403183a6 0xc8c23e85710aa6 0x60c0ce878f1116 0xa6416b825d062e) (w 0x155406081f509e2 0x1e3c3b5811701d2 0x12fc2e38183031e 0x74c41b8517002e))) (q (q (w 0x1d14018801910fa 0x2e428c886d0c52 0x16a420c80c08413 0x51418185d9056a) (w 0x12fc2e382090246 0x21b400c887d0532 0x30605c85190062 0x21f4060811f1999)) (q (w 0x20dc31480190e8a 0x74c05c851910da 0x7c466b40c18062 0x15b44c182ae8247) (w 0x73c2f4812309e2 0x171c20b812107a6 0x145c0d78299097e 0x48e01880170172)))) (q (q (q (w 0x82639a80190e6d 0x9ac2ff83171619 0x64067887b0eba 0x11f420143238186) (w 0x1d6c430811b062e 0x63c0ce870f0efe 0xc8c43584050306 0x196414c80d70186)) (q (w 0x1b4437189bb0dca 0x35e10485cd0dc2 0x35c3ec80190fb5 0xbec09180d78f3a) (w 0x146c28c851709e6 0x30401881d30172 0x46408280d68247 0x146428b84f30246))) (q (q (w 0xc40e980b90a36 0x171c29c40d78182 0xff2091c0d703a6 0x5140098315187e) (w 0x11342ec84b5093e 0x105c20c85a90876 0x5c06b81230896 0xa6401880b90a32)) (q (w 0x229a091c5c7097e 0x275c16b41458396 0x171c14c855f09be 0x35c2e686db11ba) (w 0x30606080b909e6 0x35e047840b014d 0x7d44c18aed07a5 0x6bc06084f103e2))))) (q (q (q (q (w 0xc405c8517002e 0x48c2e384bf0532 0xc62db887e802f 0x2e6436801910f9) (w 0x3061ee83d71781 0x2b444ec86850c71 0x29a091c74312fa 0x157c3948123161e)) (q (w 0x296411285dc8247 0xb5e271877e83a7 0xbee185860f1ad1 0xc561d783b30951) (w 0x151c1e28c4d0fc5 0x13a40f489068647 0x69c35b8c111092 0xf0e28f84bf038a))) (q (q (w 0x39445d8cc70f51 0xac414e81e287af 0x202a0f1c2b7039e 0x1ffc0d74015802a) (w 0xaa62d782a887fb 0x19721e0c1130781 0x145c319444d8b86 0x10ae199842a899b)) (q (w 0x8fa00ac0150835 0x11f420641ab8356 0x1036205871a847f 0x343220dc5950eed) (w 0x13f426b44df95b6 0x7de30b81f689af 0x2f9a270c5050bc9 0x7fc202451f89fa)))) (q (q (q (w 0x1dbc04c8642880b 0x14e625f8bb1038a 0x1422f2ccb51825 0x16362c684e9049a) (w 0x17a623a849d0979 0x4e42ffc00907a5 0x7146814603827a 0x85a314c4bf179e)) (q (w 0xf0c26480270b02 0x12fc5e781c50c52 0x140c3ec43c38a72 0x86c558458190ca) (w 0x190630985d48c67 0x6443146438a52 0x57a32ac8730c8b 0xb3a32ec47d062e))) (q (q (w 0x1e7441b467b996a 0x1a1607382b68cff 0x152400783950999 0x572266c5bf097e) (w 0xcdc198830d00f2 0x71401c858c861b 0x282425f85c5039e 0xd6a01cc517078a)) (q (w 0x2e222c6c3090c2a 0x6443246878822 0x10f42d788a08d5f 0x15ba362c01910ea) (w 0xe4c0ba83f704ba 0x1d432e456f823a 0x1b1e08b83d30aaa 0xe9a362c6c510c9)))))) (q (q (q (q (q (w 0x34ba1bcc3a906f2 0x1c6e45683a989fa 0x12fc0e386290c45 0x148469785071132) (w 0x22b42ba871b1146 0x1c6e43f886f0fd6 0x13dc44c8d210c45 0x290c4518d2f10de)) (q (w 0x21bc38d88b30a6e 0x21fc3f584ad115a 0x1c6e1928c088a6f 0x334a29bc43d0a6d) (w 0x2fe4054450d8a1a 0x11ec0af816905da 0x1db4207807b1096 0x6640c78acf0e3e))) (q (q (w 0x319c24e84a30186 0x60c339863d0f22 0xc942218747185a 0x7cc05a41698a6e) (w 0x2e540268a47010e 0x2fcc0cc83830e3e 0x16fc1a382b90d4a 0xafa339c519097e)) (q (w 0x3ec19286730cd2 0x228c4f781830f22 0x110c3a3886f0962 0x5a60b4853703fe) (w 0x347a339c4ff15f9 0x10f443f474b809a 0x21ba0b4c1690ea3 0x1984161477593de)))) (q (q (q (w 0x12c43a8466193c2 0x1d4629b84430e8e 0x228c4378bd713dd 0x12b40b488ef0ea2) (w 0x31e45f589aa82d3 0xb4c3c881fb0c5a 0x3bc07b88b9156e 0x5c14c87470f9a)) (q (w 0x1c7c130879081ef 0x98c13481d70306 0x81c1018839156a 0x1db40d88b27120e) (w 0x30c067898f0562 0x230c31e86510256 0x228c28280f718fa 0x35414c8775002e))) (q (q (w 0x20842e181ff0f9a 0x1d1c29b806102d2 0x21bc21e887f0886 0x5a643785bd01ef) (w 0x98609e847508bd 0x333a22fc19f0e3d 0x20f447683ef0d4e 0x7b42d2829f119e)) (q (w 0x14de0b48756853f 0x188a38fc5050fd5 0x1c7c4518899002e 0x113238fc5b91042) (w 0x4ec5bd47519a82 0xdfc0cb876d120e 0x8b45e08a090066 0x2ed42b48bb10afe))))) (q (q (q (q (w 0x2b843e68bd3097e 0x14dc44682b91802 0x141445147758eae 0x1dde27987750a0b) (w 0x20e43098bd70a09 0x16e444c86230eee 0x1c7c3f587571166 0x2592282c7eb0a26)) (q (w 0x25c12e839b009e 0x250204bca5907de 0x9645ca83af0006 0xe6c5ca471f897e) (w 0x20e43ba89ee8eef 0x14743118bb50c26 0x1e42311c8a30eae 0x108c53e871f012e))) (q (q (w 0x146431185bf0572 0x27bc5e9855f097e 0x14dc44688a30eae 0x22340728a1c8c47) (w 0x18c445b47758a6e 0x188c0ef85050712 0x14dc446848f0fd6 0x1e444fe87508a0b)) (q (w 0xa640c88185164e 0x14dc446875701aa 0x141441088390b7a 0x18c619a89848c47) (w 0x1db4318817f0f21 0x1d5c06a82991182 0x1d1c2de8537111a 0x20e428288210c46)))) (q (q (q (w 0x42c0c587908c47 0x108c223877513d6 0x35431183470b86 0x22343ab85051042) (w 0x228a282c5bd0a6e 0x2f5c44c46319482 0x1d4627e85071146 0x226232dc5370cb5)) (q (w 0x228c69084f789ee 0x35432186130b7e 0x14142de80530eae 0x71c314477b915a) (w 0x141c4518899097e 0x1dec45984f309fa 0x16f4029875701aa 0x1d5a283c8ad0a0a))) (q (q (w 0x14142de80530ea2 0x141c30e88b3115a 0x1bc22f47518a6e 0x141c41c8cdf0e8e) (w 0x117e29b888d0a0a 0x111c097813113d5 0x108c22f88210b86 0x1d5c2de80d50a0e)) (q (w 0x4141ba41318a6e 0x1dd415c84df139e 0x20e42e1865b0e8e 0x16f428280d50a0e) (w 0x1dd43a343758eae 0x3541ba882119be 0x14dc44687570b7a 0x228a1bac5071072))))))) (q (q (q (q (q (q (w 0x2b344f181c509ee 0x281442489ee88bf 0x1d44098837508be 0x16f406a80530a0e) (w 0x35645687570a0a 0x21bc06a844110fd 0xdd643787570263 0xcba22fc29912a5)) (q (w 0x16d406a432f83da 0x14160ef8a3c89ef 0x6c452380d90c01 0x194c102868d03ae) (w 0x96206cc06112ea 0xf6c0ab45378706 0x333c5468b9487b7 0x1a3606c86ce8cb7))) (q (q (w 0x10045e9855f13ca 0x277a3a8c51304d6 0xb4124475780f2 0x1fd427586de8eeb) (w 0xc7c1988cca89d7 0xc2c1af835b1462 0x1dee2d7885e8dbf 0xf4420983e91525)) (q (w 0x21c03180ab0146 0xa7406f82b087d3 0x4cc07283e88f4b 0xd443d284590d72) (w 0x1ebc510861306a6 0x217a1a8c16111be 0x18241ba84598b6a 0x2123d4c7af13da)))) (q (q (q (w 0x9dc57580ab07a2 0x5fc3c040858436 0x1d7443880e706a2 0x9de3d4844301ca) (w 0xd46185860906b5 0xc2c3498a4d0509 0x1ebc142c35f0516 0x217a1e8c30b0c1a)) (q (w 0x9741ae46938cc6 0xa2c2948d210aba 0x1ebc4a183070f32 0x15761e883751226) (w 0xf441ba86130f31 0x250c275455d8aba 0x1dbe3b784ea8f33 0x1ea623984791691))) (q (q (w 0x14123d6c30b09d5 0x16ec27547b1864a 0x250c0e582b68f6f 0x2ec219bc3370662) (w 0xb6a3dcc4bf0a2e 0x28411342db8652 0xca6235886e8143 0x27aa3ddc5af10c5)) (q (w 0x94405547bf8b32 0x16f427542518816 0x7b40648a668f8b 0x1f1e00c84f68193) (w 0x1f365d780df07a5 0x21ba3e7c7c710d5 0xa123f2c87f01aa 0x16dc3f242858616))))) (q (q (q (q (w 0x1fb62da87e48617 0x16f443047ef8412 0x1fce2db81688fe3 0x1fd643080191675) (w 0x21823fbc5b50fb1 0x127413047f98b6a 0x127600c886a84c3 0xf4a3fdc5b510d5)) (q (w 0x1cd23fec1210232 0x16ac3f247ff8b5e 0x20162d7875a9003 0xb32403c5b709d5) (w 0x2192405c0430082 0xdd43a348158b5e 0x11a4236875a9033 0x206e2d7886088db))) (q (q (w 0x21c2412c6af10e9 0x184c2b846498c92 0x1a363468ca29083 0x5323a8c7510fa1) (w 0xc8c11d47d18a32 0x203a20dc6e90836 0x1d4440e48458f8a 0x1cb425f86050932)) (q (w 0x1f4440487970882 0x14642df85d5108a 0x204c21e87968ea3 0x1d464078c850ea2) (w 0xdfc26481cf0a65 0xe6c1d7890d0ab6 0x13a4273821b03e6 0x18a20f9c4bf00a2)))) (q (q (q (w 0x2f0c57a47d18a32 0x1cc42af84010a26 0x1d1a40ec519097e 0x201a422c131033a) (w 0x7439a4847802e 0x211642388449093 0xc82425c1310e8d 0x156c299432186c2)) (q (w 0x12fc3de873086c3 0xfac209455b8a32 0x104c2ad80a68827 0x12b428c84bf0e62) (w 0x303435383208ab7 0x1ef628c84bf03da 0x25aa272c4e50d4d 0x178c52e8433055a))) (q (q (w 0x2ce426489c90867 0x12b422385f517ae 0x1ef400b8c4f000a 0x178e25f8519108a) (w 0x178c5e085530865 0x9641d783f3058e 0x2f5c22384e509da 0x12fc39884ad0b7e)) (q (w 0x10ce3de88450a32 0x1d42272c0170f89 0x73422844338866 0xab423889c90ae2) (w 0x640c587810216 0x10cc220801d0f7a 0x146425f8731002e 0x211467e8751108a)))))) (q (q (q (q (q (w 0x106452e41cd8ea2 0x12fc2fa8b390542 0x139441342ad8a32 0x1d440e685730833) (w 0x25d4368881c8867 0x1d42228c6f30dea 0xc2a0e6c1cd0832 0x18240f88a470d4e)) (q (w 0x146400b84eb17ae 0x5c18584ea83e3 0x1c3a20ccbd70c12 0x16f43ec886b0e66) (w 0x9c2a0823d0ab6 0xab44a0802d0992 0x87c1b782450832 0x21041d78361121a))) (q (q (w 0x1cc400b84eb03e2 0x18242198519097e 0x7c60e6875117ae 0x7c428c829f0191) (w 0x3263a88433039a 0x1fc20e6c37b0011 0x32400b84eb087a 0x16d441341f18ea2)) (q (w 0x21c4081861c843f 0x9160b4888c847b 0x912115c3ef0455 0xa7e3a880c9108e) (w 0x110c00e801910e1 0xab408188e6855b 0x5c27581f1053e 0x1d52064c7510192)))) (q (q (q (w 0x7c6397877902f2 0xc8214fc5b70489 0xb342d2883d0872 0x14840f685bf059e) (w 0xac0178156855b 0x15642fb842d0902 0x291430e806b05c6 0x1ed411c813f0682)) (q (w 0x10f414887fd1952 0xb9c0f681af0b7e 0x1b4c1f983b9075e 0x20f42d2883f0b3a) (w 0x324156825d14b2 0x67439b402f8a42 0xc862d188728523 0xefc41643418b66))) (q (q (w 0xd8641888351052 0x1d0c39f83bf0e6d 0x31e41b083410e76 0x5a413f82af046e) (w 0x1ed411c84470c0e 0xbc2df81ed035e 0x97452c883d0b4a 0x148406482e7055a)) (q (w 0xb9c30387f284ff 0x218a1a0c4eb0a42 0xd84413437b8b6a 0x111c13f834086c3) (w 0xb74348402f805e 0x2cc2fd822d03aa 0x8540208071071e 0x6bc0178ca9041e))))) (q (q (q (q (w 0x1b4c1fa8ba103da 0x296441e85a5107e 0x148406482ad04ba 0x4fc0158a1a805f) (w 0x43c1978215071e 0x1234094810b025e 0x20f42d2883f005e 0x1b4c52c8ba107ea)) (q (w 0x14840f681af04ba 0x29409f402f855a 0x34f419782150056 0x1234094810b025e) (w 0x8f2038c1ed035e 0x6bc3da834112d6 0x16fc0f6852105ce 0x4940598b2106c2))) (q (q (w 0x7b429082e70f6a 0xab40d782390b7e 0x1cbc67b87548253 0xd04310823c827f) (w 0x845018157027e 0x31e469e802300d6 0x4a408a8165037e 0x7b40d787b50472)) (q (w 0xf9c1f8807105ce 0xab402784390736 0x1dfa010c5bf0a42 0x2b2422c41298b6a) (w 0x187407b83610252 0x75415384851606 0xda408a85fb0bca 0x84654820f0e0e)))) (q (q (q (w 0x7b40d785bf00e2 0xebc07782ad05ce 0x10e41cd83f107ce 0x29cc467804f0a42) (w 0x3240f6802f126a 0x3245c740218a42 0x2122010c021005f 0x2abc27540718b6a)) (q (w 0x4a6038802e81ef 0x11ba09fc6150b11 0x135433a865315d6 0x241c55e831f043e) (w 0x1e8c0d88ae305da 0x4fc14c898f0562 0xa8a0b2c9e7035e 0x30c0a9890715d6))) (q (q (w 0x24cc051846e837f 0x274452681b115c6 0x19d4329863f037e 0x279c09381af09aa) (w 0xbb45b041bf863e 0x2b640d7813f037e 0x3bc0208b5f0aaa 0x155453a811b008e)) (q (w 0xa6409f87f702ca 0x6bc06485b709d6 0x4a40938021005e 0xd3c4a1835e827f) (w 0x2b9455b8aaf0c2a 0x59609389ab078e 0x2d7a0dfc44d043d 0x2cc07589fd1286))))))))) (q (q (q (q (q (q (q (q (w 0x16fc0b28a35037e 0x4a40938021035e 0xbc0648299027e 0x49451a894282cb) (w 0x1400184df043e 0x10f40b282b1175e 0x49c01081af0b7e 0xbc06482990252)) (q (w 0x5962d9882c824b 0x49c1be85b90195 0x4941a3843d06f6 0xbc0648129027e) (w 0x10f443940cb900e 0x110c081c1030f6e 0x49606581690192 0x4a63ad80190eb9))) (q (q (w 0x324092843d19a2 0x32c0b486070042 0x2b40c78cf6824b 0x8dc25b89ab13fe) (w 0x2bdc1588b5915c6 0xa640a4818113a2 0x110c21e82090c0e 0x29245178bae827f)) (q (w 0x4fc4c18ab7146a 0x110c2df8299087a 0x32409281030292 0xbc2218021035e) (w 0x3245b980cb02d2 0x32e1998abc8043 0x325a081c5b90fb1 0x1cec21181258b72)))) (q (q (q (w 0x173a09fc4410192 0x5842dd819b0322 0xb1c25382590ba6 0x13ac2d282cd0136) (w 0x16fc58584dd066a 0x26c0c2877e8137 0x324017813f0b72 0x32409f809b083e)) (q (w 0x2d04275409b805e 0x6fe5a087b682c3 0x4fc0648b410f89 0x26e09f809b142e) (w 0x7b60648b81027d 0xa644fe80cb1285 0x4fc08f84248197 0x7b406584eb0192))) (q (q (w 0x6bc017809b0ffa 0x32e00c88488137 0x13da09fc5b50fd5 0x1a4c093801d0196) (w 0x16d451240cb888e 0x32404d80ca83db 0x218204dc021005e 0x8de06480cb96b6)) (q (w 0x55a010c09b0042 0x1844173409b88ae 0x2e3c010851d046e 0x2ed401042378192) (w 0x20e40648164847b 0x8411e86130c0a 0x3245a0880682cb 0x16d40178849046e))))) (q (q (q (q (w 0x3240df889884ff 0x181443f84410e8e 0x9fc11b8021047a 0x5940ce82368193) (w 0x8411e86051096 0x5964c682368043 0xbc010812700e1 0x86064842302ca)) (q (w 0xbe3ad80e915fd 0x16fc064c51d0c81 0x2e541d78c9482cb 0x6fe25f8a590ae2) (w 0x161211bc55503c5 0x18a45e78499004e 0x146425f85bf0baa 0x12fc0e387d0847b))) (q (q (w 0x7b41e181c78a42 0x14842ef83470452 0xf5a13fc5b709d6 0x2f4c0ea42a3862e) (w 0x2c74109839510a6 0x1a5c0f788ab09f6 0x37460080ef01c6 0x4a438782a300de)) (q (w 0x62c0cb819f0efe 0x110c2208861192e 0x9fc39a886f17fa 0x7b206ec5210042) (w 0x21bc2df8643038e 0xe144378807070a 0x16d406ec0dd104e 0x216c277846481c7)))) (q (q (q (w 0x14843e280190cc6 0x1fbc06e80e30fca 0x8f44cb40e381ba 0x38e06e80e30882) (w 0x1f1213fc8dd18bd 0x218206ec0dd01c6 0x1922071c5b50d7a 0x822151c4430882)) (q (w 0x9141518739087a 0x2bb427540e381c6 0xab62dc88608547 0x209c00c85b50c45) (w 0xb1e06e84411052 0x13aa16ec5b51071 0x37423085bb0a12 0x1b7a197c60917ae))) (q (q (w 0x38c11386b111ba 0xcbc3db86090882 0x2ff45eb886b10c6 0x325c43787ab0c12) (w 0x2f5c331432f858e 0xcbc3f286090032 0x1e02197c2c70882 0x2f4c38f89a7012e)) (q (w 0x16e443984bf0a32 0x16fc0b2887b0802 0x177c25680210572 0x110442f846901ba) (w 0x7b4197433381c6 0xf3c0538666866b 0x1f64435845110a6 0x31c41f7804b0182)))))) (q (q (q (q (q (w 0x2a3438f89410b6a 0x15342af87930006 0xcd425f851917a6 0x8415c85bf0666) (w 0x110407184ad01ba 0xb1e19785df058e 0x644c8432f8e6a 0x1cd2197c2c7065e)) (q (w 0xcd616383338b72 0xae42df856d037d 0x1cba0dfc5190042 0xcd439d8519029a) (w 0xb1c4ad814d858e 0xe5c18482368683 0x5341a0871f0906 0x37401082b90b7e))) (q (q (w 0x1cdc39780e3095a 0x1cec28c8743065e 0x26420a6c2c7066a 0x53439a83411816) (w 0x1cbc19a873b0a32 0xb1c39780c9058e 0x75c16040c98b7e 0x123c379896f12f6)) (q (w 0x16cc39d83250e16 0x32407180210e6e 0x3242ef8962829b 0x1dfa11bcbd701c6) (w 0x138c016870f0d6a 0x15fc2c18bc1033e 0x2f4c5eb8793046e 0x16d443184bf0a32)))) (q (q (q (w 0x37401082b90b7e 0x8de0a680c901c6 0x2fc52e82e502e1 0xc542b4822d0536) (w 0x7445eb841d0c3a 0x8a425680dd0b7e 0x2f4c25f80c9068e 0x180205fc3b301c6)) (q (w 0xac427542c18cd6 0x38c0c580c88563 0x132405f837e858f 0x2f5c3dc857f1782) (w 0x3743c980030016 0x12fc28c80e317a6 0x18742df80210572 0xc163878111be))) (q (q (w 0xae42df8bd70f26 0x5342ef8347095a 0x12fc01080c901ba 0x8dc4398bd30a32) (w 0x2fe2d9880701c6 0x2fe05f84411339 0x144c07c80550245 0x6c412f838306de)) (q (w 0x15c412c8bc1079e 0xebc2a889a10182 0x12fc1a384ad0b7e 0x9ac0718bd30a32) (w 0x1d1c5eb86050e86 0x37439480c9017e 0x48e1f7874a81f3 0x28e40e484870d11))))) (q (q (q (q (w 0x97c13584010a26 0xc941dc85710da6 0x18143a1818b0e46 0x8406e80c90e52) (w 0x2f5c0718bd30abe 0x307a0a6c0bf0e8e 0x1c8c07c814d0246 0x12fc28c8bd30316)) (q (w 0x38c15c85bf0e76 0x32401080dd068e 0x144c4a48ca281f3 0x324071826b064a) (w 0x347a091c55f0042 0x12fc02680c9068e 0xfbc2df80210572 0x53606e87df0a32))) (q (q (w 0x48c0a6818b0ee5 0x48e07180c901ba 0x1340c58d1f0f19 0x48c44a84bf0a32) (w 0xae42df856707de 0x32401080dd068e 0x110432a412381c6 0x48c5e9814d9132)) (q (w 0x48e07c80e3017e 0x53607c80bf0299 0x15f211bc44101f1 0x3052163c5330b22) (w 0x96412f83b5014e 0x2ff42b886d310a6 0x15440608bc10796 0x1ddc32d87e50d86)))) (q (q (q (w 0x12b415c85bf0952 0x32401080bf01ba 0x2f4c28c84bf0246 0x29e11b80e3029a) (w 0x12c05580971829 0x151c12c88530826 0xc3f2837f1782 0xae42df87770cb6)) (q (w 0x8405f80dd095a 0x29c1d983b90192 0x5345e98519097e 0x25e07c844101c6) (w 0x16ec04b40a78b72 0x48e092809681f3 0x24bc2c384610141 0x2ff424e81970252))) (q (q (w 0x6424780f909d6 0x32407183250246 0x1f9404b84c10042 0x25e06e80bf0882) (w 0x25e04b80a70e69 0x214c2b8825f0151 0x285409c87788143 0x1d72053c19d030a)) (q (w 0x3c2ff40bf8686 0x3765a088808193 0x30c0c787670251 0x315c01040e38846) (w 0x319c31e88c9012e 0x38e0f6824501c6 0x11ec62884750191 0x48e00980c881f3))))))) (q (q (q (q (q (q (w 0x2502092c5b302d1 0x53625f81f318ee 0x8de0e781cd0c01 0x74c2ee822500a1) (w 0x250414e83b314ba 0xae438f84bf07a6 0x1052172c5bf0042 0xc301815900ea)) (q (w 0xcbe0f68244862b 0xf3c06480c10141 0x6743bc40a1897e 0xb0c6b78bf28193) (w 0x1be4379863512de 0x25c07d832518be 0x290c22342c38042 0xb0219ac097024e))) (q (q (w 0x20a2160c519097e 0x7c21a0c8270032 0xaac16f80bf0586 0x5d40e9841d14ba) (w 0xecc06082c10016 0xfbc025855f0da6 0x7cc0a6822b009e 0x12e425a81c70e3e)) (q (w 0x111c19a8bd70c0e 0x49c01082b90b7e 0x2e28c84eb012e 0x12e122843d0ff1) (w 0xebc4dd8537074d 0x73c103837f0cae 0x2f04264836f0362 0x146425f84eb0b7e)))) (q (q (q (w 0x251a027c09700c2 0x10d40c1825504ae 0x1d8427480510872 0x13c2a085790abe) (w 0x144c13580d90d9e 0x1f740258cfd1112 0x2c21e823d1056 0xae42df84bf0a32)) (q (w 0x2e27580970042 0x12e005843d0195 0x21cc00c81ed01a9 0x13e025800b0b72) (w 0x159c2b482ef015d 0x13ac0ff80e280a3 0x218404b802110be 0x1754303832e815f))) (q (q (w 0x218405787d90a42 0x2c025804f104e 0x10f4414400b8b7e 0x16d4283404b9056) (w 0x2c21188610c92 0x132462c82b6809f 0xb940e781a70582 0x2be38f8431072e)) (q (w 0x12fc28c823d0c12 0x21c415688811aae 0xae42df84d1009e 0x13ac00581650042) (w 0x33145b5832e809f 0x18545eb8165035e 0x2e02784eb0016 0xae42df80af088d))))) (q (q (q (q (w 0x12b404b81270042 0x146425f81650016 0x13e2758bd70c12 0x2c04b81ff1682) (w 0x16e406e40af89d6 0x12b404b804f0fb2 0x13e05784eb0016 0x5941c281c716f1)) (q (w 0x2dea027c04f09d6 0x3c2668907133e 0x8b414d85db0a86 0x2f4c2b484eb0f72) (w 0x12b404b8127088e 0x2be25f85bf0016 0x167c17588cd0191 0xe5c52381d7015e))) (q (q (w 0xa6c4838021009e 0x12b404b8127088e 0x15a427587b9045a 0x1ab2057c00b17a6) (w 0x10c421c8369133e 0x176c11b80af172a 0xae42df822d0536 0x1ee425f851d0042)) (q (w 0x49c223854309d6 0x2f4c2b484ad012e 0xdfc30040af8016 0x2bc00381a90d3e) (w 0x2c2758b410a3a 0x67404b40af812e 0x25a064c00b017f 0x2f4c2af85130d1a)))) (q (q (q (w 0x26a43a540d98016 0x36413687090142 0x2c543bc81171336 0x14645e984510abe) (w 0x20d45a08061097e 0x16fc22380c90fa6 0x25c25684eb024e 0x2c02780210572)) (q (w 0x13c10f88388143 0x28404b800b033a 0x8f40f640a1815e 0x16fc5f8804f1072) (w 0x2c05f80a109d6 0x15546558446815f 0xe5c58183d2817f 0x13b410a8ccf0c3a))) (q (q (w 0x7a4129856d1952 0x2d7a05fc0bf140a 0x2f4a064c04f0192 0x25c09384bf017e) (w 0x1754027800b095a 0x28429085bf09d6 0x27da050c0c9015e 0x13ac0278827047a)) (q (w 0x2be04b800b033a 0x2fe0058bd30191 0xfd41f9804d02dd 0x19b43698a5905c6) (w 0x97406484bf067e 0x2bc05085bf017e 0x13601082b9009e 0x13602685190191)))))) (q (q (q (q (q (w 0x176c58b8b7b0a91 0x19b4483829b05c6 0x12fc5e985430ad2 0x1e844968b411052) (w 0x2c27585bf033a 0x8415c8097063e 0x285402780a1009a 0x2e0058097009e)) (q (w 0x2a026c0050549 0x174473404f8b76 0x25c093800b054e 0x12fc65f8bc080bb) (w 0x26452340a18a32 0x28462784350aa6 0x12fc02e83b3128a 0x1405e85a70a32))) (q (q (w 0xae400582a7054a 0x56418d40058042 0xb1c2fb86090dd2 0x48c2a880c10be2) (w 0x2f415280b7000a 0x2c15382b90b42 0x2f4c28c84bf0042 0x5dc0ce8376800b)) (q (w 0x10e421a83d3014e 0x9641c2849304be 0xb1c0e685710da6 0x105c09185511782) (w 0xa9c04b85bf000a 0x146425f8bd30016 0x11fc091400580ba 0x674470409988ee)))) (q (q (q (w 0x2860058097070a 0x179c627804d14b9 0x86c21885330aa2 0xae42df857104b2) (w 0x17400582a70042 0x140508519097e 0x10f467e87f117a6 0x1fc2002c00b00ba)) (q (w 0x10f4005857117a6 0x17467e8005044a 0x10f40ce87f0800b 0x2384005805d012e) (w 0x26a427381bf070a 0x16fc04b8127087a 0xa9c02e8519097e 0x1667e80050016))) (q (q (w 0x16f4002804f10c5 0x16dc00540058016 0x160058005136e 0x2f6a005c5b510c9) (w 0x77c0794021831e 0x13e18484ea809b 0x1fac0818a950fbd 0x4fa02ec7d90b6a)) (q (w 0x1f6a04bc7d90032 0x28da04bc097087a 0xd4427540a1934a 0x1c0c17e874e814f) (w 0x6143b9819b0322 0x29043ed84410e52 0x1f7400287e10f2a 0x182402e87e7012e))))) (q (q (q (q (w 0xaba02ec7f70fd6 0x4aa04bc1cb060e 0x1fa202cc05901a2 0xd6a02ec05d0b5e) (w 0x1ca057c35d09a6 0x1ca205bc0ab174a 0x9fc36d40bd833a 0x30607284ea817f)) (q (w 0x252064cae509d5 0xa7427540d1810e 0x5cc11c80a281b3 0x38e4fe84ea81bb) (w 0x186c34c859f0bed 0x1112079c44b067a 0x1eac21185cb05f6 0x16bc643877f03c2))) (q (q (w 0x40e2e686db1186 0x241403d827b0609 0x182c63485e90faa 0x5241c587ab0822) (w 0xbc04386ec827f 0x59c186414d8eb6 0x56619882830dda 0xc5c0ad892f0895)) (q (w 0x181c43685b109d6 0xe2c09e899b0bd2 0x155c07941658292 0x2a4022824f0d92) (w 0x24bc0b3813b036e 0xc5c32e815d0aaa 0x5241c5815909d6 0x12d4303807b0f56)))) (q (q (q (w 0x4ee30383ec81e7 0x56c201806304a1 0xe2c3d580e51852 0x39604783170292) (w 0x7d400b853112f1 0x15bc1fb87251a3e 0x112c3638393023a 0x3cc3ea808f01ca)) (q (w 0x12ec25a813b09d6 0x5d4072c60f0c0e 0x1b1c25e8087023a 0xe2c250899b081a) (w 0x112a079c13f0292 0x4ee30384b51872 0x1ec00286b50895 0x128c04f812310ca))) (q (q (w 0x103442f886b090e 0x12f4072813a82b3 0x5241c5840d02b2 0x21c27580f3027e) (w 0x2f2425d816481e7 0x100a079c4eb01e6 0x13ac18b80f30aaa 0x3ce09f81490716)) (q (w 0x4ec2f481590979 0x21c09f81490716 0x4ec25086c08277 0x12840ac413b810e) (w 0x4ec0b280e5097a 0x39609f81490716 0x4dc4078c0910c9 0x217c077811b063e)))))))) (q (q (q (q (q (q (w 0x4f44cd807f02e6 0x21c07284b3081a 0x39607982a7095a 0xc14011808d01b9) (w 0xf4c3e18075062a 0x175c26780cd10da 0x102c259840d0c06 0xe2c3d5840f0976)) (q (w 0x336072813f0292 0x181c43685b101e5 0x3340a4838b097a 0x4dc04f8864819b) (w 0x33424384a110be 0x21ac25680f3054e 0xc4c27540cd827e 0x3960de84ea81bb))) (q (q (w 0x13aa079c8c109d5 0xacc275413b855e 0x4fe16a84ea827b 0x13aa0acc8b909d5) (w 0xad4275415b860e 0x59615b84ea82bb 0x13aa074c0e909d5 0x37c27540e181c2)) (q (w 0x39e07384ea81bf 0x13aa0b3c1c309d5 0xa6c27541738532 0x6f618084ea82ef) (w 0x13aa0dfc30309d5 0x72c27541c3838a 0x71e0e784ea838b 0x7520e5c2a703a1)))) (q (q (q (w 0xc5c27541cd854e 0x74649b84ea839f 0x13aa0e9c92b09d5 0x274427541d5929e) (w 0x7c631684ea83c3 0x13aa0f9c9b109d5 0x263c27541f5920e 0x8de53f84ea8457)) (q (w 0x13aa11eca3109d5 0x260c27542519406 0x9764f584ea84b3 0x13aa12fca5709d5) (w 0x2acc275427f956e 0xa6654884ea8507 0x13aa08bc11709d5 0x2a3c275429b939e))) (q (q (w 0xa963d184ea853b 0x13aa155cb4309d5 0x2cbc27542ad9652 0xace59084ea855f) (w 0x13aa15acb0b09d5 0x2ccc27542b7964e 0xb0e59184ea8583 0x13aa163cb8309d5)) (q (w 0x2b6427542d59442 0xb8e56384ea85bf 0x13aa172cbeb09d5 0x2fb427542eb924e) (w 0xc0e62084ea8603 0x13aa182c7d709d5 0x18ac27543078cde 0xc3648784ea8613))))) (q (q (q (q (w 0x13aa189c7c109d5 0x18ec27543179792 0xcbe22d84ea8637 0x13aa19ac84f09d5) (w 0x208c275433d9066 0xd0e26f84ea867f 0x13aa1a7cabf09d5 0x322c27543518f96)) (q (w 0xda65e784ea86c3 0x13aa1bbc9f509d5 0x3124275437d924a 0xe3e5ea84ea870b) (w 0x13aa0aac15509d5 0x347427543939926 0xe5e35b84ea872b 0x13aa1cdca0d09d5))) (q (q (w 0x349427543a79a42 0xee634884ea876b 0x13aa1dfca2d09d5 0x2c0c27543c39922) (w 0x36e06d84ea8797 0x4da03ec07d09d5 0x7dc2754137854e 0xa9e21484ea83ef)) (q (w 0x13aa1e7c66509d5 0x10ac27543d78956 0xbee17d84ea87db 0x13aa1f7c53909d5) (w 0x155427543f18c52 0x78e0f184ea87e7 0x13aa0a2c14509d5 0x16342754017802e)))) (q (q (q (w 0xe601c84ea87eb 0x13aa1fbc65d09d5 0x1a14275440388be 0xa1614284ea8827) (w 0x13aa1e8c3d109d5 0x9dc27543bb8776 0x10562ae84ea84ef 0x13aa20bc7bf09d5)) (q (w 0x1f342754337866e 0xbe01784ea8833 0x13aa20ec7a509d5 0x144275441f8f72) (w 0x25e04b84ea80a3 0x21920a6c14d09d5 0x217a212c86d000a 0x2aac43e442985ae))) (q (q (w 0x46c08a86b88857 0x10c600c877e885b 0x10ce3bf80190f01 0x6f60bb81bd02b9) (w 0x7d412682570155 0x11541e687a6886b 0x140c0da85cc879b 0x40c41341b583be)) (q (w 0x106c3ec4439864a 0x297c287851510d6 0x183c43284250f56 0x112e212885f0206) (w 0x352226c7ad0561 0x1451f40d58032 0x166c09e4451904e 0x116e402876a88ab)))))) (q (q (q (q (q (w 0x27a22fc5b701a9 0x104405b44658936 0x85c577820e88df 0x11d6221887c88e3) (w 0x21f409385b5192d 0xe6c0e1866288ef 0x11d443881970eba 0x11dc43f88290b7a)) (q (w 0x11ee43e8127192e 0x21f409385bd192d 0xeec1e0892288ff 0xd44159817301ce) (w 0x182453d43518f5e 0x21f43d783510062 0x2c14238435188f6 0x11ac062875c8777))) (q (q (w 0x2c52062c7af08c2 0x15841e0c4af11e6 0x10043c080c5139a 0x2fc464b827d10f6) (w 0x204423b887f0c12 0x21d409387af06a2 0x21f423a8871000a 0x5fc3ae40c588f6)) (q (w 0x100451c826312ae 0x1443a84fd0ac2 0xcb423a8871139a 0x11ec304827d0f02) (w 0x3142e188110f5e 0x32a40e6435190fa 0x2a541ec81ab0776 0x1054057828b0a52)))) (q (q (q (w 0x182413e835110f6 0x170c23d80050f5e 0x21fa057c87d018a 0x1a4a057c0af08ee) (w 0x21fc43e80c5952a 0x1d720d5c47710f6 0x11d4438833d032e 0x9f623b887f08fe)) (q (w 0xd460e780c10561 0xeee23a819710e1 0xe6c0d88b6f0099 0x11dc43f81ab08fe) (w 0x1443a87db03be 0x2bc13e881110fa 0x1341dd875c809b 0x93c14a822c809b))) (q (q (w 0x1eb413b835f047a 0xc0c30480a707a2 0x13441480af0f5e 0x116443f40af90fa) (w 0x1dec057c47f015e 0x9de13285628357 0x96213ec6491911 0xb3214ac5ed1516)) (q (w 0x1ff4155430387da 0x17602e87d88557 0x10f422080bd0fb9 0x1f4c3ed853f0fd2) (w 0x1fdc3ec80d500ba 0x1d4074815e80bb 0x18c0888132817b 0xb060e382c082bf))))) (q (q (w 0x1bc21ddc5b301a9 0x110c05c43d1887a 0xf662d886a1087e 0x17462e84e30865) (w 0xf6434e88e70962 0x10f43a043d98172 0x16f421243d987b2 0x2b5a1ecc5b107b2)) (w 0x225a20ac7a7000a 0xbec2144471887a 0xf6421f81dd08a6 0x3bb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(2,2040039),(4,119860593524869),(5,15436062822),(7,119860593524871),(9,119860593524883),(10,77380587638373577205080233),(11,127008962437172),(12,16979255381),(13,14094429491473576501310),(14,136901479833684),(16,85771571175449),(20,8154397711225463095432),(22,1613965),(23,671110017394835484),(24,138552827101237),(27,113949818828313847023517751),(28,596759038729724023150615117876),(29,135252682399907),(30,108202919607636518030991401),(37,1121501866774675520),(38,963854440950579265),(39,106115556941876),(40,5192923329041305246853456080830516),(41,6235476935654773530676),(44,1261037034399776773),(46,1376296),(56,136901479604248),(62,76471310283577087125323800),(63,8302021208909404094606),(64,1004404982089474194),(66,477902587829106451718490620036),(74,67102467358088673296040078),(75,1031430429486719028),(76,1139542661952815261),(77,547226323740560419559297925260),(79,62129319952471),(80,4169428084752600760400),(83,1139547607875960884),(87,117658012811350),(88,1153060608063275196),(90,67102467358087024028598414),(91,62870636630562972860792966),(92,139104865665144),(93,1116976278525190173),(94,8117414155483543019572),(95,207265324343351),(96,86321931657268),(98,1139547611097382998),(100,1121500773102043188),(101,15302656096),(102,9335065898634903167060),(104,549703412597462411641160343687),(106,8322211925),(107,68009715098090362155139208),(108,12013690932),(109,1139536062601035828),(110,103915459944500),(111,84122639949876),(112,86321663205428),(113,103366375022644),(114,95119098552372),(115,84122639835188),(116,86321663090740),(118,1035890043212456020),(121,869292595154722868),(123,616563055420211386168579899444),(124,1080987620459790493),(129,9334921762552549138487),(131,3800466176181140906009),(139,968361341596360756),(145,131956026753228),(146,138555177050213),(148,139102583488540),(150,1008868445850886228),(152,138555176460412),(155,1139537705760907317),(157,103366039732276),(158,97867541938228),(159,95118292983860),(162,9335083949869669654580),(166,4219177004745284336102008911462428),(170,9335065917326936408116),(172,1107989974219931700),(173,106115557072948),(174,846774597487591476),(175,968358042457481351),(176,125350835552281),(177,557121078272726585324201902213),(178,103365100077108),(179,92919806599220),(180,138555177050236),(181,62871189992352237745176712),(185,12282388532),(187,12550823988),(192,139103321989303),(196,86871888756833),(209,968361341327933576),(210,20871757886),(211,1044961022799282325),(213,14362550358),(215,1966243),(217,4169428067157797052441),(218,544992183921860649),(219,7674561686727914750087),(220,4169428067158266970153),(221,49187358565167906820731697376048496644),(222,842263300809064500),(223,139100906020916),(225,125905424130100),(226,125905692565556),(227,125905155432500),(228,85772108308545),(229,774711505958502453),(230,1026915284114505781),(231,139100905775156),(232,1139511321575981108),(233,9445872513898733871156),(234,8560158540048412770356),(238,1139534413736124471),(240,103366375276596),(241,8449455543861774262324),(246,1867901),(248,9076622330418150146100),(249,1139511321575858228),(250,851275997957562420),(251,8892344059557907259444),(252,131956831232041),(253,1035923583082487942),(254,1035927981732978822),(260,139102583455768),(261,60480052535383),(268,307041168527758110209454997532),(270,8301967165713808564359),(271,12885925952),(272,4169428067158132711472),(273,16107118704),(275,1585329197751697495),(276,12886237208),(277,100616321007668),(278,102266259734690),(280,13577312605488242360365),(281,9482639868267144069262),(282,111225344837124888237309997),(283,103363288014900),(284,105016045478050),(285,9445872513900143747292),(286,1153060604707446836),(287,1139534413736198301),(288,74959046177398833338679416),(289,9445818460808271995045),(290,138555176222816),(293,135252212474006),(296,97868145918004),(300,1139514621251829812),(302,9076662876008936013876),(303,74960337616120477553459252),(304,9224385467181551575197),(315,111225344837137533896089641),(317,8892267488468435869836),(318,123159664599136),(319,1107986125392363572),(321,1031422181135917108),(322,9445872508949119647796),(324,138555109081173),(327,25233924137),(328,963853889651261505),(329,139104865779926),(330,42041724011790268927789950927698673716),(331,116011228913830),(332,124807187562548),(333,824251650474549300),(334,9445872482558760091700),(335,138555175993397),(337,103366039478324),(338,8412517030714137452596),(339,707149264204136500),(340,16643711061),(341,8855405533766356074548),(342,1139516820878950452),(343,1139516820879081524),(344,103366039601204),(345,103366375145524),(346,968380035038961716),(347,869298640253255708),(350,8191286718314182787217),(352,633901773121805009833453199412),(353,1139542110049198132),(354,1062975421308764301),(355,9445602206650351206416),(358,104465886920854),(362,9445602249538486280244),(363,86867257753655),(364,8301967182756440096913),(365,1878034033922203674),(366,138551350698048),(367,1121500773101920308),(369,77380107761773794539503632),(370,1031424931592904756),(371,140754200363191),(373,9445872513898734166068),(375,1139534415615606868),(377,9445872497404247769250),(379,1026918033095172228),(381,9335065917326936498228),(382,9445602249538486378641),(384,1031422181739896884),(385,69218124440399974285623348),(386,689132665597231156),(387,8117436673482284015668),(388,7748326147773932134452),(389,16913186869),(390,135802303709236),(392,4169428079253095915537),(393,9335137994716411568180),(394,4868323061667661521312784332259461),(395,1153060607525888052),(397,135802303840308),(400,8412679154799942836249),(401,1139543212379906269),(404,1134975282328608797),(405,262470492037476332793527459884),(407,1031424930250530868),(408,869299742987010207),(409,10201374744),(410,76473819180403598176731188),(411,69218124476426572079988788),(414,1139511321576022068),(415,68916889154713392757547060),(416,139102583783488),(417,1107986123714625588),(423,1040435979809374260),(424,1139508572796952628),(426,227056064143447),(428,279807698139001511263187812377),(432,5608481308422950846488),(433,32039855016569794759639046),(434,9335137994716412084412),(435,887298196832829572),(436,1040457421158686772),(437,950348591616016516),(438,124804368744580),(441,1860034479222349855),(442,16912687228),(443,58035486799474759088373812),(444,812186592599971418775486529540),(445,15301845092),(446,103364630306868),(447,13691822212),(448,15302434948),(450,1031427681043161140),(453,1139534415614607388),(455,1139534413736255540),(457,6235688622980073947152),(458,6420205617060791918644),(459,1112516666678607924),(460,126458200178887),(461,1139500876215558196),(462,14905446628856040898589),(463,1891562427138105370),(464,1153027620096917669),(465,1860034479222349849),(466,1491011),(467,1153058409173819444),(468,6235508461952750510165),(470,138548666638360),(472,923326993851793540),(474,9335137994712653439028),(475,932334193106534532),(476,846772398799880244),(477,6778708053),(478,986377388634980484),(479,1044961020249186356),(480,33249039131141549834297375),(481,1139546505948110900),(482,1085497268072390852),(483,7895918115861831000198),(484,1396163717401862163),(485,139098758209588),(486,9150589484786903531640),(487,8855504620655411175476),(488,1013428123859591192),(489,131951194325124),(491,1157564209300668468),(492,1139534413735321653),(493,8154384221867863130260),(495,231451358846998),(496,12101532530699741241369),(497,227056735150159),(498,5192905994554511962466671706652840),(500,594278925196851023244053061767),(502,8449478085502699847732),(503,72846340961489029965357108),(504,8560329707620578394164),(505,1080950232232017972),(506,9187491964739139117108),(507,9335065897534787518516),(509,193520556802127),(510,139103590449315),(513,968374536339898420),(514,61151141169391593414703951045070233617),(515,1540284404713578521),(518,1013429776952729684),(521,846766900167876660),(522,981897982155620454),(523,7785390790849267400756),(524,594280134196498144914169692212),(525,77380587593332083372925090),(526,103364361871412),(527,1085494519158644788),(530,8053899348),(531,819742000110026777),(533,1117010367547162744),(534,7896030709700805820502),(536,139098824826910),(537,139102583504926),(538,515040184249637175666559483956),(540,76469022671113328651657271),(548,14942245541958624911366),(549,76472860089334894573551671),(550,1139516820543406132),(551,711654507393810457),(552,15503720512),(553,139101174259764),(554,135800693096500),(555,995397782834733202),(556,14362320982),(557,16644276252),(558,9335137996365679403184),(559,5839167541),(562,62129319895071),(566,85770296369245),(567,596755107506917217648231170182),(568,1026944424527986788),(578,62871669684270893469147278),(580,131956831748201),(584,9150598493085333971064),(590,139104327958615),(594,9150589481488032718968),(600,463918594066292761),(615,77380587521267887567216724),(618,11806425149670295044137),(619,227056735281239),(620,1040432131183157383),(621,1035913686403563617),(622,9187446928742395822239),(624,10920936392636995239961),(625,5838921759),(634,1697913688730034217),(642,4058752127206357917737),(646,10920927384338698674184),(655,4169428079254102523912),(663,125354124558468),(666,1657456611449176161),(669,227056735281246),(670,1139540463197888669),(674,307042076661112988414421516332),(677,544974042382540825),(679,8486511142351774924887),(690,508963938336628784),(693,549700692145365843257385468049),(697,1121528813735911607),(701,2292174755704786923710474099212332),(704,1035920281392980052),(709,63475357754257671850197139),(715,125354929758238),(744,9076843046387409870887),(749,9076816018191838306482),(752,140750441906225),(786,1787965337157812228),(787,1153027620096827559),(791,1116979579208007745),(792,9298194909241214246999),(793,1135012671898640540),(794,3547447),(795,16912121909),(796,13577312605487772336169),(800,1121531563320606913),(802,139103522553943),(804,139103255052384),(806,140750441799847),(810,139103523487844),(812,3547433),(815,1819512527466643500),(816,279793189258058012312113192982),(817,125358687567957),(825,508963387104223273),(827,3547457),(828,86871082803225),(829,74356059173768746019111074),(830,3252549),(831,16644571200),(835,8892344049661161619596),(837,1337599328449191961),(839,14610298737421724516418),(841,15302574166),(842,1026900988382969956),(843,80273342496852),(845,1535784652907249672),(847,127558718431395),(849,123160269267102),(850,3514711),(852,279807698175881494110893752361),(853,1134987379439861884),(855,139103656788055),(861,1116978477548707905),(862,136904297840664),(863,123703111876632),(865,1139530566855147724),(866,139103657795686),(872,3481969),(874,136351656353846),(876,1035908187637710950),(878,3449209),(883,684627416702812184),(885,1008886589873487968),(886,7674638263315883761806),(887,83023128240212),(888,136349643087896),(895,123709487513684),(896,657604719426961424),(898,1116972980930379861),(902,9445602257235269116061),(907,85767544643609),(908,4464580496828169379881),(909,463918594737496086),(917,1121521665903616084),(928,16643981365),(939,8892267487368790024334),(940,626472622134718654160500687036),(951,1031430430090666036),(954,8707750515283405938852),(957,14362288214),(958,711649014467035166),(965,16644292638),(971,139102583701558),(972,869298643609600052),(973,2031741),(974,12885893184),(975,761192459732680839),(979,1117012568181407864),(980,9335065932723589333078),(982,139101174472756),(984,4058752127206559244329),(989,15301812324),(995,712789),(999,16107044951),(1009,1139543212379906212),(1010,16913186940),(1014,16913186901),(1016,15033172021),(1018,15033172055),(1020,15033409632),(1021,16107151472),(1022,1080982120351064196),(1023,10201538584),(1024,16913186937),(1025,1335320),(1026,10469974044),(1029,104465886683271),(1030,1396163717603188767),(1034,15436030054),(1036,16912449560),(1037,15033376864),(1042,139103657705574),(1057,1585388571379613776),(1060,136901479268376),(1064,1867897),(1066,89464975227449398050234376),(1068,1116972980930379896),(1091,9076667379610442629270),(1102,210013029621815),(1109,59847953106111429574983815),(1111,1008906378532282399),(1118,210013029589023),(1121,3383639),(1125,154485544902678),(1133,13614165527149926465544),(1134,3383679),(1137,475422778704764485921533329460),(1139,14362001461),(1141,1067421288924741716),(1143,1157562001754161216),(1148,74357793388417197140197542),(1153,3514721),(1157,869296994543542434),(1163,77380587539282836839481501),(1165,1661888742619406374),(1166,9445872508951536042172),(1167,1153060608666992819),(1172,59848580340445931772117127),(1175,689132662241525788),(1177,105015844151461),(1180,9150598490336890331256),(1181,8892375584755768656008),(1182,4058752127205888016406),(1183,3383655),(1184,76171182117838041390874756),(1194,8855121759155304194072),(1198,170428664832038),(1199,227053513662502),(1200,106115489980583),(1205,86871619936321),(1206,13691822245),(1213,51681207705638),(1221,9150620975343705186369),(1225,15033630807),(1227,125354526810136),(1229,1139531116677685405),(1230,10201571352),(1231,1108009767241474203),(1232,9335097462319832735908),(1237,85772108734599),(1238,9445602263832338882705),(1245,3514697),(1249,9445602257235940229279),(1251,2433305),(1258,732917933985560745725237952520),(1264,10920981424784978264089),(1266,111225344864159681416273961),(1276,1396146123605008409),(1284,1085497268072390820),(1289,85768417214529),(1290,105563586043929),(1295,869296994543485073),(1300,15301509173),(1310,495453140528119846),(1311,136352327442496),(1312,62129319977047),(1316,963857191877664901),(1327,125352446599252),(1330,210012559826975),(1332,7121289985950399873183),(1333,855784545857036423),(1335,111225344855152482161532969),(1336,77380587539285585618550941),(1338,1040432131183132807),(1344,2064505),(1345,9445872513900143747260),(1347,131956831281236),(1354,139104932995301),(1355,16644022392),(1356,8892371100950437871782),(1373,111225344837137533896237097),(1380,47833118138390),(1381,8855301943827497287845),(1385,1080943081043664937),(1386,792725353370058887),(1391,1008892084880941081),(1393,125355601207437),(1395,1612345298226176038),(1396,64986515114354796263473287),(1397,860283745827127432),(1411,136354743648341),(1412,2031844),(1416,10921089541962830520356),(1422,6383334645262242160775),(1429,18858582120),(1437,138553498271829),(1439,16644833305),(1445,16643981413),(1446,9335169515514481582200),(1447,1139540462862303419),(1449,74357719596934553157623974),(1451,9445872508951535780027),(1475,125354929463326),(1485,14362124374),(1487,15034138649),(1490,936845489248256133),(1492,138555311210687),(1502,1153058410315260133),(1503,707149264204210309),(1506,6457112614357020278920),(1509,1139547611433148645),(1519,12101573076290526978065),(1520,227054990180374),(1522,1035925232349929606),(1528,1139547611433148585),(1530,77380587593332633128894628),(1531,13577871053491303743536),(1536,436896996973273110),(1538,1139547611097202752),(1543,25233924209),(1547,6494042131301458346120),(1548,1697904892972556313),(1549,9335178527112722751676),(1550,3800466176181140906025),(1554,761192459732680849),(1555,131956831363177),(1557,74357461301979076927676551),(1559,9335137996365948010660),(1565,1139547611097505980),(1569,8560081976655523029127),(1571,74357129229057803783684231),(1577,1441187618913443888),(1579,1396163717603188761),(1581,1860043827621445670),(1584,170434436251703),(1585,1153058409979240617),(1586,9187509969790390550692),(1591,138553900974165),(1596,860288145685758111),(1598,188023401275414),(1599,131956697145449),(1602,138550679609398),(1612,1157562001754292308),(1622,1121528813467394217),(1628,505136361888344150899965427844),(1630,3800421114893415137300),(1644,8264965591174996852832),(1648,824254950418931862),(1649,824244503850426503),(1650,227056735281214),(1657,74357424264358147099312296),(1660,100616253898804),(1661,9150409306713055330424),(1663,9150287705672744869909),(1664,55314223014629288371585052),(1668,5829873772402676318229),(1690,1116971880478679065),(1701,9335169517714511872120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695793 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c258838f00b9 0x77439a83d910be 0x13cc1df8a5e8853 0xa721dfc51500ba) (w 0x174030812b0186 0xe3c39a87ab0c1e 0x21b41df81dd1656 0xf643d68429087a)) (q (w 0x3d417d877e8853 0xf6439a87ab0852 0xf641c7442983ba 0x6b40d4815c871f) (w 0x1132075c3b701d6 0x59c0b241ad81b2 0x113621e8b068897 0x77c09589c713c1))) (q (q (w 0x13c421d86c501de 0x9b425e83eb07ce 0x189c09188b1093e 0x2c42a885950b3e) (w 0x74c18b89170626 0x1eb4307847d0a7a 0x7743a280610f92 0xe3c02e83d9087a)) (q (w 0x2c40c6876a8163 0x10f438e844d0e8a 0x20a058c1dd0852 0x14f41ee82470582) (w 0x30c67f83f708fa 0x10f4226860f0162 0x20e1ec81dd0852 0xebc24280910459)))) (q (q (q (w 0x7143ba81448123 0x16742ec8a1f0122 0x4aa048c7ad0be6 0xcc43c780f51196) (w 0x154c1ad87c9063e 0x12f423e8cff0122 0x1eb4307849f0816 0x1d1403087c90852)) (q (w 0xe3c041805d03ba 0x48a041c3d9087a 0x17e41b285d70aa2 0x183c0418d4b05d6) (w 0x2c1c1ec843d0f5a 0x10a42d78429087a 0x8fc0bc81288107 0xbec21981dd0412))) (q (q (w 0x10a400c87af07b2 0x138c5cd40838106 0x1c3c06687168123 0x10cc5cd80190332) (w 0x24604183410122 0x244058c4430411 0x4a2048c2930caa 0x10cc387818f019a)) (q (w 0x6441381830332 0x144412412b8106 0x6d430584110b1e 0x9ac1a4849d11d6) (w 0x209c3d585df04c6 0xafa028c0830032 0x1b9431a85150872 0x21aa0a2c019051e))))) (q (q (q (q (w 0x64c0948313080a 0x15ec1d541798032 0x400f83e3073e 0x53c0a582f505e2) (w 0x1f8c1a6886b073a 0x6c441281d90576 0xe941038855040a 0x145443380910572)) (q (w 0x196433b86dd0db6 0xa3c37189bb0dca 0x3f40418019104e 0x14200fc1450202) (w 0x334094801f0b62 0x10cc00c80910982 0x5e200fc14501fe 0x24400f870f0b62))) (q (q (w 0x1b9432c85150b96 0x1b8436886e31376 0x20c00c8827051e 0x20941c4803c803f) (w 0x163c2c9855f0a2e 0x23ac387860b0822 0x98c1358269093a 0x145404884c10bbe)) (q (w 0x209c14786db127e 0x209a01ec0830032 0x1460418019064a 0xe7417a81d90375) (w 0x193c32583730342 0x15c0008625026e 0x7c412805f00b6 0x1441e4834d036a)))) (q (q (q (w 0x18d432c812b007a 0xa3c37286db0cee 0x12b415c83a50a2a 0x209c43380910982) (w 0x822000c0830032 0xe8c0e183f10826 0x10e41a682ed026e 0x19dc36d84ad0a36)) (q (w 0x6441385cd0dca 0x54177401f8106 0x5630583651506 0xbb400a8ce510d5) (w 0x7c4128677069a 0x1b6c048800100ba 0x6441385cd0dca 0x6441383250106))) (q (q (w 0x182c20d40158106 0x14042878825093a 0x1b0a00fc0190f56 0xb401384cf01ae) (w 0xda41f884331342 0x1c3c09b83730386 0x146c20d886b04de 0x209c3d584ad097e)) (q (w 0xf613180830032 0x103405580870609 0x9bc3878393184a 0x133c2d883b510d6) (w 0x306421980ef0412 0x20941c4880d18fa 0x1b6c46184c1007a 0x1b9431a801504c6)))))) (q (q (q (q (q (w 0x402e801f0b9a 0x20c00c88270122 0xda40138216807b 0x146c09b83f10386) (w 0x182c43584d7104a 0x12b400a8263007a 0x17400f85cd0db6 0x600c80910002)) (q (w 0x216200ac0fb0e35 0x33840fa837d0546 0x7e53581730f92 0x7c67d80e90535) (w 0xf610483ac803f 0xccc39d40518846 0x16e3ff874480af 0x1db206bc38500b9))) (q (q (w 0x203a07dc46d0652 0x2b2443e40fd8b5e 0x18241f240ff887e 0x142e187ad07da) (w 0x338c075410182e6 0xcd423e87a90166 0x131422385f30bf2 0xac407187af05ce)) (q (w 0x2ce0f081c502e6 0x10cc2168c7905a1 0x2cc30386490316 0x5cc0f080e3038a) (w 0x4a2059c5c30f5e 0xd0405981cf031e 0x1ebc09381ff0202 0x21d4339887a8167)))) (q (q (q (w 0x2bc14840eb800a 0x4ae43881018b96 0x8fc2e580af088d 0x64439b41378f5e) (w 0xd720a2c5cb015e 0x514438414b943e 0x204209bc1370eba 0x4dc0a2c0830302)) (q (w 0x4dc0808828826f 0xb9c059852c8203 0x172c0578737000a 0x21c4303805d018a) (w 0x2042059c8e70202 0x4dc41480b301d6 0x3192059c0c500ba 0xe9c33140c58386))) (q (q (w 0xf1a059c0b310be 0xb7c06483d3022a 0x4060d282be81d7 0x182441486070255) (w 0x21f2059c8e70166 0x4de059812b8ef6 0xdd20a7c21700b9 0x6863d681798b6a)) (q (w 0x11040d2c5af1115 0x6ee2d5886c836b 0x1b6402e83ef0d29 0x13cc28085150a16) (w 0x13c0b241d387a6 0x6ac21f881a840b 0x81c220888a840f 0xaaa103c1ab087e))))) (q (q (q (q (w 0x16ac1ba421787da 0xac2123c7ad047f 0x70c02e426f8b4a 0x81606082048523) (w 0xa4e06f80d90279 0x21c1f4835302e9 0xa1630682848557 0xae63b4817f0f19)) (q (w 0x6b215dc15f03c5 0x71c20941ad81be 0x4ec26185f6857f 0x10dc0bb82e9133e) (w 0xd4c50f816d085e 0x4441f480870556 0x6b43d682bf07a6 0x1062160c453050a))) (q (q (w 0x7841518ae315d2 0x22404242d182e6 0xc03183e9068a 0xcfc0d1809a810b) (w 0x1a5c0f182370056 0x2b4c588402b8182 0xac088815f0266 0x6c414786e50cb2)) (q (w 0xd441cd886b02ee 0x6b43d6805d0182 0x2260ca870e8057 0xd5c04283ed05a1) (w 0x121c4214085943e 0x1dfc16382ab0582 0xa3c371890302fe 0x44402e84ad01b6)))) (q (q (q (w 0x27443584010eb6 0x12b43ad8089010a 0x16bc01584530f5a 0x6ac10385ab06ea) (w 0x5940e388508057 0x1eb4015830507a6 0x16bc2d58375035a 0x1eb422983bf050a)) (q (w 0xae2d785ab06ea 0x16ac1ba83b510a1 0x4443cf40858056 0x6b43d6844b07a6) (w 0x1d6c0bf877e8137 0x8340f7852a81b7 0x6bc53480e503aa 0x16bc06d41d580ce))) (q (q (w 0x1dbc42840db8182 0xa64162824885a3 0x29a40ea80e50aa6 0x242a0eac7ad035e) (w 0xf4c06d81d505a2 0x6bc0d6809b01ce 0xac042823f0b96 0xa12015c2070356)) (q (w 0x20465c40858f92 0x5dc022843b0d46 0xaec09981c50b4e 0x30410283c306a2) (w 0x444256817f0ed6 0x22c415f81ad10b2 0xa2022c78f010a 0xb541608087079a))))))) (q (q (q (q (q (q (w 0x65438e815f00c6 0x225c3e484ad094e 0xaac16a40298ed6 0x2040ca871c8103) (w 0x1f24256876b0052 0x81c01581ab0222 0x12945a68c1a8053 0xf5c01f8175094e)) (q (w 0x30419b81a3053a 0x44404280450052 0x1f2410381ad10b2 0xac0d58897057e) (w 0xd6c0bb89328053 0x814079804586be 0x21654b83748103 0x212014c02b0052))) (q (q (w 0x2d2c01580290f5a 0xa60d584410056 0xae3d68a971169 0x26e01484230889) (w 0x36e0ab8457067d 0x1924218817f0eb5 0x1092079c0290846 0x3540794111825a)) (q (w 0x2222079c3750052 0x22f440f412d8572 0x29943c341a38f1e 0x68e0d18005102e) (w 0x1bdc481846d044d 0xa42478a410346 0x1424d854e8347 0xa40d1888b0f06)))) (q (q (q (w 0x16ac15980f3025a 0x174c62140f381e6 0xee448583d312c2 0x2040b281a90896) (w 0x4b61588177083a 0x36e0b28ae301b5 0xecc0a383db060d 0x36c15f85d31282)) (q (w 0xac420e8177025a 0x3cc040826f0c32 0xab416b880e8103 0x20601480810032) (w 0xa421185ab0855 0x5541ba84430566 0x20604081650352 0x6a40aa81ed06e9))) (q (q (w 0x24c11940db82ca 0xcdc1e9822d0212 0x3640d482bf038a 0x59415881770742) (w 0x1092040c0db0102 0x44443540939482 0x20404d87c70b96 0x22bc3c140818052)) (q (w 0xac430980448137 0x5940148423088a 0x26c01440458102 0xe840bb82b08137) (w 0x59404080450c2e 0xdd415481ba808b 0xa422180450f5a 0x1d7c0bd87128103))))) (q (q (q (q (w 0x1d6a06cc1890f06 0x16d4430804f0112 0x1143d683750102 0x1d6c0bf82c68113) (w 0xb542da809b8136 0x15d40d78089013a 0x1143d68375009e 0xb5404d40898102)) (q (w 0x204022804f0f56 0x684022409b813a 0xa204dc09b013b 0x9e443540db8f8e) (w 0x1eac3cc833106ba 0x224022815b01b6 0x3ce12380448113 0x13c04d808901b1))) (q (q (w 0x1092044c081008a 0xa42da8a870416 0xdd40448613000a 0x114079802b0f5a) (w 0x1eb43fc83748057 0xae04080450056 0x274022c84910d9 0xae079802b024e)) (q (w 0x8fa040c181047d 0x16bc040880f03ba 0x20405c80848103 0x20622180290846) (w 0x21ac2d5828506e9 0x49c401886d1482 0x216014808110c2 0x184c0bf8195058d)))) (q (q (q (w 0x21844978a4110d6 0xac04280290102 0x223a040c0290f8e 0x24ec10a81c303de) (w 0x21603380810516 0x21461383f118fd 0x142c28a81d300ba 0x13cc01580df01ce)) (q (w 0x19e033805c810b 0x8fa044c17309b1 0xa421280850206 0x2044328089101e) (w 0xa606d802b060a 0x2904057402b8b7a 0x2062e584250882 0x74407842910c2))) (q (q (w 0x28a2042c02b0262 0x4c4042886b152a 0xa2015c02b0052 0x172015c02b0b6e) (w 0x1443a40858426 0xb3c0f281f48113 0x33ca01dc1730076 0x26e0b982a30c66)) (q (w 0x2760c7817d0e45 0x27604e844f0e41 0x25ac3c181830e71 0x72456f873881b3) (w 0x3ce2d7877e81b7 0x110c22d817d0f15 0x1c742d7870e8207 0x170c22d81930213)))))) (q (q (q (q (q (w 0x5cc031804305a6 0xa22031c1030216 0x1b6a088c5af0172 0x16042e6838918b6) (w 0x44442f886d10ca 0x21c455892903ae 0x110c22d81930212 0x29d421f839900c6)) (q (w 0x40c0858173043a 0x37c382830480c7 0x42c099844301ce 0x110c2d787a68223) (w 0xc141d883b7077a 0x49c11480e701be 0x1074128831c81bf 0x216405c83090282))) (q (q (w 0x110c21f83470b5e 0x31e44ea412d80d2 0x5cc11582510362 0xa3c28a86e50cb2) (w 0x309402e812d008a 0x110c22d81930212 0x44402a80df082e 0x5cc081810b00c6)) (q (w 0x1161a381270452 0x156022833d047d 0x5cc405825118f1 0x31e422a815880c7) (w 0x18c42c813f004a 0xa9c20b858b00aa 0x49c114810b0886 0x18e02280c1068e)))) (q (q (q (w 0x262a06fc0c104b9 0x171c21f81ab0b56 0xdd41a3844301be 0x4bc0318045067a) (w 0x15407f878e81bf 0x37c09980ef0886 0x11602280c100c6 0x1df41978b871091)) (q (w 0x3bc0938ac90f1e 0x134082810f0216 0x62c3be404d8226 0x192411f40558dd6) (w 0x11402681130316 0x154197804d0b2e 0x114085810f020a 0x1562e18342809b))) (q (q (w 0x6d4430864902f1 0x24ba031c04510c2 0x1f1c3ae40df8b5e 0x24bc06f876b0882) (w 0x97206fc1970182 0x37c02a84450b92 0x134022834700c6 0x3cc0c187ff008b)) (q (w 0x17240e88800809b 0xbe2d7802e80c7 0x103c0db40df8236 0xb640b6800f02a2) (w 0x165413082cb0086 0x532079c0870b32 0xc6c2d78933081a 0xb3463c833901ba))))) (q (q (q (q (w 0x340cc810901e6 0x18c06f802f007a 0x16542cc85c904c2 0x1342e58149008a) (w 0x8dc0b18156805f 0x334400406380ea 0x37e02181b681bb 0x172c08485af01b9)) (q (w 0x11401e8199009a 0x31e4172885081bb 0x37408f824b02b2 0x1c4a017c04d005e) (w 0x1ce2026c6fb033a 0x8f206ec199033e 0x2ba440c82870c3e 0x172c0b986e70b56))) (q (q (w 0x3fc0ce881a81ff 0x56463c813f00f2 0x172408f81170496 0x37402680d9068e) (w 0x9f207fc045005e 0x11407f803d033a 0x24cc56a402f805e 0x7d403c86eb03c2)) (q (w 0x31e419c80e901c2 0x32402a82d304fe 0x5cc3d9888b0b86 0x2b5417b81e081ff) (w 0x7d41728079163a 0x9fc63c80e906c2 0x170c064805505a6 0x3fc0ce82290e8a)))) (q (q (q (w 0xbc0a4834702e6 0x11406e804d01b2 0x945e282ce81ff 0x4f403a8c7903ea) (w 0x170c012c2510562 0x8a43a283610dce 0x92081c14902e6 0x222c66c85c301d2)) (q (w 0x454081819d0f66 0x37402680ff0236 0x1141a3817301b2 0x3e418a4025805e) (w 0x2e94343840b081e 0x3e604680e900ea 0x93407c846f07a5 0x23408a811b03ca))) (q (q (w 0x1d415280a481ff 0x24e400f80e90506 0x16542e1826119f6 0x23407f82cf052e) (w 0x18a052c1730676 0x2ea4679406381d2 0x170c65685a90d86 0xec41db836d000a)) (q (w 0x33ec1de83d306d6 0x47c0b981f500c6 0x5aa031c1150236 0x54c6318cf300e6) (w 0x184400285c303c2 0x6bc3e48cf90822 0x29403180070352 0x1dc2031c1730236)))))))) (q (q (q (q (q (q (q (w 0x172039c7270306 0x30c0028787197a 0xc82052c1730562 0x1e0405283850b72) (w 0x1dfc1be877d0242 0x3bc01781830f1e 0x3fe022807303ea 0xd840908ac90e6d)) (q (w 0x52407f87230562 0x1cc0fa817301de 0x114017802500c6 0x2941d4878c8207) (w 0x24cc3c080ab0822 0x11c02082df0efe 0x3fc3be82250242 0x3bc07181e106fa))) (q (q (w 0x140c187870f12 0xbc01280630c5e 0x3143c240a5808a 0x10405b40c58b66) (w 0x6e43c684110156 0x96c12780c500ba 0x1e1c022831f04aa 0xfe428f40c5800a)) (q (w 0x11bc05b80610f1a 0x3bc3be81190f02 0x2de02e80050f0e 0x95c05b843d1491) (w 0xb7c167803b049a 0x7d40e78169018a 0x5cc0c180a505da 0x18c31785c300e6)))) (q (q (q (w 0xee022802f004a 0x1d0c3088bbd03d9 0xac40b482ed0372 0x5240b9836100fa) (w 0xc9c002873d0b86 0x1584354407380ba 0xfe420887430912 0x2aa03ec05d0e7a)) (q (w 0x1cdc24d807d049e 0x11c02082df0206 0x1403980030242 0xec39183270c5e) (w 0x114017802500c6 0x14232873c8083 0x1ff41b0829a808f 0x1d0c02387370242))) (q (q (w 0xec3918041195a 0x52402280630c5e 0x2b9a01dc025005e 0x75c1008651127e) (w 0x17416784f904d2 0xa6c63c81b10e76 0x1b9c128822b0506 0x46c08a873706c2)) (q (w 0x61c39e8723023e 0x1d1437d80050b86 0x1141a381730452 0x10601d802f0292) (w 0xa0c0f981250e29 0x46c08a870101d2 0x1040cc86790e3a 0x9401781730076))))) (q (q (q (q (w 0x10f41dd87108077 0x31e4172870f0e2a 0x1c742e180c90496 0x9401781990cf2) (w 0xb944cb40418076 0x61c391884918f2 0x8a43a286fb0192 0xbc02283470082)) (q (w 0x2ef417b40418076 0x11e20886110156 0x9ac67286510401 0x6c4023874309fe) (w 0x1240f581e100ba 0xd840eb81f50086 0xb4c13f831f01d2 0x170c06480550e7a))) (q (q (w 0x5cc1148745000a 0xbc0a48045068e 0x11e020803b004a 0x135c2b086cb13c9) (w 0x12243c3878d0f02 0x1e41fc8c79087a 0x17456580a30156 0xf4c021804903d6)) (q (w 0x3840748005068e 0x37a024c1f503c2 0x2ef40fd80f715c6 0x1242088611195a) (w 0xb4c13f81f503c2 0x170c06480550496 0x941a38173000a 0x11c0c180410076)))) (q (q (q (w 0x124403d81b68093 0x1d5c63c856b1016 0x15620887c9010e 0x98413d807b0f4d) (w 0x7c2ca859903f6 0x5641a782cd05b2 0x2162031c0550822 0x31e40fa813f06fa)) (q (w 0x15403180738676 0x1f2403940558f92 0x162c07c885880c7 0x7c2cc81fb17ca) (w 0x18c0ac834f059a 0xc3200fc05507e6 0xb3440580f3086a 0xbdc09d405582b2))) (q (q (w 0x7d41728b1d0dda 0x24e402a833b18f2 0x7c001808700fe 0x60c024878f0f92) (w 0x9401d8041008e 0x1daa001c173005e 0x339436d401f8176 0x5cc4d58250804b)) (q (w 0xc04e800d18f2 0x63c402402f808a 0x3242e4801f007a 0x27408d802f02b2) (w 0x2012017c0450006 0x214201dc18f0006 0x206412c81e1038a 0x9fc0ac8c790b56)))))) (q (q (q (q (q (w 0x8a401e85c9023e 0xc04e83470076 0x1c40b4403b808a 0x7c06d843d0412) (w 0xf602280030076 0x8c05684110ed1 0xddc11c81b900ee 0xbb4319831f18f2)) (q (w 0xd1c0b982a30136 0x10602e87630e9a 0x5cc169827f03f5 0x170c0028040808f) (w 0x170c00280471a02 0x13f4029875a8083 0x4a40208cad0ed2 0x143b187650eba))) (q (q (w 0xf40c78021087a 0x36c017803b003e 0xe0228003013a 0xf4c291869f06fd) (w 0xd9c34b85af0f92 0xff429740218702 0x172017c6ab0042 0x354433403b97e2)) (q (w 0xbe008802e807b 0x4a2020c0dd0099 0x5cc33d4045887a 0x12627f8276808f) (w 0xa52026c5030f61 0x14a402e40538bde 0x18e140805c80ab 0x172038c0e500b9)))) (q (q (q (w 0xa2c02e407384e2 0x1e6293805c80ef 0x17203ec52500b9 0xa3402e407f8a36) (w 0x27613a805c8137 0x172051c27300b9 0x1b402e406f80de 0x1ae035805c80db)) (q (w 0x172032c06500b9 0x79402e40a582ce 0x2ee0f3805c816f 0x172062c1e900b9) (w 0x83c02e40db8382 0x37e106805c81bb 0x7ea02ec21100b9 0x7fc0e540e183fe))) (q (q (w 0x131c291870481cb 0x841b6852f0a8e 0x86355869707a6 0x132a074c3ed02b1) (w 0x16d401040f38522 0x432440218d2e 0xac41740f78846 0x8b207cc0050e7a)) (q (w 0x2a2031c063013a 0x40201fc0ad007e 0x592056c32d01ea 0x212052c0e7014a) (w 0x8aa073c14f03fa 0x8e406e40ff8522 0x2dc0234101859e 0xba023c15b0f32))))) (q (q (q (q (w 0x53a017c007001a 0x2ec021822d00e2 0x3c00980208087 0x11e423980098012) (w 0x30bc22e896c801f 0xb842ce8063098e 0x177c017891d0476 0x203a009c07d0a8e)) (q (w 0x18e41380830302 0x1f4148805317e9 0x392017c5df005e 0x5c01c40338066) (w 0x12c441040718a8e 0x10c06e40e59146 0x154c06d84c88087 0x40e3fa887081b7))) (q (q (w 0x82082c22f0469 0x274021814f00da 0x1f40608395037a 0x48a021c2910526) (w 0xfc055807b0116 0x103c2058122807f 0x34010403f807e 0x372003c011000e)) (q (w 0x2740a7400d83ae 0xb2411c80de8023 0x1e440c2874680f7 0x2760bb813a8117) (w 0x69c1ea83cf02c9 0x1fc14884c90996 0x6c40de4109897e 0x75c12a822d0402)))) (q (q (q (w 0x43e5a980988217 0x78a088c299034d 0x5dc2ed411387e6 0x48e02781128237) (w 0xf4a092c11d188d 0x17e2032c06500d6 0x1ae176834b17ee 0x1cf2096c4011575)) (q (w 0x1fc264412f89fa 0x4ce03c85d48263 0x16746178033098d 0x181429185470476) (w 0x4ee36288828067 0x4f6365832519c9 0x4fe205840f0011 0x1d6a0a0c0a3182d))) (q (q (w 0x171461541478322 0x54e1968504829b 0xcc20aac0070459 0x1c3864157800e) (w 0x58e00381f482b7 0x26b20b3c0070f31 0x1c4e1416b800e 0x5e6003825882db)) (q (w 0x31e20bdc00705f9 0x1c538417d800e 0x606003856a82ff 0xfb20c3c00705e5) (w 0x1c19b4189800e 0x65600382d48327 0xc0a0d0c00703ed 0x1c02941a3800e))))))) (q (q (q (q (q (q (w 0x3a600380e880a7 0x10a0a5c0070295 0x1c10b4043800e 0x1ee003807a8353) (w 0x402023c007008d 0x1c0854101800e 0x77c46d8638800f 0xf02085c5130ac2)) (q (w 0x9b408541ad892a 0x22ac42c405f80be 0x2bac055807507ce 0x5bc05a80950272) (w 0x434253808f057a 0x23e0a3873480eb 0x1dfc387860902f5 0x6740c2819b104e))) (q (q (w 0x9940ed88da8157 0x2ac31b40498092 0x1512047c735011e 0x8c42bb83710916) (w 0x1b341f083fb095e 0x2ae20086830d66 0x1082047c5bd011d 0x23c3f840b58d36)) (q (w 0x1d042208741087a 0x7600e880e811f 0x21b209cc5c11795 0x12fc098417b8f8e) (w 0x6be0bd887c8263 0x9020dac2430399 0x50c0aa406980d2 0x5d40b887a7011a)))) (q (q (q (w 0x18c4459408d857a 0x23c2db800510fe 0x29043b141438e82 0x3b443541718ed2) (w 0x255426d40ed800a 0x23c05981710322 0x23c0818741000a 0x5c414f814302e3)) (q (w 0x3b43a041718e82 0x50c04780af0032 0x23c0b880af0fea 0x23c05980308287) (w 0xac41340318e82 0x35403141718e6a 0x50c25682450062 0x1cda0bac5b70e82))) (q (q (w 0x63c0ba41b7815e 0x170c099872a82eb 0x2c412241b98c0e 0x16dc04784ad0e82) (w 0x20920bac1750286 0x11412241bb8ce6 0x5d40a18741095a 0x2cc43f40458b6e)) (q (w 0x143433e83788167 0x1944340868f00b2 0x2f8424b83ff0c7a 0x13fc04f85650a3e) (w 0x2e7a02cc0610712 0x3540764143811e 0x21843a0808f0166 0x23c3a080b301aa))))) (q (q (q (q (w 0x6e400a880e81db 0x14256813b00c6 0x2cc06a80ed02d2 0x1dfa0bac08f0e82) (w 0x3bc243870f0302 0x16404f83110306 0x86c135883b10ce 0x12c43cb872b02fe)) (q (w 0x11400284ad0276 0x3b40b480630c0e 0x1d0405980d510d6 0x5a40588175011e) (w 0x16dc3a0808f01da 0x1de40158722808b 0x7600e87348057 0x5a202cc1910ea5))) (q (q (w 0x16dc3a0814300c6 0x101c430409f8b7a 0x27c62b86690d4a 0x167461740b18062) (w 0x2c440740ed8476 0x4c0c7838a8163 0x27c022808f0122 0x2c42568741053e)) (q (w 0x11402a82e7101e 0x117c01840138e82 0x912009c0130163 0x4c302809f033a) (w 0x4e2db8741008a 0x5d641284b10f2d 0x23c0ba85b701c9 0xc40098741000a)))) (q (q (q (w 0xce18c80328063 0x1922072c4ad0285 0xca0a1c01900c6 0x1143a0875b0716) (w 0x4c0228c3b031e 0xc4047872b013e 0xc2c07288610e82 0x1d02009c5bd011e)) (q (w 0x53a018c01302e2 0x1bc5df809b036a 0x21bc54a819f0e1e 0x16dc077875b1932) (w 0x1cd400e8c01032e 0x6dc2ba80050062 0x11402a808f0026 0x307400e40338e82))) (q (q (w 0x1d0400ec00510ca 0x4c0db80310066 0x1afc0814031811e 0x2c404780130062) (w 0x55c0a540138b62 0xc60b582ff061e 0x1d6c3bf80cd0e1d 0x1160a288288067)) (q (w 0x21fa02ac06310dd 0xe0c54c4045808a 0xdbc101854b03ae 0x151c3f183c50362) (w 0x1b9432c80610a2a 0x1f45fa4063851e 0x464150888680df 0x4ec451408f8b92)))))) (q (q (q (q (q (w 0x27e02a88608137 0x21fa058c1250041 0x1f1c41440cd826e 0x4f409640e5904e) (w 0x40e28a871881df 0x4660aa80130235 0x46e2b080bf0b99 0x6a2001c0130005)) (q (w 0x49600982af038e 0xa44305807d01d9 0x6fc5ab40ed8026 0x38c075412d8026) (w 0x1eb42b982ad0312 0x1b407340e38026 0x2740aa40e78042 0x21411e80bb02f2))) (q (q (w 0x2760098067029e 0x29404280c502f1 0x27401080e700da 0x284a036c0130526) (w 0x20641cd86bb0b5e 0x16c3cd80130522 0x2760818864810b 0x272052cb4f02a9)) (q (w 0x151c504809d8b5e 0x15a40bc80a48177 0x71404e832300e2 0x4c54085470176) (w 0x16d440c409d81fa 0x296042809d10da 0x840cf815f0e39 0x3041cd83cb038e)))) (q (q (q (w 0x27405286bb0026 0x16e02d812b010a 0x17143ad810f00d5 0x65c26a8401097e) (w 0x21ac0eb855f150e 0x19dc2d7895d0bfa 0x1b6c46e86e50c6a 0x14542e686e10da2)) (q (w 0x2a04256861f064a 0x1ae042834700b6 0x167c25381c70161 0x17cc04c815d0b2a) (w 0x73c08b8759123e 0x1dea04cc0130182 0x1a035c0fd00d6 0x1b5c04680750cb2))) (q (q (w 0x154453784a50012 0xc5c03485410aa6 0x1dac06081170132 0x9ac0cf871d032e) (w 0x12b41a3861f1162 0x16d440c8013021a 0x144c3a2818b0f1e 0x21f4458840110da)) (q (w 0x1e042805b00d6 0x4c004c0290f39 0x1c004405b8ffe 0x20da004c7ff0026) (w 0x24034c7450052 0x5e2003c013000e 0x39c14c80670022 0xa4c03e87e3185e))))) (q (q (q (q (w 0x2654080130522 0x173427a80370d5d 0x14543578517064a 0x108c2d587e5183a) (w 0x46003800901fa 0x1f9406a839b1425 0x16ac00982910846 0x10040828218806f)) (q (w 0x23743688c53113a 0x1b840ec81970cee 0x17344bd86e50db6 0xf424e851104d6) (w 0x108c2d583250fca 0xdc07e8013091e 0x1c02880070022 0x16c003c00702f6))) (q (q (w 0x2cfc009800700d2 0x3540d54007895a 0x2a543a1886b0882 0x284a008c0071032) (w 0x6ac0b8801d0086 0x6ac3e380130882 0x444ce80070882 0x1f1c22081b68023)) (q (w 0x443a1886b006f 0x21ba008c0070b96 0x4440b2403d952a 0x67460288388087) (w 0x35405985c10c82 0x1c0088523007a 0x19042e08446807b 0x1c0938523043e)))) (q (q (q (w 0x4401e819d095a 0x614171878c807b 0x67441a86090336 0xf43fd80131166) (w 0x1cd2008c0070022 0xf600380110102 0x1a021c0130085 0x1e402140518882)) (q (w 0xda02dc0130522 0xde01e80070b96 0x28c08b8065029d 0x1e402d8163088e) (w 0x10407780130522 0x1cf409780d90392 0x1c00284ad006e 0xaa020c0110aea))) (q (q (w 0x118411e81ad02ae 0x29c2b0818706be 0x3e440c86090f5a 0x10042da80130e5e) (w 0x1c01e8041006e 0x144396402b8022 0x29040db40378056 0x140158817006e)) (q (w 0xae00880070b96 0xaa01bc0d50165 0x13c0a3403d833a 0x146009805b0083) (w 0x98c18f804106ad 0x15d4543810b147a 0x4c27f806103be 0x14212882700a2))))))))) (q (q (q (q (q (q (q (w 0x73c30e40418b96 0x15d450a8013009e 0x64415b4051895a 0x10402885b50026) (w 0xa441cb813300b6 0x4401e801300f2 0x28f2028c02b000e 0x19e23184670656)) (q (w 0x2d41b180f11279 0xbe409a82da80d3 0x1894338865f0c8e 0x1a406980c70892) (w 0x19c05580a10916 0x42c1c3838d04ce 0x1841ac81850092 0x15840ef88310802))) (q (q (w 0x99c03340498026 0x1841ac810b070e 0x77c2ba800503f2 0x246c29a40678ac2) (w 0x77c2b0806700d7 0x19e2ba800503f2 0x30c30481930f21 0x98c034835f06ae)) (q (w 0x28408583870916 0x19c200806106b2 0x1240278123006a 0x1ac0c281490982) (w 0x15d400281f903be 0x16d400980410ac2 0x8f40ab40358082 0x4c30480a702b6)))) (q (q (q (w 0x6143c38c6f0093 0x140208035105e 0x18240b586fc806b 0x3ec15b874900be) (w 0x13e009846908d6 0x34240c980a70ed9 0x122c03480c3019e 0xd640508387071a)) (q (w 0x13c093840100c2 0x28542b0806b030a 0x15d400281f9006a 0x16d400981df0082) (w 0x1401a84db0082 0x1c1d28051024e 0x4601e802b0022 0x16d44108049084d))) (q (q (w 0x1c01e8809101e 0xac02c802b0022 0x2439a40078022 0x1cd401488270206) (w 0x409b40098026 0x5542b480710003 0x107c40c860b025a 0x2443285ab0026)) (q (w 0x21ac43086bd10da 0x4c1584009800e 0xae009815c8023 0x5da01ac01302e5) (w 0x4c0e3403d8026 0x13e00987ac8083 0x322028c013039d 0x4c0f840598026))))) (q (q (q (q (w 0x186009816680bf 0x97a033c01302f1 0x4c13f40698026 0x1c6009811680d7) (w 0xaba03ac01302b1 0x4c16140818026 0x2360098160810b 0xb9204cc01305bd)) (q (w 0x4c180409d8026 0x28e00983128143 0xe5a052c01311c5 0x4c0c440a78026) (w 0x5e00980168157 0xe2058c01307e9 0x4c20140398026 0x2ee009841e816b))) (q (q (w 0xad204bc013012d 0x4c0ca40c18026 0x31e00981a08187 0x68a05ec0130179) (w 0x4c1a840c98026 0x14e0098052819f 0xa42069c01301e5 0x4c01440d98026)) (q (w 0x39e00980e88053 0x3fa06bc01301ad 0x4c01740e98026 0x11e0098046805f) (w 0x44a075c0130211 0x10fc0d240138026 0x2406a80cd0882 0xf4410440cd800e)))) (q (q (q (w 0x206400380cd0e72 0x10f445840cd8012 0x242da80cc81df 0x220c00281a48013) (w 0xe42b48154819b 0x17ac02140398176 0x364098807f00da 0x1b6003881a8087)) (q (w 0x1c43081391675 0x1c444806d1116 0xdc00387f88177 0x2184036888b0176) (w 0x102401740bb800e 0x21bc30580ed05de 0x3c2048052805f 0x36430580ed00de))) (q (q (w 0x2a0445a400f80fa 0x3e05d843d001e 0x14e19280f507bd 0x3c05d843d0f35) (w 0x21bc0c78032801f 0x22d4051801e8067 0x1be093843d0206 0x16bc437806310c9)) (q (w 0x4b401c406380de 0x228445a85470c16 0xe621e806f00c6 0x2405d800f0b56) (w 0x3c01c843d152e 0x2a02007c0090176 0x3c05d80018002 0xbc25884248073)))))) (q (q (q (q (q (w 0x663f281370032 0x36430880a70265 0x6454b802f80fa 0x2405d800f0072) (w 0x16d4258885e80c7 0x16d4212406f8012 0xe400c806300de 0x3e00480bb001e)) (q (w 0x663c880830ef1 0x1c01cc5af013d 0x1be00785ab00c7 0x3c41b80830511) (w 0x2ec21e806f10da 0xbe01781ae80df 0x1e0204fc4b110f9 0x6c406384e10d16))) (q (q (w 0x148c32080a70962 0x39401781df013e 0x2ec007806f0002 0x114441740098012) (w 0xbc04187ec805f 0x1bc0008009084a 0x88c000c0bb001e 0x2600080bb01de)) (q (w 0x400487cf10f5 0x203c21e86d48003 0x1c00080099026 0xbe3cb8c84801f) (w 0x6000880f001e 0x10c60780251105 0xc9400084411116 0x3e00380291056)))) (q (q (q (w 0x3c012c6730199 0x20ac00088611032 0x16d400387390052 0x2b7a007c00710c2) (w 0x1b4445805b00a2 0x692021c00f000e 0x10c415804f00b6 0x2021c00710c2)) (q (w 0x22340218861004a 0x17843304025800e 0x1c4a037c0f5065a 0x124018875f031a) (w 0x220c0ef806f0f06 0x1b4445800511de 0x10c012882b009e 0x3c0038001111a))) (q (q (w 0x3e00388610b6a 0x1c43880070fe9 0x1cd421f800f801e 0x10fc3a240258b5e) (w 0x3c012843d0063 0x18c08d80008087 0x16ac0008575184e 0x6c0004049902a)) (q (w 0x22d40418837064a 0x6e024800f087a 0x19401080d1007d 0x266c03880bd18c2) (w 0x1284041847d00a2 0x1c74029878f003e 0x1be437986350332 0x20c41b83250036))))) (q (q (q (q (w 0x10c0938575116a 0x3c21e80010092 0x10f4024886d0b6a 0xf4015401b801e) (w 0x17444fc402b82aa 0x75c4af403f815a 0x2fc2e2855f09d2 0xf405240498db6)) (q (w 0x1c2406d814102aa 0xfc02480191072 0x1b8c31a89bb17be 0x10c2878c0f0dca) (w 0xdbc07581a70b8a 0xf541bf8027005a 0x15d400780d90992 0x12fc03f80d30002))) (q (q (w 0x46420a40198036 0x139c2748391018a 0xaa016c5c509a2 0x172015c085018a) (w 0xb401588f904a6 0x10f400c88b501b6 0xdfc01381a70b8a 0x3c06c84c907aa)) (q (w 0x1fc06980010aea 0x10f43cd801b097e 0x2a1c0264019801e 0x42ba85af10ca) (w 0x6e00380390032 0x26a013c43d106d 0x6400080070ce6 0xae12288b48033)))) (q (q (q (w 0x640158083004d 0x6600780070036 0x25405481510021 0x21c08e85a702de) (w 0x266c009813f029a 0x4625080010aea 0x6400280250061 0x16bc0194013801e)) (q (w 0x4c00781830332 0x1440088d348037 0x140c1878f068e 0x6c015801f001e) (w 0x140038013024e 0x1c01c80118032 0xac04188368027 0x6400280110026))) (q (q (w 0x16ac008c00f000e 0x1bfc2da80108027 0x2e2008c00f0026 0x4e2da87e5006e) (w 0x21f2006c2630019 0x443bd40198112 0x6c07b8a808037 0x6e00881af000e)) (q (w 0x884192800d1479 0x1cf43978561001b 0x13f4006401f825e 0x172c00c804b0ac2) (w 0x109400a8826801b 0x1f9400f800d0b6a 0x4cc22186070c2a 0x1e402d80a705da))))))) (q (q (q (q (q (q (w 0x36400d80050b96 0x440078001000e 0x1d740c68710801b 0xc7c30a80b10186) (w 0x54c51e88290f02 0x640ef85610366 0x562e58513036e 0x1f9406a81bb00a9)) (q (w 0x3400d8015000a 0x66000800f0022 0x172c212867302e1 0x4006801b0b6a) (w 0x12c4005401f8032 0x1400a8019003e 0x3c000800d0036 0x1c00480018022))) (q (q (w 0x14017880e800b 0x2dc08040018002 0x2002c07d00ce 0x2dc06e40038006) (w 0x209c03e807700c2 0x406b80d910d6 0x1441c40078006 0x36401a8047106a)) (q (w 0x16001800101ae 0x17243f280811051 0x36400080d5000a 0x1c2da80070006) (w 0x1ff4011807a800b 0xd405b806b059e 0x19c16e40078b92 0x17240238827000e)))) (q (q (q (w 0x406b80e901b2 0x1600180050aea 0x36400080810681 0x322003c0050006) (w 0x1cc05b80df0dde 0x35c06c882700c2 0x26001800101d2 0x2400280070fd9)) (q (w 0x38404e89aa800b 0x16405a806b02fa 0x1400b811f00be 0x2122003c0010b92) (w 0xa439a40098f8e 0x28fa005c003104e 0x2c37880030052 0x1040408a808017))) (q (q (w 0x172403a81210042 0x21b40558097011e 0x401a882710be 0x13c144400d8006) (w 0x172403a812100d2 0x16bc41b887d0156 0x3600680030002 0x3e3bf818510c1)) (q (w 0x61444540118b5e 0x2e00580110f1e 0x12b4008c1431501 0x2c0d784230006) (w 0x217a005c00d0846 0xc00088270182 0x66001867e802b 0x21ac063835510c1))))) (q (q (q (q (w 0x173436d80190016 0x400b88650a06 0x42005c00d000a 0x1b6c005853b091e) (w 0x5c43285030b9a 0x1400084230006 0x32005c5af001a 0x2e005886d0f8e)) (q (w 0x209c41a8c0505b9 0x2c220872e801b 0x20aa008c1850006 0x2c4148011087a) (w 0x110400340118006 0x20a400580110ef2 0xc41387c70006 0xc0078170800f))) (q (q (w 0x22c122400f8016 0x15cc01480b3024a 0x16d4000800b000e 0x11640224011801e) (w 0x2c0018011087a 0x137400980148007 0x2c00385cb0006 0x3a001c001006a)) (q (w 0xa407187e50b6a 0x108c003800b0002 0x1854326400f8006 0x170c16780e1001e) (w 0x2640028017006a 0x400580070156 0x2c0048002801f 0x51c43040098002)))) (q (q (q (w 0x3c08a80210142 0x2ac04c85c301ce 0x1c0058001006a 0x38c3f285b50012) (w 0x1c00184230052 0x5b2001c0010016 0x25c00780030c2a 0x170c16780e1049a)) (q (w 0x2640028017006a 0x400580070156 0xe2d6886c8003 0x2142002c0011611) (w 0x40f640078002 0x2e00080ca8013 0x1104000808d00ad 0x1cda005c00b000a))) (q (q (w 0x21c42e580af011a 0x2e00080050016 0x3e00087bb112d 0x2c00780d50005) (w 0x4a2001c00f0b66 0x166c39a80cf032e 0x209c435803b020e 0xdc2e587e5084a)) (q (w 0x3e00584230006 0x21ac40785c30075 0x108c01b800f0fca 0x3e00480030016) (w 0x1cac00e84b1101d 0x172c2118037084a 0x3c00180090002 0xe001800d0016)))))) (q (q (q (w 0xc00580291325 0x35400380928007 0x40f680030016 0x11c2001c0010196) (w 0x40018873000e 0xdec00088990c8a 0x10f45a5400b8002 0x1e00180070016)) (q (w 0x5a400080910f2d 0x400386928017 0x108c0058002800f 0xe0028009000e) (w 0x1c21180d50e55 0x7b40008003000a 0x2 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h58 h59 h63 h64 h92 h106 h108
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695793 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1011 u28 28),(R u36 Z2028 36),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z293,Z4133,Z293,Z293⟩,Z1221,(R Z2377 u106 106),Z3652⟩,⟨Z532,Z1532,(R u36 Z2655 36),Z3899⟩,⟨(R u16 Z782 16),(R (R Z1762 u100 100) u106 106),Z2889,Z3971⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4063,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R (R Z2139 u41 41) u44 44),Z3317⟩,⟨⟨Z389,Z4151,Z389,Z389⟩,(R u121 Z1277 121),Z2415,Z3719⟩,⟨Z558,Z1558,Z2682,Z3918⟩,⟨(R u16 Z799 16),(R u36 Z1831 36),(R u121 Z2941 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R u108 Z2259 108),Z3436⟩,⟨Z455,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2541,Z3789⟩,⟨Z656,(R Z1603 u127 127),Z2753,Z3935⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121),Z4008⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4115 u106 106),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1180,Z2329,Z3572⟩,⟨Z491,(R u85 Z1482 85),Z2630,Z3862⟩,⟨Z724,Z1659,(R u63 Z2811 63),Z3953⟩,⟨Z946,(R u37 Z1960 37),(R (R Z3182 u61 61) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4050,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1016,Z2045,Z3303⟩,⟨⟨Z332,Z4137,Z332,Z332⟩,Z1225,Z2383,Z3658⟩,⟨Z543,Z1538,Z2660,Z3903⟩,⟨(R u16 Z786 16),(R u36 Z1773 36),Z2906,Z3975⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3325⟩,⟨⟨(R Z403 u80 80),Z4156,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1319,(R Z2429 u127 127),Z3735⟩,⟨(R u16 Z566 16),(R u63 Z1566 63),Z2691,Z3922⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1843 36) u44 44),(R (R u121 Z2945 121) u122 122),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u108 (R Z2272 u106 106) 108),Z3446⟩,⟨Z466,Z1384,(R Z2589 u122 122),Z3823⟩,⟨Z671,(R u16 Z1614 16),Z2791,Z3940⟩,⟨Z926,(R u37 Z1913 37),(R u121 Z3041 121),Z4012⟩⟩,⟨⟨⟨Z178,(R Z4119 u106 106),Z178,Z178⟩,Z1199,Z2341,Z3578⟩,⟨Z502,(R u85 Z1493 85),Z2642,Z3874⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),Z2839,Z3957⟩,⟨Z969,(R u101 Z1986 101),Z3193,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2057,Z3307⟩,⟨⟨Z336,Z4142,Z336,Z336⟩,Z1229,Z2389,Z3666⟩,⟨Z547,Z1542,Z2665,Z3908⟩,⟨(R u16 Z790 16),Z1808,Z2910,Z3979⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4073,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u108 Z2198 108),Z3335⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4162,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2462 108),Z3758⟩,⟨(R u108 Z606 108),Z1582,(R Z2699 u100 100),Z3926⟩,⟨Z883,(R u101 Z1890 101),(R u58 (R u57 Z2950 57) 58),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),(R u37 Z2278 37),Z3508⟩,⟨Z473,(R Z1390 u92 92),Z2594,Z3829⟩,⟨Z702,Z1636,Z2796,Z3944⟩,⟨Z930,(R u101 Z1935 101),(R u108 Z3086 108),Z4018⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4124,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1213,Z2353,Z3603⟩,⟨Z515,Z1503,Z2646,Z3882⟩,⟨(R Z773 u80 80),(R u36 Z1723 36),(R Z2856 u127 127),Z3962⟩,⟨Z980,(R u101 Z1997 101),(R Z3205 u122 122),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R Z3311 u127 127)⟩,⟨⟨(R Z349 u69 69),Z4146,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1265 121),(R u63 Z2399 63),Z3707⟩,⟨Z554,Z1546,Z2675,Z3913⟩,⟨(R u16 Z794 16),(R Z1812 u100 100),(R u121 Z2937 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u108 Z2205 108),Z3408⟩,⟨(R u65 Z441 65),Z1341,(R u108 Z2473 108),Z3763⟩,⟨Z645,Z1591,(R u101 (R u85 Z2736 85) 101),Z3931⟩,⟨Z906,(R u101 Z1895 101),(R u58 (R u57 Z2954 57) 58),Z4003⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4098,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1168 85),(R u101 Z2313 101),Z3515⟩,⟨Z479,(R u21 Z1455 21),(R (R Z2616 u49 49) u59 59),Z3854⟩,⟨(R Z719 u80 80),(R Z1654 u92 92),Z2802,Z3948⟩,⟨Z941,(R u101 Z1939 101),(R u121 Z3138 121),(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,Z1217,Z2369,Z3620⟩,⟨Z521,Z1526,Z2651,Z3886⟩,⟨(R u16 Z778 16),Z1737,(R Z2881 u64 64),Z3966⟩,⟨Z984,Z2011,(R Z3210 u122 122),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),(R u36 Z2029 36),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,(R Z2378 u106 106),Z3653⟩,⟨Z539,Z1533,Z2656,Z3900⟩,⟨(R u16 Z783 16),Z1765,Z2893,Z3972⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),Z2170,Z3318⟩,⟨⟨(R Z400 u80 80),Z4152,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1280 121),Z2417,Z3721⟩,⟨Z559,Z1559,Z2684,Z3919⟩,⟨Z830,(R (R u36 Z1839 36) u44 44),(R u121 Z2942 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u108 Z2268 108),Z3437⟩,⟨Z459,(R (R Z1366 u28 28) u59 59),Z2574,Z3791⟩,⟨Z660,(R Z1604 u127 127),Z2764,Z3936⟩,⟨Z923,(R u37 Z1906 37),(R u121 Z3029 121),Z4009⟩⟩,⟨⟨⟨Z172,(R Z4116 u106 106),Z172,Z172⟩,Z1182,Z2330,Z3574⟩,⟨Z496,(R u85 Z1487 85),Z2636,Z3863⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),Z2813,Z3954⟩,⟨Z956,(R u37 Z1971 37),Z3186,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4051,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,Z2046,Z3304⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,Z1226,(R u63 Z2385 63),Z3660⟩,⟨Z544,Z1539,(R u36 Z2661 36),Z3904⟩,⟨(R u16 Z787 16),(R u36 Z1774 36),Z2907,Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3327⟩,⟨⟨(R Z404 u80 80),Z4157,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1322,(R Z2432 u127 127),Z3737⟩,⟨(R (R Z589 u28 28) u44 44),(R u63 Z1571 63),(R Z2694 u100 100),Z3923⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1844 36) u44 44),(R u58 (R u57 Z2947 57) 58),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4089,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3471⟩,⟨Z469,Z1385,(R Z2591 u122 122),Z3826⟩,⟨(R u16 Z674 16),(R u16 Z1620 16),Z2792,Z3941⟩,⟨Z927,(R u101 Z1932 101),Z3052,Z4013⟩⟩,⟨⟨⟨Z179,(R Z4120 u106 106),Z179,Z179⟩,Z1200,Z2342,Z3579⟩,⟨(R Z507 u106 106),Z1496,Z2643,Z3875⟩,⟨Z767,(R u101 (R u65 Z1703 65) 101),Z2842,Z3958⟩,⟨Z970,(R u101 Z1987 101),Z3199,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R Z2058 u100 100),Z3308⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,Z1230,(R u63 Z2390 63),Z3668⟩,⟨Z548,Z1543,(R u36 Z2666 36),Z3909⟩,⟨(R u16 Z791 16),Z1809,Z2911,Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u108 Z2200 108),Z3337⟩,⟨⟨(R u65 Z434 65),Z4163,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2466 108),Z3759⟩,⟨(R (R Z612 u80 80) u92 92),Z1584,Z2700,Z3927⟩,⟨Z894,(R u101 Z1891 101),(R u58 (R u57 Z2951 57) 58),Z4000⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,(R u85 Z1159 85),(R (R Z2299 u41 41) u61 61),Z3510⟩,⟨Z474,(R Z1391 u92 92),Z2601,Z3830⟩,⟨Z714,Z1641,Z2797,Z3945⟩,⟨Z932,(R u101 Z1936 101),(R u108 Z3095 108),Z4019⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4125,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1214,Z2358,Z3614⟩,⟨Z516,Z1511,Z2647,Z3883⟩,⟨(R Z774 u80 80),(R u36 Z1724 36),(R Z2858 u127 127),Z3963⟩,⟨Z981,(R u101 Z1998 101),(R Z3206 u122 122),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u121 Z2109 121),(R Z3312 u127 127)⟩,⟨⟨(R Z352 u69 69),Z4148,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1268 121),(R u63 Z2401 63),Z3708⟩,⟨Z555,Z1547,Z2677,Z3914⟩,⟨(R u16 Z795 16),(R Z1813 u100 100),(R u121 Z2938 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4081 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1105 85),Z2222,Z3412⟩,⟨(R u65 Z447 65),Z1358,(R u108 Z2478 108),Z3784⟩,⟨Z647,Z1596,(R u101 (R u85 Z2742 85) 101),Z3932⟩,⟨Z908,(R u101 Z1896 101),(R u58 (R u57 Z2955 57) 58),Z4004⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4099,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1169 85),(R u101 Z2317 101),Z3521⟩,⟨Z480,(R (R Z1470 u25 25) u61 61),(R (R Z2618 u49 49) u59 59),Z3858⟩,⟨(R Z720 u80 80),(R (R Z1655 u80 80) u92 92),Z2803,(R Z3950 u106 106)⟩,⟨Z943,(R u101 Z1940 101),(R u121 Z3150 121),Z4024⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,Z1218,Z2370,Z3632⟩,⟨Z522,Z1527,Z2652,Z3895⟩,⟨(R u16 Z779 16),Z1757,(R Z2884 u64 64),Z3967⟩,⟨Z985,(R u36 Z2016 36),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),(R u36 Z2030 36),Z3301⟩,⟨⟨(R Z298 u69 69),Z4135,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1223,(R Z2381 u106 106),Z3654⟩,⟨Z541,Z1536,(R u36 Z2657 36),Z3901⟩,⟨(R u16 Z784 16),(R u36 Z1770 36),Z2900,Z3973⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),Z2188,Z3321⟩,⟨⟨(R Z401 u80 80),Z4154,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1282,Z2421,Z3722⟩,⟨Z560,(R u63 Z1560 63),Z2686,Z3920⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1840 36) u44 44),(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3439⟩,⟨Z462,(R (R Z1367 u25 25) u59 59),Z2580,Z3792⟩,⟨(R Z669 u69 69),(R Z1605 u127 127),Z2778,Z3937⟩,⟨Z924,(R u37 Z1907 37),(R u121 Z3039 121),Z4010⟩⟩,⟨⟨⟨Z173,(R Z4117 u106 106),Z173,Z173⟩,Z1189,Z2336,Z3575⟩,⟨Z497,(R u85 Z1488 85),Z2639,Z3864⟩,⟨Z762,(R u37 (R u1 Z1672 1) 37),(R u63 Z2814 63),Z3955⟩,⟨Z967,Z1983,Z3188,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4052,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1036 u92 92),Z2051,Z3305⟩,⟨⟨Z334,Z4139,Z334,Z334⟩,Z1227,Z2387,Z3661⟩,⟨Z545,Z1540,(R u36 Z2663 36),Z3905⟩,⟨(R u16 Z788 16),(R u36 Z1775 36),Z2908,Z3977⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨⟨(R Z405 u80 80),Z4158,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1331,Z2435,Z3746⟩,⟨(R u108 Z595 108),(R u63 Z1572 63),(R Z2696 u100 100),Z3924⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2948 57) 58),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3491⟩,⟨Z471,(R Z1388 u92 92),(R Z2592 u122 122),Z3827⟩,⟨(R u16 Z683 16),(R (R Z1628 u28 28) u64 64),Z2793,Z3942⟩,⟨Z928,(R u101 Z1933 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨Z181,(R Z4121 u106 106),Z181,Z181⟩,Z1201,Z2345,Z3591⟩,⟨(R Z510 u106 106),Z1500,Z2644,Z3880⟩,⟨(R Z771 u80 80),(R u101 (R u65 Z1704 65) 101),Z2851,Z3959⟩,⟨Z971,(R u101 Z1995 101),Z3200,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4057,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),(R Z2060 u100 100),Z3309⟩,⟨⟨Z344,Z4144,Z344,Z344⟩,Z1231,(R u63 Z2392 63),Z3670⟩,⟨Z550,Z1544,(R u36 Z2667 36),Z3910⟩,⟨(R u16 Z792 16),Z1810,(R u121 Z2935 121),Z3982⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,(R u21 Z1085 21),(R u108 Z2201 108),Z3339⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1339 u122 122),(R u108 Z2467 108),Z3760⟩,⟨(R Z640 u5 5),Z1585,(R u37 (R u21 Z2710 21) 37),(R Z3929 u106 106)⟩,⟨Z897,(R u101 Z1892 101),(R u58 (R u57 Z2952 57) 58),Z4001⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,(R u85 Z1166 85),(R u101 Z2304 101),Z3512⟩,⟨Z475,(R Z1392 u92 92),Z2613,Z3831⟩,⟨Z715,Z1647,Z2798,Z3946⟩,⟨Z934,(R u101 Z1937 101),(R (R Z3100 u92 92) u122 122),Z4020⟩⟩,⟨⟨⟨Z284,Z4126,Z284,Z284⟩,Z1215,Z2359,Z3616⟩,⟨Z518,Z1514,Z2648,Z3884⟩,⟨(R Z775 u80 80),(R u36 Z1726 36),Z2859,Z3964⟩,⟨Z982,(R u101 Z2000 101),(R Z3207 u122 122),(R Z4039 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4061,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R Z2112 u106 106),(R Z3314 u127 127)⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,(R u121 Z1271 121),Z2412,Z3712⟩,⟨Z556,Z1550,Z2678,Z3915⟩,⟨(R u16 Z796 16),(R u36 Z1822 36),(R u121 Z2939 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4082 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u108 Z2255 108),Z3432⟩,⟨(R u65 Z449 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2485 u80 80),Z3786⟩,⟨Z648,(R Z1601 u127 127),(R u101 (R u85 Z2745 85) 101),Z3933⟩,⟨Z920,(R u101 Z1898 101),(R u58 (R u57 Z2956 57) 58),Z4006⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4100,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1170 85),(R u101 Z2320 101),Z3522⟩,⟨Z486,(R u85 Z1475 85),(R Z2619 u59 59),Z3860⟩,⟨(R Z721 u80 80),(R (R Z1657 u80 80) u92 92),Z2804,Z3951⟩,⟨Z944,(R u101 Z1941 101),(R Z3155 u127 127),Z4025⟩⟩,⟨⟨⟨Z290,Z4130,Z290,Z290⟩,Z1219,Z2371,Z3635⟩,⟨Z528,Z1529,(R u36 Z2653 36),Z3896⟩,⟨(R u16 Z780 16),(R (R Z1759 u100 100) u106 106),(R Z2885 u64 64),Z3968⟩,⟨Z988,(R u36 Z2017 36),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1015 u28 28),Z2031,Z3302⟩,⟨⟨Z331,Z4136,Z331,Z331⟩,Z1224,Z2382,Z3656⟩,⟨Z542,Z1537,(R u36 Z2659 36),Z3902⟩,⟨(R u16 Z785 16),(R u36 Z1771 36),Z2903,Z3974⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4068 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3322⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,Z1288,Z2426,Z3724⟩,⟨Z565,(R u63 Z1563 63),Z2688,Z3921⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1842 36) u44 44),(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4087,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3445⟩,⟨Z463,Z1381,(R Z2588 u122 122),Z3816⟩,⟨(R Z670 u69 69),Z1606,Z2790,Z3938⟩,⟨Z925,(R u37 Z1908 37),(R u121 Z3040 121),Z4011⟩⟩,⟨⟨⟨Z175,(R Z4118 u106 106),Z175,Z175⟩,Z1195,Z2340,Z3577⟩,⟨Z499,(R u85 Z1490 85),Z2641,Z3866⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),Z2838,Z3956⟩,⟨Z968,(R u101 Z1985 101),Z3192,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4054 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),Z2052,Z3306⟩,⟨⟨Z335,Z4141,Z335,Z335⟩,Z1228,(R u63 Z2388 63),Z3665⟩,⟨Z546,Z1541,(R u36 Z2664 36),(R Z3907 u106 106)⟩,⟨(R u16 Z789 16),Z1785,Z2909,Z3978⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u108 Z2197 108),Z3333⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨(R u108 Z600 108),Z1580,(R Z2698 u100 100),Z3925⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u58 (R u57 Z2949 57) 58),Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2276,Z3495⟩,⟨Z472,(R Z1389 u92 92),(R Z2593 u122 122),Z3828⟩,⟨(R u16 Z687 16),Z1634,Z2794,Z3943⟩,⟨Z929,(R u101 Z1934 101),(R u108 Z3084 108),Z4017⟩⟩,⟨⟨⟨Z184,(R Z4122 u106 106),Z184,Z184⟩,Z1202,Z2347,Z3602⟩,⟨Z512,Z1501,Z2645,Z3881⟩,⟨(R Z772 u80 80),Z1712,(R Z2854 u127 127),Z3961⟩,⟨Z972,(R u101 Z1996 101),Z3204,Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,(R Z1041 u92 92),(R u121 Z2102 121),Z3310⟩,⟨⟨Z346,Z4145,Z346,Z346⟩,Z1232,(R u63 Z2394 63),Z3680⟩,⟨Z551,Z1545,Z2674,Z3911⟩,⟨(R u16 Z793 16),Z1811,(R u121 Z2936 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4076,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u108 Z2202 108),Z3341⟩,⟨(R u65 Z440 65),(R (R Z1340 u92 92) u122 122),(R u108 Z2472 108),Z3762⟩,⟨(R Z642 u5 5),Z1587,(R u37 (R u21 Z2716 21) 37),Z3930⟩,⟨Z898,(R u101 Z1894 101),(R u58 (R u57 Z2953 57) 58),Z4002⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4097,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1167 85),(R u101 Z2311 101),Z3514⟩,⟨Z478,Z1393,(R (R Z2615 u49 49) u59 59),Z3832⟩,⟨(R Z718 u80 80),(R (R Z1653 u80 80) u92 92),Z2799,Z3947⟩,⟨Z936,(R u101 Z1938 101),(R u121 Z3137 121),Z4021⟩⟩,⟨⟨⟨Z285,Z4127,Z285,Z285⟩,Z1216,Z2365,Z3619⟩,⟨Z519,Z1525,(R u36 Z2650 36),Z3885⟩,⟨Z776,(R u36 Z1727 36),(R Z2880 u64 64),Z3965⟩,⟨Z983,Z2009,(R Z3209 u122 122),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u58 Z2134 58),(R Z3315 u127 127)⟩,⟨⟨Z385,Z4150,Z385,Z385⟩,(R u121 Z1274 121),Z2413,Z3716⟩,⟨Z557,Z1553,Z2680,Z3916⟩,⟨(R u16 Z797 16),(R u36 Z1825 36),(R u121 Z2940 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u108 Z2256 108),Z3434⟩,⟨(R u65 Z450 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2516 121),Z3787⟩,⟨Z651,(R Z1602 u127 127),(R u101 (R u85 Z2746 85) 101),Z3934⟩,⟨Z921,(R u101 Z1901 101),(R u121 Z3027 121),Z4007⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4114 u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1171 85),Z2325,Z3524⟩,⟨Z488,(R u85 Z1481 85),Z2627,Z3861⟩,⟨(R Z723 u80 80),(R (R Z1658 u80 80) u92 92),Z2806,Z3952⟩,⟨Z945,Z1957,Z3158,Z4026⟩⟩,⟨⟨⟨Z292,Z4131,Z292,Z292⟩,Z1220,Z2375,Z3641⟩,⟨Z531,Z1530,Z2654,Z3897⟩,⟨(R u16 Z781 16),(R (R Z1760 u100 100) u106 106),Z2887,(R Z3970 u106 106)⟩,⟨Z989,(R u36 Z2023 36),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
