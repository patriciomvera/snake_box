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
private def s2694931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939990040) (lf 57349) (lf 57349)) (lf 55528357437477) (lf 11953940561512599404548) (lf 7584210991)) (node (node (lf 92919001391241) (lf 15302156388) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 16040730831) (lf 1153060609606910140)) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (lf 132503030849681) (lf 53332555816989) (lf 3424553)) (node (lf 1286173) (lf 95509714830349899919622172) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 1409359877) (lf 86871887822876) (lf 1409359877) (lf 1409359877)) (lf 8412490009117514285188) (lf 963883583311200390) (lf 132507192107217)) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 6510223377) (lf 141303352131776)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 12282388627) (lf 139103322218701) (lf 3473717)) (node (lf 990878240020267148) (lf 139100905906333) (lf 8121032807) (lf 3342703))) (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 1794255) (lf 2056419)) (node (node (lf 936845489248256136) (lf 125356405981236) (lf 936845489248256136) (lf 936845489248256136)) (lf 4228243471) (lf 14430134419) (lf 3383707)) (node (node (lf 118208171532435) (lf 138553766936676) (lf 118208171532435) (lf 118208171532435)) (lf 170428463505430) (lf 6376054815) (lf 3195205)) (node (lf 999903581552427150) (lf 106115691405471) (lf 132506789388457) (lf 3219847))) (node (node (node (lf 1677795335) (lf 11274616867) (lf 1677795335) (lf 1677795335)) (lf 10920940892388331929608) (lf 14027432077) (lf 25233924200)) (node (node (lf 29138736029715) (lf 12214796342) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 14430036119) (lf 3277083)) (node (lf 84122707067016) (lf 12819341499) (lf 15504023779) (lf 3490125)) (node (lf 4362280977) (lf 106115624304816) (lf 62129722466349) (lf 98965710602256)))) (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 15369543813) (lf 132507192058031)) (node (node (lf 756688309946753156) (lf 1335403) (lf 756688309946753156) (lf 756688309946753156)) (lf 1925307) (lf 13893165199) (lf 7449862207)) (node (node (lf 10537312389) (lf 15436636262) (lf 10537312389) (lf 10537312389)) (lf 106114751766673) (lf 12839366271999406604316) (lf 3162411)) (node (lf 1946329101) (lf 103916399665309) (lf 9076870068535266394278) (lf 3539297))) (node (node (node (lf 78582687194285503361908741) (lf 98966515908636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239724216359) (lf 1477237857751449668) (lf 132507057660081)) (node (node (lf 96216999387271) (lf 126455112319016) (lf 96216999387271) (lf 96216999387271)) (lf 11611185293) (lf 123709085573265) (lf 3227907)) (node (node (lf 47832446984199) (lf 138552827412566) (lf 47832446984199) (lf 47832446984199)) (lf 1387141674136010772) (lf 14832738461) (lf 3424567)) (node (lf 1302559) (lf 9298010295745849426076) (lf 7584161893) (lf 3457393))) (node (node (node (lf 9597689991) (lf 100066161770526) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 1613973) (lf 3490067)) (node (node (lf 118209782210711) (lf 15436021862) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 123710025097375) (lf 3375433)) (node (lf 6509813789) (lf 105015911309471) (lf 131957033566376) (lf 3506557))) (node (node (node (lf 1677795333) (lf 12214255651) (lf 1677795333) (lf 1677795333)) (lf 97318121824393) (lf 15906611405) (lf 1135045110511911098)) (node (node (lf 29139004465157) (lf 117660629778496) (lf 29139004465157) (lf 29139004465157)) (lf 62126769446957) (lf 1761433) (lf 3211553)) (node (lf 87421711769747) (lf 16845889723) (lf 128108474179749) (lf 3408215)) (node (lf 10625612833327407104016) (lf 140750441922736) (lf 132507057823917) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 6912925767) (lf 1076488969238724782)) (node (node (lf 95117487743109) (lf 983075) (lf 95117487743109) (lf 95117487743109)) (lf 4094042157) (lf 8781650092566125265038) (lf 210014103650366)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 139103322218715) (lf 3309867)) (node (lf 6241624093) (lf 106115557138589) (lf 9076870067985174806694) (lf 3506535))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 56627600613383) (lf 1477237857751433224) (lf 8892402629997261095088)) (node (node (lf 113810124955783) (lf 11275272232) (lf 113810124955783) (lf 113810124955783)) (lf 15906218125) (lf 132505178579089) (lf 3326211)) (node (node (lf 118207768879251) (lf 15772418144) (lf 118207768879251) (lf 118207768879251)) (lf 103366241173668) (lf 1826911) (lf 3391803)) (node (lf 87421577519247) (lf 4362592311) (lf 8121098345) (lf 3375481))) (node (node (node (lf 11208351879) (lf 117658348077086) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 7315529805) (lf 991333)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 52232641372183) (lf 3162391)) (node (node (lf 7896026205551422750854) (lf 983147) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107989974220161190) (lf 1004422578034032798) (lf 3490121)) (node (lf 6509813777) (lf 860289795624386718) (lf 1958123) (lf 3473791))) (node (node (node (lf 2751602697) (lf 1597475) (lf 2751602697) (lf 2751602697)) (lf 1044931881915957412) (lf 1695823) (lf 141304224768189)) (node (node (lf 99516071190675) (lf 12885778496) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446929) (lf 1558297154291458074) (lf 3227941)) (node (lf 102815008776339) (lf 1548349) (lf 1044961022799544484) (lf 3539287)) (node (lf 319523) (lf 581699) (lf 139104127590573) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 15771828248) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 127008023109831) (lf 13577312605488510992432)) (node (node (lf 112711552868493) (lf 98967321215016) (lf 112711552868493) (lf 112711552868493)) (lf 7315365933) (lf 6510223437) (lf 141303419248833)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 139103053766813) (lf 3178801)) (node (lf 103914386186381) (lf 139101174472861) (lf 7047274597) (lf 3211631))) (node (node (node (lf 11074183301) (lf 15771861020) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 1695949) (lf 2056439)) (node (node (lf 82209907429028706310520840) (lf 12080144436) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228259887) (lf 1761491) (lf 3482023)) (node (node (lf 100615582834823) (lf 126459138850916) (lf 100615582834823) (lf 100615582834823)) (lf 103366241058964) (lf 6510338127) (lf 3440961)) (node (lf 855771350710796430) (lf 4228341791) (lf 108807751488355205487820840) (lf 3473785))) (node (node (node (lf 13356032135) (lf 15771877406) (lf 13356032135) (lf 13356032135)) (lf 26940786647049) (lf 100344827939109294114897932) (lf 827445)) (node (node (lf 14161240211) (lf 125356540198966) (lf 14161240211) (lf 14161240211)) (lf 16040452239) (lf 1540282755446259734) (lf 3375385)) (node (node (lf 1677910025) (lf 16107110512) (lf 1677910025) (lf 1677910025)) (lf 9076653868811560468630) (lf 141302345490641) (lf 3244363)) (node (lf 6509797401) (lf 4362575921) (lf 62129722662989) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 14362632278) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915941000) (lf 5302181903) (lf 141304224653501)) (node (node (lf 12147925139) (lf 138551351017536) (lf 12147925139) (lf 12147925139)) (lf 97318524493969) (lf 14698569883) (lf 3309863)) (node (lf 837756402579759250) (lf 35738221977629) (lf 61029808136231) (lf 3293533)) (node (lf 1859747) (lf 1859779) (lf 9298240007368015970476) (lf 138548129792016))))) (node (node (node (node (node (lf 155653) (lf 92369177608216) (lf 155653) (lf 155653)) (lf 29139809902597) (lf 15369609413) (lf 7449927727)) (node (node (lf 756683911430455428) (lf 15435874339) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532079) (lf 14027448463) (lf 1153060609606779068)) (node (node (lf 10268876933) (lf 15301640259) (lf 10268876933) (lf 10268876933)) (lf 106114751766697) (lf 53332555702301) (lf 3457321)) (node (lf 1946378261) (lf 106115557187765) (lf 128108608413863) (lf 3473761))) (node (node (node (lf 4630585349) (lf 10469269532) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 1035941177349128326) (lf 141303419363561)) (node (node (lf 918828892453707908) (lf 117659019165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686285) (lf 7583965201) (lf 3162371)) (node (node (lf 47832446984211) (lf 15772336214) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 123709890863261) (lf 3506485)) (node (lf 990895282651873428) (lf 7084401006900703232156) (lf 66527500754985) (lf 3375473))) (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 1925327) (lf 2056403)) (node (node (lf 936845489248239752) (lf 126455917625396) (lf 936845489248239752) (lf 936845489248239752)) (lf 7449600047) (lf 14161584277) (lf 3211535)) (node (node (lf 118209782145171) (lf 15435915366) (lf 118209782145171) (lf 118209782145171)) (lf 170427993604118) (lf 123710025195735) (lf 3227973)) (node (lf 8191210140077751713934) (lf 106115691372719) (lf 131957033582820) (lf 3375485))) (node (node (node (lf 2751537159) (lf 11275624488) (lf 2751537159) (lf 2751537159)) (lf 10920940892388331913224) (lf 14832738501) (lf 16980599003)) (node (node (lf 15944596496389) (lf 138550679928886) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446959) (lf 16577650839) (lf 3293467)) (node (lf 1269787) (lf 12685107355) (lf 1876069) (lf 3359055)) (node (lf 6509764625) (lf 1153027620231151792) (lf 110016824868412175078228012) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 1026932878448541828) (lf 132507191861423)) (node (node (lf 1155085) (lf 1925283) (lf 1155085) (lf 1155085)) (lf 1053944579064430754) (lf 16040845519) (lf 25636487262)) (node (node (lf 12147990677) (lf 1925187) (lf 12147990677) (lf 12147990677)) (lf 132504104607917) (lf 12839492372788972978204) (lf 3195179)) (node (lf 4093878293) (lf 139100906021045) (lf 8781695141208057757862) (lf 3359079))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 1477224662940811272) (lf 141303419314385)) (node (node (lf 96217938927759) (lf 11275165736) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 132505178595473) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 125359358771296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996995749) (lf 16980353181) (lf 3473719)) (node (lf 4228112407) (lf 1564735) (lf 8121032805) (lf 3482023))) (node (node (node (lf 10134560903) (lf 105563719991326) (lf 10134560903) (lf 10134560903)) (lf 127005338427527) (lf 1679437) (lf 1728691)) (node (node (lf 1234000593027235859) (lf 12080578612) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11879702671) (lf 14832672917) (lf 3178773)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 135802505322663) (lf 122610245099679) (lf 3408201)) (node (lf 2080579601) (lf 105015642808479) (lf 893035) (lf 3359103))) (node (node (node (lf 2751537157) (lf 12215148598) (lf 2751537157) (lf 2751537157)) (lf 128104984289445) (lf 14832738445) (lf 2072701)) (node (node (lf 10182728842672787832836) (lf 123158187999296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416572945) (lf 1843353) (lf 3244321)) (node (lf 102815008792731) (lf 12550824091) (lf 130307497435301) (lf 3424599)) (node (lf 10625756948515482959888) (lf 140750441906352) (lf 139104396091597) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 5839052807) (lf 1974385)) (node (node (lf 112709673787525) (lf 1335416) (lf 112709673787525) (lf 112709673787525)) (lf 7315267629) (lf 1712209) (lf 141304224686305)) (node (node (lf 30238247673875) (lf 16107724912) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 123709890977949) (lf 3326251)) (node (lf 85837127663780156267462668) (lf 139101174472885) (lf 1908841) (lf 3342697))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 745549) (lf 9445818464107209818288)) (node (node (lf 113811198828687) (lf 138549740404776) (lf 113811198828687) (lf 113811198828687)) (lf 8707709976289488437388) (lf 132506252353681) (lf 3350935)) (node (node (lf 87421443301511) (lf 131956428636256) (lf 87421443301511) (lf 87421443301511)) (lf 103366241173652) (lf 6510338139) (lf 3277117)) (node (lf 105014032031895) (lf 4362592303) (lf 66528037642281) (lf 3408249))) (node (node (node (lf 13355835527) (lf 123155906297886) (lf 13355835527) (lf 13355835527)) (lf 8486322024707295297670) (lf 6241755205) (lf 991285)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 188022797295686) (lf 3211543)) (node (node (lf 1253401) (lf 1925240) (lf 1253401) (lf 1253401)) (lf 1107989974220161174) (lf 1843297) (lf 3539273)) (node (lf 6510092319) (lf 1581121) (lf 1925347) (lf 3506559))) (node (node (node (lf 2751668233) (lf 1335363) (lf 2751668233) (lf 2751668233)) (lf 8560081976655523119240) (lf 5436465223) (lf 139105067180253)) (node (node (lf 10268876947) (lf 15772155968) (lf 10268876947) (lf 10268876947)) (lf 91880723694654925561987088) (lf 16846135515) (lf 3162407)) (node (lf 120407194820755) (lf 35738222026805) (lf 1062975421309026468) (lf 3440987)) (node (lf 1351843) (lf 1614019) (lf 130307497500845) (lf 15771762704)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 118211393151111) (lf 13577312605488242360368)) (node (node (lf 95118293049477) (lf 100066832859176) (lf 95118293049477) (lf 95118293049477)) (lf 7315234829) (lf 7583965261) (lf 141304157569248)) (node (node (lf 30238247673863) (lf 16913031292) (lf 30238247673863) (lf 30238247673863)) (lf 12550840499) (lf 15101305037) (lf 3211569)) (node (lf 121506572230797) (lf 103915996946589) (lf 66528037642343) (lf 3244399))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 1679555) (lf 2023651)) (node (node (lf 792713258540826760) (lf 13087703092) (lf 792713258540826760) (lf 792713258540826760)) (lf 7449485359) (lf 1794259) (lf 3514795)) (node (node (lf 118207768879239) (lf 15772450916) (lf 118207768879239) (lf 118207768879239)) (lf 1499191) (lf 6510338079) (lf 3522881)) (node (lf 999886538786652302) (lf 4228309039) (lf 132506789404901) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920688686960707141640) (lf 14027432133) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3473689)) (node (node (lf 1677893641) (lf 138554572243056) (lf 1677893641) (lf 1677893641)) (lf 1531963) (lf 141302345474257) (lf 3260747)) (node (lf 4362313745) (lf 1441187619047702576) (lf 62129722662957) (lf 86871082516496))) (node (node (node (lf 84122371432581) (lf 15033172003) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 141304224522429)) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849705) (lf 16846119067) (lf 3326247)) (node (lf 981886983952629915) (lf 35738221912093) (lf 1612349146718330950) (lf 3318163)) (node (lf 1351717) (lf 1613893) (lf 1957999) (lf 85772107743256))))) (node (node (node (node (node (lf 548869) (lf 98966247473176) (lf 548869) (lf 548869)) (lf 55528894308389) (lf 13758931077) (lf 110620845065368920025317422)) (node (node (lf 756688309476966532) (lf 15436374118) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925295) (lf 14966972615) (lf 1139548160517701820)) (node (node (lf 12147957909) (lf 15302418532) (lf 12147957909) (lf 12147957909)) (lf 97318390276241) (lf 68725987057693) (lf 3506473)) (node (lf 4093878299) (lf 106115557187741) (lf 131407143297191) (lf 3490145))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 5436399625) (lf 141303419363537)) (node (node (lf 9961593105864873598982) (lf 123156577386536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906250925) (lf 101553901350691461298487312) (lf 3187075)) (node (node (lf 47830836371463) (lf 131955757547606) (lf 47830836371463) (lf 47830836371463)) (lf 1482805) (lf 139103322218653) (lf 3522869)) (node (lf 990895282651873420) (lf 9298023808194401697964) (lf 7047274537) (lf 3408241))) (node (node (node (lf 4764917767) (lf 92369580261406) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 1794243) (lf 2056371)) (node (node (lf 1204243) (lf 12080472116) (lf 1204243) (lf 1204243)) (lf 91277957943850287122137102) (lf 1810629) (lf 3490065)) (node (node (lf 100615985488007) (lf 15772467302) (lf 100615985488007) (lf 100615985488007)) (lf 1396149973036613654) (lf 123710025195679) (lf 3342661)) (node (lf 2080612377) (lf 106115691372703) (lf 128108541542568) (lf 3391869))) (node (node (node (lf 1140924421) (lf 12080021539) (lf 1140924421) (lf 1140924421)) (lf 97318121824421) (lf 15906480325) (lf 16980598971)) (node (node (lf 29139004497941) (lf 12885450816) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 9076798001593970114710) (lf 3522845)) (node (lf 10404224882845128286226) (lf 16845873339) (lf 130307766132933) (lf 3211601)) (node (lf 6510092313) (lf 140750441922748) (lf 139104396091621) (lf 105562780467216)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 1630279) (lf 131407143362735)) (node (node (lf 15944059559941) (lf 16107044899) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 14966972559) (lf 25636487230)) (node (node (lf 12147925125) (lf 1597547) (lf 12147925125) (lf 12147925125)) (lf 132503030833297) (lf 12839492374438441746460) (lf 3244331)) (node (lf 6241361941) (lf 139100906021021) (lf 9076843046387410583718) (lf 3424615))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 30239321546759) (lf 1477237857080344584) (lf 9445818464107210014928)) (node (node (lf 113810124972175) (lf 15771959336) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 132506252353741) (lf 3260675)) (node (node (lf 87421443301523) (lf 126458870415456) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995733) (lf 139103053652125) (lf 3506487)) (node (lf 6375596055) (lf 4362592315) (lf 66527500738601) (lf 3506545))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 5436448837) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 120960373522580) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 16107044971) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 135801968320663) (lf 122609976598687) (lf 3424585)) (node (lf 4362330137) (lf 864796144299327662) (lf 909419) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 12885426211) (lf 22541666230281) (lf 22541666230281)) (lf 128104447385737) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 10182836931262867980292) (lf 125357211287616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62126769446953) (lf 15034138776) (lf 3326241)) (node (lf 120407194837147) (lf 16845856923) (lf 1062977070778040516) (lf 3473751)) (node (lf 1335331) (lf 1597507) (lf 139104396091565) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 56630687883271) (lf 62129722499121)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 6510223439) (lf 141304224686273)) (node (node (lf 47830433718291) (lf 983107) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 16980353243) (lf 3391789)) (node (lf 86322065875085) (lf 106115557073053) (lf 62129454243941) (lf 3309933))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 745551) (lf 9445818464106941382832)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 1080987069898670284) (lf 3391749)) (node (node (lf 100615985504407) (lf 15033368672) (lf 100615985504407) (lf 100615985504407)) (lf 99517749035156) (lf 6510338135) (lf 3350935)) (node (lf 122606218076311) (lf 4362592287) (lf 7584161833) (lf 3424633))) (node (node (node (lf 11208417415) (lf 125354929586206) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 7315497029) (lf 1024101)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (lf 12819226767) (lf 188022797295638) (lf 3277079)) (node (node (lf 1677910037) (lf 16912449643) (lf 1677910037) (lf 1677910037)) (lf 1107986125593821334) (lf 1585320401457348688) (lf 3162443)) (node (lf 1946361873) (lf 4362592317) (lf 2056427) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 1597603) (lf 84122371432583) (lf 84122371432583)) (lf 1044928033423917192) (lf 7449747535) (lf 139105067180221)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 91882494649641645491191824) (lf 14832853147) (lf 3211559)) (node (lf 120409073901723) (lf 35738222026781) (lf 1062977070777794724) (lf 3178845)) (node (lf 1368227) (lf 1630403) (lf 139104127393965) (lf 131951059927056)))) (node (node (node (node (lf 873787397950718084) (lf 10201530392) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 127007486173319) (lf 13577312604388730732592)) (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307602444) (lf 62128917192781) (lf 141304157569216)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 12148170899) (lf 16980386013) (lf 3375413)) (node (lf 103914386137229) (lf 139100905971885) (lf 7584161895) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 10469965852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196615) (lf 1794253) (lf 2023635)) (node (node (lf 936828446616682632) (lf 117659824472116) (lf 936828446616682632) (lf 936828446616682632)) (lf 3154436111) (lf 1728659) (lf 3522821)) (node (node (lf 118209782161559) (lf 131956697071716) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 6376087639) (lf 3547567)) (node (lf 999903581552459926) (lf 4228309023) (lf 128108608659625) (lf 3539321))) (node (node (node (lf 1122313) (lf 10604183582) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 14832771277) (lf 16577781943)) (node (node (lf 1220629) (lf 15772074038) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 14967038151) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 16912449656) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 17248821457) (lf 3293515)) (node (lf 6509797393) (lf 141300197744829) (lf 68727060930637) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 15033720928) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 14027448519) (lf 139104127525053)) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783057) (lf 9224371956933029675162) (lf 3375401)) (node (lf 981886983818403986) (lf 68723839311901) (lf 1612349146718330918) (lf 3375457)) (node (lf 29140078370853) (lf 6778626117) (lf 7584211047) (lf 86871619387416))))) (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 55528088969221) (lf 125907840311429) (lf 132507192058063)) (node (node (lf 756688309946753158) (lf 1925155) (lf 756688309946753158) (lf 756688309946753158)) (lf 1532067) (lf 16040714439) (lf 1153060608667254972)) (node (node (lf 99516339626117) (lf 15435874371) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833321) (lf 12839492374438441861196) (lf 3522857)) (node (lf 6241361947) (lf 139101174472891) (lf 9076870068535266394310) (lf 3514795))) (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 7047012361) (lf 132507057856721)) (node (node (lf 87420906365063) (lf 125355600674856) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 132506252353743) (lf 3195139)) (node (node (lf 47832447049751) (lf 14362280022) (lf 47832447049751) (lf 47832447049751)) (lf 33538661720085) (lf 16980353229) (lf 3359031)) (node (lf 990895282651824268) (lf 9298023808194401632412) (lf 66528037642341) (lf 3441009))) (node (node (node (lf 4765048839) (lf 98966650126366) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 1925339) (lf 1859795)) (node (node (lf 1543675923) (lf 15772057652) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 1810581) (lf 3391763)) (node (node (lf 118208171532423) (lf 131956831289446) (lf 118208171532423) (lf 118208171532423)) (lf 1396149973036613654) (lf 123710025162911) (lf 3227975)) (node (lf 4362330141) (lf 106115691307167) (lf 131957033582760) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 12080930868) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 13758931085) (lf 16846119099)) (node (node (lf 29138736029701) (lf 13087801408) (lf 29138736029701) (lf 29138736029701)) (lf 62125695672361) (lf 1843415) (lf 3178785)) (node (lf 10404369013426501156891) (lf 12819325083) (lf 130307766132901) (lf 3359063)) (node (lf 6510092305) (lf 1153027620231151792) (lf 132507057823949) (lf 9664225296)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 5839118407) (lf 1080995317913600174)) (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 16040714383) (lf 25636356158)) (node (node (lf 6641530511650192507012) (lf 1925315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 15101305051) (lf 3260715)) (node (lf 4093878285) (lf 106115557138605) (lf 9076870068535266164902) (lf 3457383))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 1477237857751449608) (lf 9445818464107210014896)) (node (node (lf 96217938911367) (lf 131952670539816) (lf 96217938911367) (lf 96217938911367)) (lf 15906349229) (lf 123709085556881) (lf 3293443)) (node (node (lf 100615582834835) (lf 15033262176) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 9298167940976811278492) (lf 3522871)) (node (lf 6375858207) (lf 35738356211743) (lf 7047258153) (lf 3252619))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 6241787981) (lf 1024121)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1761367) (lf 3326229)) (node (node (lf 7896026202252887867526) (lf 16108052592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855784546461073558) (lf 1008928926708973774) (lf 3457353)) (node (lf 6509813785) (lf 864796144299262110) (lf 1941739) (lf 3441023))) (node (node (node (lf 1677860873) (lf 12886237248) (lf 1677860873) (lf 1677860873)) (lf 792726454291169416) (lf 8707854109071898083468) (lf 141304224768237)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 62125695639569) (lf 6241869851) (lf 3178789)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3490135)) (node (lf 303139) (lf 565315) (lf 139104127590605) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 10201423896) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 98531217821735768159698950) (lf 13577312605488510992464)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 7583965263) (lf 141304224555201)) (node (node (lf 30238650343447) (lf 1597560) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 14832853149) (lf 3457327)) (node (lf 103914386186389) (lf 139101174472877) (lf 66527500755045) (lf 3342701))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 9445818463007429755056)) (node (node (lf 927837191354310790) (lf 105565196386356) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719399) (lf 1080978823360118928) (lf 3449251)) (node (node (lf 118208171548823) (lf 138553498501216) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 53332690001951) (lf 3375425)) (node (lf 122608365592731) (lf 4228341815) (lf 8121032745) (lf 3449251))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 26940786663433) (lf 7315628109) (lf 1024053)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 188022327394326) (lf 3326231)) (node (node (lf 13745439023113) (lf 16913358972) (lf 13745439023113) (lf 13745439023113)) (lf 1107989974220062870) (lf 17248821471) (lf 3195211)) (node (lf 4362313753) (lf 4362592305) (lf 1941613) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957384) (lf 7449731143) (lf 141304224653533)) (node (node (lf 10537312403) (lf 12885884992) (lf 10537312403) (lf 10537312403)) (lf 106114751783081) (lf 14967070875) (lf 3227943)) (node (lf 120409073868947) (lf 35738221977645) (lf 1892455) (lf 3277149)) (node (lf 1466531) (lf 1728707) (lf 8855504637150434525356) (lf 9664659472)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 127008023044231) (lf 141303419363565)) (node (node (lf 774704907479523460) (lf 11274838056) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686309) (lf 7584096337) (lf 141304157438144)) (node (node (lf 47832447000599) (lf 125358687682646) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 15101304989) (lf 3391797)) (node (lf 846763051944411276) (lf 139100905971869) (lf 62129454243881) (lf 3309935))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 1695939) (lf 2023603)) (node (node (lf 936845489248256140) (lf 123157382692916) (lf 936845489248256140) (lf 936845489248256140)) (lf 7449468967) (lf 14698602707) (lf 3547567)) (node (node (lf 100615985488019) (lf 15301804132) (lf 100615985488019) (lf 100615985488019)) (lf 170428463505446) (lf 6376054863) (lf 3178821)) (node (lf 999903581552459918) (lf 106115691405495) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 138549069316126) (lf 22541666164743) (lf 22541666164743)) (lf 10920940888539839889416) (lf 15906513101) (lf 16577650871)) (node (node (lf 15944596496403) (lf 131953610063926) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 16577650887) (lf 3522841)) (node (lf 10268893321) (lf 1414164371881811994) (lf 1153045214564942032) (lf 3342667)) (node (lf 6510092317) (lf 141300197728433) (lf 68727060930605) (lf 92368640737296))) (node (node (node (lf 92919001325701) (lf 15301640227) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 14966989007) (lf 1153060609606910172)) (node (node (lf 10537345173) (lf 15033172035) (lf 10537345173) (lf 10537345173)) (lf 132504104607919) (lf 1810525) (lf 3408169)) (node (lf 981886983952621714) (lf 68723570810909) (lf 1612345848116068390) (lf 3408225)) (node (lf 24741763391493) (lf 6778560517) (lf 7584211023) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd5a4afc41109a5 0xce21a7c34f0c7e 0xd5e08382190736 0xce24b0c31906a5) (w 0x1a3a4b1c1070426 0x119c0504965877a 0x25a61c8833292cf 0x1d244b5c7cd0ecd)) (q (w 0x1ae43c7857e92db 0x8bc26c86b98eda 0x1c9a4b7c4110b4a 0xd0436c89718f9a) (w 0x25d629d896492e7 0xcfa3e2c7c70f89 0x9ec4bbc3bb0452 0x1aac377870d0416))) (q (q (w 0x2435186a90d4a 0x25e616c80b48ddf 0x25ee31f86490b11 0x5fa4bec5fd0d19) (w 0x25fe0d081a706c6 0x1dac35b87cf0d1d 0x15242a284488d6f 0x260e09383409303)) (q (w 0x724c2c7cd0f95 0x13524c3c12d0266 0x49c2a089898d6e 0x1e963e287a49317) (w 0x1f16190831f02f9 0x232446685e51181 0x263e31c867e931b 0x26461e083c70515)))) (q (q (q (w 0x264e3e587cd0f61 0x10dc36187c10ead 0x60028001014a 0x1636087cb0d1d) (w 0x2963c787ab0ed9 0xd4a361c7870f09 0x1aec3e947858cbe 0x85449d828a932b)) (q (w 0x1a3a4cbc1f3041a 0x1b4c09549998762 0x266e08288288da7 0xa2a4cec63f0665) (w 0xaf419f499f8606 0xc441f542bd8582 0x268623686848583 0x1e8a4d1c1051131))) (q (q (w 0x41446549a58f9a 0x26a62f28686934f 0xcc24d5c6450d01 0x41446449ad842a) (w 0x1c443bd875c935f 0xcca4d8c27b086e 0x26d607c89b3863a 0x1a0a23cc47909a5)) (q (w 0x1acc38949b78726 0x1034269471384f6 0x26ee120834e9373 0x1a0a4dec32106a5) (w 0x199414549bf873e 0x266e07f899a9383 0xa2a36bc6b30dad 0x1f1c38f49c3853e))))) (q (q (q (q (w 0x224c48b801c8e3f 0x14b42f58686922f 0x206c2d38812938b 0x27260b4801c938f) (w 0x42c4e5c39f0665 0x273e11d834e939b 0x9d24e5c3191395 0x1ed24e8c1f303ea)) (q (w 0x274e39c87b58f6e 0x18b24eac7cd0f15 0x198c27e462d8bca 0x1c46388827a93af) (w 0x13523e5c9a50f95 0x724d2c6c10ece 0x4c4421c843109e 0x2142098c1370276))) (q (q (w 0x4c443c88fd130e 0x4ee32f83548263 0xcfa427c39907d5 0xb1c1f049878762) (w 0x13dc2a749d9859e 0x7040dc848513b7 0x277e333864c93bb 0x1d9c4f0c53509a5)) (q (w 0x74c3fe49e38d82 0x1aec3b784d293cb 0xec429a833f0e5a 0x1dae3db876a8d77) (w 0x27a626989e78f9e 0x1d9e360876709a5 0x1ca24f5c7b70e99 0xcfc394c7cf0f6e)))) (q (q (q (w 0x1c43eb49ed8d1e 0x1c343d786a893df 0xaac2fc49f18012 0xce24f9c56d0ae2) (w 0x15bc2b886790992 0xe7414549f5842a 0x1c063db870093ef 0xe2c4fb49f98f4e)) (q (w 0x10a43b3874893ef 0x27f6013825e93f7 0x13f24ffc3190669 0xa2a500c16d0a32) (w 0xf32501c38d0742 0x28160e081bb06ce 0x36a358c6b30d61 0xa9c14546b3863a))) (q (q (w 0x258419a83330792 0xc7c3264a078632 0x1dba505c6671413 0x283e3968a0d8f0e) (w 0x1a3a4d9c0f51365 0x284e1a98a118756 0x27b250ac31f0515 0x283c1a149ed8762)) (q (w 0x28663c38750942f 0x1afc36f4a1b8e0a 0xfa41ca89908dbf 0x1aa40044a1d87d6) (w 0xb1c1f146a98d56 0x5ac0de46ab859e 0x14d429d8850943f 0x277e25f89de9443)))))) (q (q (q (q (q (w 0x209a511c7130f41 0x28541a94a2580e6 0xcc250ac1f50492 0xda43264a278632) (w 0x7d41458a15063e 0x1afc3834a298492 0x1cbe35f872e8e0f 0x10ba515c23f0515)) (q (w 0x1cc516c49f0b6a 0x28c60b581a4945f 0x9ea35fc6bf0e49 0x86c513472593e2) (w 0x28ce24f842893e3 0x10b2386c70d04f5 0x1d6421b4a3580e6 0x28de1c1828a8eb3))) (q (q (w 0x28e61cd83890515 0x13f23d4c7ab0f51 0xbc0424a3b82da 0x28fe1538332947b) (w 0x69a3a7c7ab0e9d 0x7644164a41811e 0x15ba522c1e51487 0x45c1a24a478be2)) (q (w 0x1a9435180089493 0x1a960ec883e8d47 0x135a525c3bd1491 0x1eac3814a17942e) (w 0x1a2a526c6db0e07 0x13623b7c76f132a 0x5b422449958222 0x18141d68a22949f)))) (q (q (q (w 0x288e345868f0586 0x15c2528c65910a9 0x1c9c1a14a538812 0x5a40d146c18d82) (w 0x295e04a80be94ab 0x69c0d1808f1391 0x2fa4e4c4c9098a 0x4440e04a59861a)) (q (w 0x297629a88a294b7 0x297e25e83210c99 0x3dc530c16901b5 0x299625e832114c7) (w 0x12d2533c2ed1075 0x29a605d80c1012e 0x2f2535c1df107d 0x118425a4a6d80f6))) (q (q (w 0x1bf2537c0c10176 0x1c9e3938a718f9a 0x262a539c0810181 0x5b40d1498b877a) (w 0xdb41b5864c94eb 0xdb60478a6c86d7 0x2d21d2c3630749 0x44426b4a6d85a2)) (q (w 0x28de1c78a3694ef 0x29ca53cc2a7074d 0x12245274a738626 0xfd44c081c1037a) (w 0x27e64fc82609303 0x293e2a083b50d1d 0x16d453dc07304c1 0x6400a814c94fb))))) (q (q (q (q (w 0x10442a084d894ff 0xf9417e8a369503 0xa7c1984a8387d2 0x2a1615286810c8a) (w 0x302543c4a3085d 0x17f43454a898156 0x1f2e3e5861a9517 0x69a546c7b70f9d)) (q (w 0x50c48b4a8f812a 0xe4c4ab8a369523 0xe141ca828a9527 0x1d063e08740952b) (w 0x9fc18d82210661 0x15c02c8354952f 0x2a6e243860e9533 0x162254ec2a9034d))) (q (q (w 0x1edc3d34a9f8ac2 0x2a863d1861a8f6f 0x2a52551c5fd0af5 0x2a961f483eb0786) (w 0x1e32553c5fd0c31 0xc2c4c8478d951a 0x1e3a546c3e507d6 0x29c43c5478f8f56)) (q (w 0x29c620685908f17 0x2aa6494854110bd 0xcd4199836114f1 0x2aae07e833894f3) (w 0x1d32556c0570b21 0x10c430e874d8f6e 0xfa23dbc0710946 0x28dc4c88aaf858e)))) (q (q (q (w 0xc244c84ab1871e 0xb6a559c3e507d6 0x2ac44c882fd0156 0x2ac6559838f146e) (w 0xa2a55ac6450665 0xfac1df83c30616 0x9241a84ab787ca 0x2aee4b587b09573)) (q (w 0x14743414abd89aa 0xefc1454abf8d2e 0x2b0e0b5836e9583 0x68a4f3c9e709a9) (w 0x1541274ac582d6 0x1a02563c2cf0692 0x10444924ac98bca 0x2b362fe857c9597))) (q (q (w 0x16324e1c2c91385 0xc6c4e14acf809e 0x2b461f583330672 0x1d463c38751085d) (w 0xcc21efc3df1511 0xfec2184ad38c92 0x2b5e251843095ab 0x2256cc6490669)) (q (w 0x196c2c646b18d62 0x10c256dc5610b76 0xbfc51b4add80e2 0xf0c557835095bf) (w 0x16cc2d6893c955f 0x2b8e126835495c3 0xfac1f483c3146d 0x2b9e208858095cb))))))) (q (q (q (q (q (q (w 0x702574c98b10b9 0xd841e74aeb8156 0x2bb610e8334879f 0xd52577c2d306a1) (w 0x2bc618c8961059e 0x17f430d874d085d 0x197455c474d8946 0x2bd632e896095e7)) (q (w 0xf3e4b08af1079d 0x54251fca3f0669 0x136a57bc00d0016 0x1fd226dc7d3141a) (w 0x1cea57cc2ed05d6 0xb440e0473b8e7a 0xd3a57dc3cb069e 0x10442bf4afd858e))) (q (q (w 0x15044f38a4e95ff 0x2bc450383ce93cf 0x1a1a1e7c3190666 0x14405d4b018556) (w 0x26441f44b03809a 0xe5c1c3828a960b 0x2c262a08846960f 0xea613e82830751)) (q (w 0xfa2585c5610b0d 0xd3a57ec3c315fa 0x2b7c55b4b0d878a 0xc2c1f54adf95ca) (w 0x19042b94ae5871e 0x1a02588c67f161f 0xccc56886450b9e 0x236a568c39307ca)))) (q (q (q (w 0x542589c857024e 0x1a3a58ac319063a 0xaa41104b178a82 0x123c4bc4b19806a) (w 0x259e01b896692f3 0x2b1a536c05114d9 0x7cc58c4ac783ea 0x19a62ea86689633)) (q (w 0x108a308c5d10c21 0xfd4210442387ea 0x102e1f9840a8843 0x94a127c1f5049d) (w 0x7d4128425383ea 0x183e2e8860e84a3 0x17e22fbc5cf0bed 0x7cc11045f98b9e))) (q (q (w 0x87e0f9821e8443 0x892111c1f30445 0x7cc4e1422583e6 0x2a6e2e88a9a9387) (w 0x178a4b4c0fd12d1 0x7c411c45e38b96 0x8de0f882368473 0x105a200c3ef0801)) (q (w 0x1734302441787e2 0x82e0f7820a8c0b 0x2a0257fc59915fd 0xe745424a818232) (w 0x285632e8a14950b 0x11e2143c287152d 0xbbc3db44798a7e 0x28a632e8a288f6f))))) (q (q (q (q (w 0x2722503caf1140d 0x16743a649c987e6 0x1bbe0f786ee8e9b 0x22357c6af0011) (w 0x1ab400446a78d4e 0x1ab635a80288013 0x32a014c6bd0051 0x1b2406546b58d8e)) (q (w 0x1af6384827a8197 0x9ea363c70b04f5 0x1c5414e427b8e1e 0xb1638b82c4853b) (w 0x10da1afc73106bd 0x1d5c21b46c98eaa 0x1c2e3ad84368e13 0x10da387c75d086d))) (q (q (w 0x1d8422c44378ebe 0x11ee3b1847a88b3 0x11ea278c77309e1 0x1f1c356447b8f9a) (w 0x1ad63e386b48d5b 0xd7a14ec7c70539 0x1eac162435f8f8e 0x1b163c386c4858b)) (q (w 0x32a36ec7870db9 0x1e1c22c40cb8f0e 0x1b9639e86e488b3 0x1b42014c73d0051) (w 0x1efc37946d18f7e 0x1af63df86bc8de7 0x1a9a364c7bf0d91 0x1f0436346a78f82)))) (q (q (q (w 0x1c263e087088d8f 0x1bda378c7af0de1 0x1ebc3a146f78f5e 0x1c5e3d787468e2b) (w 0x9ea004c79d0011 0x1e74385427b8f3a 0x1b8e3bd86e28e17 0x1aba398c77b0ef1)) (q (w 0x1dec38746af8ef6 0x1bee39a86fa8e1f 0x1bb2367c7350d9d 0x243c00e46ed8e6a) (w 0x10fe21f801c8e6b 0x721fbc3f70039 0x21c400e43f387e6 0x1d0e486801c8e7b))) (q (q (w 0x721f6c3ed0039 0xfe400e43f587ea 0x10ee21d801c87f3 0x72222c4450039) (w 0x241400e47479142 0x1d5e473801c8eab 0x723adc91b0039 0x23f400e475d9226)) (q (w 0x1d86469801c8ebf 0x723b1c9090039 0x240400e4773901a 0x1dee45d801c8ef3) (w 0x723c3c7e90039 0x6c224401d905e 0x1e7643a84488037 0x1122008c0110891)))))) (q (q (q (q (q (w 0x222c3ce4017802e 0x1cd644587348893 0x1d0a39ec1ed0e79 0x21cc1f647439112) (w 0xfe60fc83f887db 0x1d523a3c8630e8d 0x21bc3ab47559102 0x1d6e44b875a8eaf)) (q (w 0x1d7a3aec88f0eb9 0x21ac3b0475f90f2 0x1d8e44287628ec3 0x1de23b9c8010ee5) (w 0x219c3bd477990fa 0x1e1e3ee87868ef7 0xd3a00ec8250039 0x16d43db479d942a))) (q (q (w 0x28fc01782208f57 0x6c48b47af866a 0x1ede4a98011002e 0x1efe09c812f07e5) (w 0x1f0609c812f122d 0x16323e3c3af1305 0x1f7612187cd8cba 0x1f543f4c72f0681)) (q (w 0x199418383a2901b 0x1794343867f0c6e 0xabc341482f8b82 0xc7419a48718bee) (w 0x230a444c21510eb 0x17f4461488b8822 0x84c19a48a19192 0x251a469c3191177)))) (q (q (q (w 0x19fa473c5970b4e 0x19444a0487190e2 0x2302480c64f11fb 0x242632889058ca6) (w 0x2b02486c5ab1181 0xfac1f282fd0612 0x244e1e183e8921f 0x243c583891b85fa)) (q (w 0x16442fd868c942b 0xb5405d4a978c82 0xe41984ac18592 0xa1e143831b1637) (w 0xf9454282c90516 0x69a58ecad107d6 0x10c258fc3391632 0xa944e04b21893e))) (q (q (w 0x1c924e0c6870d06 0x1862392c22b0462 0xe4c58e4b238bf6 0xe41558220963b) (w 0x1a0c32283310666 0xf4c3504b258d0e 0xc6c1438332964f 0xc2417e828a850f)) (q (w 0x2cae08986a89653 0x17f4596c22f0af9 0x2cc6299868e965f 0x17dc599c6450d09) (w 0x2c6404a8097066e 0x173430c4b35834e 0x7bc12e4b378b96 0x12fc5004b3983e2))))) (q (q (q (q (w 0x36a500c6630a96 0x5a418e84c10282 0x2ca43fb44c181ea 0x178a59dc89312a6) (w 0xd023cac70f0f2a 0xf141a94b3d8226 0x2cfe32f83190292 0x1a0a5a0c7030f71)) (q (w 0xac44b34b438cca 0x1a140d384cd166a 0xcda5a2c52b0216 0x14ac08581a71632) (w 0x14ac0858b34968f 0x78c32887ef106a 0x2cd612a861303b2 0x2d165a386451689))) (q (q (w 0x882004c0090d99 0x119c05146cd853e 0x2d2632888d8968f 0x102a5a5c65111d9) (w 0x191423283370076 0x42c3418687099a 0x15fa5a6c4b90a56 0x14ec3484b4f845e)) (q (w 0x19444814b51877a 0x2d56328891e96a7 0x12e40ec8b451079 0x1eda5abc2550c26) (w 0x249a5acc54d0a96 0x1d5a59acb3516ae 0x2d5e00880170036 0x2cd41c9839f1489)))) (q (q (q (w 0x2d6e1168342966b 0x2d7605380950175 0x2caa1dcc3b90d1d 0x3b40ae4b2b8236) (w 0x45c1de834096bf 0x2d8e1d583e696c3 0x133423380370815 0x2d9e08581a716cb)) (q (w 0x24fa5b4cb351201 0x2db64ae8b6b8caa 0x1eda59acb3516d2 0x51c48b4b698a2e) (w 0x52c5484b6f8282 0xae415d868c9523 0xaee25c8b448573 0xe4c15d86951699))) (q (q (w 0xbd435e87188577 0x2d161db833e85eb 0x1d6a5a6c3190665 0x3b25b8c14b0286) (w 0xe4441f40098012 0xe4c5a640ed8726 0x2dd636f87bc96e7 0xcda5bbc07304bd)) (q (w 0xe4c5134b7993ee 0x233c34a88de96f7 0x1a544724b7d91c6 0x1a0a5bfc9191222) (w 0x2e0e19b8b818c8a 0x17343454b858726 0x2e261d6868e970f 0x13325bacb750cc1)))))))) (q (q (q (q (q (q (q (w 0x1cc2174b8b8972 0x2e3e01d83f2971b 0xd625c8c4a10861 0x3e43aa4b938492) (w 0x6c00b8754972b 0xaec4804b978022 0x23b412a81d9106a 0x98a15dc65103ca)) (q (w 0x1982033c20700ce 0x25825ccc7030f72 0x4343ad4b9b8cbe 0x19845a08262973b) (w 0x29365268262973f 0x2a4a5d0ca190f75 0xd62549c393112e 0x42c2664ba3849a))) (q (q (w 0x7cc5c74ba58972 0x2e9e4e98660971f 0x2fa5abc8f316ad 0x153425581bb0336) (w 0x2ea60a380a7002e 0x2eae05684ab017d 0x2eb63ec852b0ff1 0x1c425d7c22706b1)) (q (w 0xce216fc2df05ca 0x16225d8c10b073e 0x1d7a5d9c6090492 0x248c00d8011002e) (w 0x2ede1e183e2976b 0x97a15dc2bb16a9 0x1f543474bb9844e 0x2ef64c289989777)))) (q (q (q (w 0xd025dfc6650d09 0x1cde39b8bc192e2 0x2f0e1c8852916cd 0x2f161c8810b1699) (w 0x2f1e33185150d05 0x97a3c5c78b04bd 0x1e2c2bf4bc9845e 0x2f2e18a83e68f17)) (q (w 0xa2a5e6c5fb0d15 0x19942c6858705a6 0x1a1c34185ed0c82 0x2f463948974979f) (w 0x2f0c5b44a4b9496 0x2da61c884b916ce 0x12ac21f808f017d 0x2f0c28b8ba9015a))) (q (q (w 0x224c25c8b6716d2 0xc54260839112a6 0x20f447b885d0fee 0x7640f281cf03c6) (w 0x2cd415d892712b2 0x2b425580bc8577 0x2d9e3328680966b 0x10b25b4c6090b1d)) (q (w 0x5c5c74ba987f6 0x2f4e008840a9787 0x25c45eac3b10681 0x14e4299875897af) (w 0x2f6e397833e97b3 0x2ac454182d7146d 0xbfc1454ab19566 0x7cc198430b8616))))) (q (q (q (q (w 0xc2c1f14bdd83ee 0x2f8620684e497bf 0x2f8e085810d0039 0x42c5f181471041) (w 0x2f9e1c8833897cb 0x1d725f4c301017d 0x2fae4a7801b002e 0xfd25f6c72f16c1)) (q (w 0x3e45f14bef81f2 0x161c169824e97c7 0x2c6c1994bf18b1a 0x2fce04b81a69637) (w 0xc045fac0ab017d 0x2ae61e58ab897ef 0x2fe60858a390665 0xcda5fdc0a70175))) (q (q (w 0xa1c5ef4bfd8996 0x2ffe240860e97bf 0xcda5c8c06f1721 0xebc1a04c018216) (w 0x119420543af822e 0x2cac11a83429807 0x8d6388870d0d5e 0x11d623a84730af5)) (q (w 0x30161f883ef0851 0x301e060802b017d 0x5fa604c23b06a1 0x1b0c3dd417f81a6) (w 0x303609482369817 0x2fc060802b0145 0x303e088834e8057 0x19fa608c69715a1)))) (q (q (q (w 0x179433f4c138d26 0x2c1c1858912982b 0x2b8a55bcab7070e 0x2c5c4224ae38cba) (w 0x305e23e8420962f 0x15d23a6c4110e99 0x1345674c198bae 0x229c2d388ae959f)) (q (w 0x306e123834e8b4f 0x155255bc695156d 0x16844544c1d8a62 0xec2b48220983f) (w 0x308e56c85709843 0x3096168865d04a1 0x1a12613c5f10d09 0x12ec2664c29854a))) (q (q (w 0x30b632988989857 0x30be2f4821b0add 0x15ba618c5b1115d 0x1ec0b04c338ac2) (w 0x15842b64c3581f6 0x2bbe16b8aee986f 0x30e609f81450e8d 0x30ee08680f90e8d)) (q (w 0x136261ec78d0af9 0x1541284c3f8822 0x310e113834e9883 0xe161c28b291439) (w 0xd4406680550e8d 0x47c26a4c4586a6 0x103c23c847a988f 0x2aca23cc96b0bfe)))))) (q (q (q (q (q (w 0x2ca41f04385870a 0x2ace037874c88f7 0x135a56bc06f15ad 0xefc4e14c4992d6) (w 0x313616382509897 0x10ba625cc4b144d 0x14743434c4f8e92 0xd3c02881c098a3)) (q (w 0x1e363c6868c98a7 0xd5262ac39b13e1 0x6d40d04c57828a 0x31660f8833e836b) (w 0x1f9a62dc11f09ad 0x124c259842b00de 0x193262ec3ef07e2 0xc745c74c5f8ac2))) (q (q (w 0x318626683390666 0x318e29a83b10d6d 0x136e527854109b5 0x316c3f4c7e90ee1) (w 0xb640e04c65823e 0x278e4f187b098cf 0x22e2634c64f1231 0x16c45194c6b8ca6)) (q (w 0x2864636c3ef07e2 0x16c43304c6f8f76 0x2d4a637cc6f18e3 0x2aec3304c738bca) (w 0x31d62d88abb98b6 0x1a4c63bc4b30abd 0x31ee637891098f3 0x1ada63ec2150671)))) (q (q (q (w 0x31fe1f889e10a6a 0x10aa640c4e911f5 0x2e842164c8380ba 0x6c00883ec990b) (w 0x193c28e8918990f 0xfc42db842c9913 0xe643434c8b87de 0x323e1cc8682991b)) (q (w 0x322c648cba10cc1 0x1332645c0730b6e 0x32566288c938ad6 0x325264bcc8b113d) (w 0x14ac3424c958a3a 0x1ec44b58c5a9933 0x31d61f88c749937 0xec42738c6511f5))) (q (q (w 0x22e2632c8d107e2 0x2040b04c9d8cb2 0x32863048630993f 0x1392651c48b0c1d) (w 0x17942b74ca5828e 0x1aee11786ba994f 0x1f9c48883130c69 0x124c250849f0bf6)) (q (w 0xfbc1f884290af6 0x32ae03c82769953 0x5f2656c41b09c9 0xf82657c66509f6) (w 0x1ec43304cb19322 0x31d663a89109967 0x32d60bc83630d05 0x31d265bc3910345))))) (q (q (q (q (w 0x139c1c988fb1352 0x246448188b90d2e 0x193c32886531912 0x23464688c6511ca) (w 0x234646884eb1015 0x321a632c6650615 0x17945b34c75802e 0x31d64858c7496cf)) (q (w 0x15c2643c2b10bf1 0x150c4eb4c898ac2 0x32e634b89b693af 0x2f5265dc3b107b5) (w 0x16545514cbd823e 0xbc4251861a8b2b 0x330615785f8997f 0x1ce2661c0f307d9))) (q (q (w 0x234448a473993d6 0x3316176861a91a3 0x30a661c1031985 0x325a663c4b1012e) (w 0x12043174cc98b82 0xc2c63a8cc90c6e 0x26a45b386630a4e 0x194448185e51592)) (q (w 0x332e48a890b10e6 0x2dfc665839318d5 0x239430989151232 0x23fc0f289150c9e) (w 0x164c3304b7f91a2 0x23fc5bf8c7a9997 0x24525bfc91511a2 0x13a44054c7b8ca2)))) (q (q (q (w 0x182c3174b7f96fe 0x278e4f18660999b 0x234447f83f10b26 0xfc44f14ccf922a) (w 0x245446888ff19a3 0x15bc10a8c6a99a7 0x168444f89070ac2 0x240c2f28cd30b6e)) (q (w 0x2444667891518f6 0x23fc5bf88fb18de 0x2454634891511a2 0x1e403f83ec91a3) (w 0xd3c18f89c296ff 0x90c13a827706aa 0x16842db8907113e 0x10b2667c8d11216))) (q (q (w 0xfbe1f783f11922 0x90c5bf832106a9 0x16842db8907113e 0x19744834b7f91a2) (w 0x334e18c8aec9923 0x194c45c8cd58206 0x4e409783ed11a2 0x157a66bc91511a2)) (q (w 0x320266cc5310926 0x2dfc6674c7f98fe 0x31fc27588fe96ff 0x335c485879d0756) (w 0x15b42b882ab11a2 0x25b46364c7f8ac2 0x13a447f88fb13c2 0x16ec48883f109d6))))))) (q (q (q (q (q (q (w 0x26a24b6c91518fe 0x197c1ac4c6d8d26 0x23fc4f188fa98ff 0xfc42d084eb09d2) (w 0x25b648a896d120e 0x25b64b68c7b1205 0xcd24f1c24306a9 0x32445bf4c7b820a)) (q (w 0x2dfe46885930b42 0x13a447f8cd111f5 0x4145b94c8189d6 0x320664089149923) (w 0x2dfe6408b7f1229 0x102448189ff1939 0x4bc3df8b8f1986 0x23444398b7f0272))) (q (q (w 0x25ac53b47bf92da 0x854078833492db 0x2a8e1f88aa296ff 0x31743498cc90c59) (w 0x14d455188ff1222 0x2864269857b0bf6 0x1ec43dd896b13aa 0x246448185a10cc2)) (q (w 0x202c1f8864f0ca2 0xd52316c8fb0f7e 0x5c41b74aa38632 0x1efc645880a82e3) (w 0x289c55c89f698bb 0x240c62e889f042a 0x21cc32786511232 0x194c45c83191216)))) (q (q (q (w 0x234431689070cba 0x213408c84da8c5b 0x202c1f888fb0c5a 0x199c52f44db8f7e) (w 0x100c5c7828b18ea 0x21cc2b7856d0422 0x31d2316c8d11216 0x17a42f3828b1416)) (q (w 0x106420f86090c5a 0x21cc2b08adb0b12 0x16fc25c865f1216 0x227c5a988d10486) (w 0x18b63df880b1916 0x32a43188c730d3d 0x124c32889031992 0x15ec60283130bf6))) (q (q (w 0x1bc4ea8a190fce 0x19841f787b10f76 0x227c31689070b42 0x23fc6378c8b1222) (w 0x202c1e983f109ce 0x27fa1f7c4db0f7e 0x85464b44db842a 0xfbc47288d116f6)) (q (w 0x31a463587bf1016 0xb3430743ef96a6 0x85418d83308c5b 0x1f9e17b899e8d3f) (w 0x280c30482fb0c5d 0xbec13b484d8d0e 0x19741a84873847e 0x23ee32e8a08913f))))) (q (q (q (q (w 0x240e1db83bb1361 0xa9c01dc03b043d 0xe7c41649118ada 0x28262b087dc933f) (w 0x282e0f381d30fb5 0x2efa4f2c1e513c9 0x1dca5a9c28b1406 0x206400880170036)) (q (w 0xa9415880be977f 0x12f407c86b2980b 0x144425f89d698d3 0x27dc613828a93af) (w 0x5f2635c3cb0792 0x16c44a34c6f86ce 0x47c1a04c738b42 0xa2a640c97118eb))) (q (q (w 0x19fc1578c8b86c2 0x445f54c978d06 0x31bc0dd4beb929e 0x83c1828272993b) (w 0x17cc2b94ca980fa 0x28262de8a089987 0x1bc40948b5b0415 0x82e388870d0d5e)) (q (w 0x1352378c53509a9 0x260c093872d141a 0x1cbc3ea897c9307 0x333e4c28a4e9993) (w 0x104457f80a509b1 0x1cf40808aec814b 0x334618c8139025e 0x220a604c3c31811)))) (q (q (q (w 0x2dda566c88d159a 0x2b3266bc1ef03e2 0x335c43085bd0b82 0x1ef4383859303e2) (w 0x22ea566c7b113aa 0x193c44848bb821a 0x3376328887e99b7 0x77c4364cdf842a)) (q (w 0xc644e68c911046 0x208e3ff8cdb112a 0x19844e6cacd19b9 0x208e2c988911046) (w 0x332c4e684eb0ffd 0x208e411887b1122 0x1cf243dc4db19b9 0x90407c89cd9176))) (q (q (w 0x9d2665c31906aa 0x21b2670c213005a 0x21041978c4b13ce 0x51443b827504ee) (w 0x338439e814b0096 0x44441188870692 0x1544e64349819a 0x332c066834906a2)) (q (w 0x337c13a43498632 0xd34670873d0096 0x22441a48823019a 0x27dc32788948693) (w 0xcc4448888703da 0xb24138434d8632 0x208c1a6823b069e 0x4644f343498692)))))) (q (q (q (q (q (w 0x224466f8348869b 0x33721a4c89110f6 0x92454f473d99a2 0x21065cc8cd69047) (w 0xd2443bc5b710c1 0x4140b0487b9122 0x1c1c12f805d139b 0x7c444886610f7a)) (q (w 0xd24430887b03de 0x1a2a0f7c8910e7a 0x21043ff473d8a6a 0xd24430889103de) (w 0x179461941ef90f6 0x168443f8883042a 0x261a1a4c5930b56 0x1e3c2be487b83e2))) (q (q (w 0x192c19a4a9f8e56 0x14842fb86809897 0x16c41a4888c8a43 0x332e4b88cb28693) (w 0x16c40f88cd1930e 0x1a5c448888d10da 0x335e0f788690d26 0x19841a4c34910ed)) (q (w 0x21ec4b887b110ef 0x33860f7886919bf 0x191442089ad10c1 0x194443f851d136e) (w 0xe4c27587ff19ae 0xd261a48ce110da 0xa2c3f3823f04e1 0x218444182150d3e)))) (q (q (q (w 0x17c444685b30b36 0xe4c44381ed0bca 0xd2444848418b26 0x220e10d8a468693) (w 0x2f7a4d6ccd110d9 0xe4c1f18ac90622 0x22425efc88703da 0x31941f14cd190ee)) (q (w 0xe4c44381ed17be 0x2f7c1d58c5897bf 0x1ef4397887b10da 0x21ee0f7886919a2) (w 0x31625efccdf10d9 0x1a041d588411996 0xcc43f3864507c6 0x221c0f682150d3e))) (q (q (w 0xe4c44881ef10d2 0xf8a0f6c89119ba 0x2ce4420c3ab05ba 0x1ef4397870718b2) (w 0x7b443088770b66 0x22340f788690726 0x21a45ef889110f6 0xf820f6c89103de)) (q (w 0x27d243bcb3905ba 0x2b4c08287ff159a 0x21dc430821518fa 0x1cbc3838c590756) (w 0x194443f86610f7a 0x7bc43483931122 0x17f461e47ff83da 0xd24350486192fa))))) (q (q (q (q (w 0xd263ff861303da 0x223434a89ad1121 0x7bc43481f10692 0x1ec4668434983da) (w 0x21a40f8898712e2 0x16c444841ef83de 0x7b60f68695111a 0xd240f681ef10d9)) (q (w 0x7be394868c83db 0x2d0412f41f18762 0x1ca611f8b688693 0x22523ffc3830d3d) (w 0x10820f6c1ed19b6 0x582434c589090e 0x21de09c886d80f2 0x224243dc8690fb9))) (q (q (w 0xac42fb487f8ca6 0x14d42aa488788da 0x224632184cc911b 0x208a44ac2f91511) (w 0xc7c56148238cba 0x27d608884d4935b 0x328a566c535069e 0x97a59cc587047e)) (q (w 0x18342c34b4180ba 0x12b431b4b698832 0xe644e24bdf8bd6 0x30f602e8430938b) (w 0x7b60f6887f10c9 0x321a3dfc7bf1015 0x1a544e2480b88da 0x21fe2cb857e90cb)))) (q (q (q (w 0x21ca4e2c65d1571 0x16fc39448738b7e 0x2ae60668be48e53 0x28523cac5cb0f29) (w 0x18e454b4a158d2e 0x11e629f8478952f 0x222426c5bf1099 0x163a043c0870016)) (q (w 0x2dfa044c58b0c76 0x125c23c458b863a 0x168c2d6893888f3 0x2dfe1068b7a8b1f) (w 0x1a1c5c186431925 0x6c5e14b838d06 0xe7c55a89be9787 0x307a4dfc52b0216))) (q (q (w 0x1cc4f74be58b6e 0x221e44381a693df 0x11943434c1f8d0e 0x104408a84d698b3) (w 0x1ebc03c83f698cb 0x321e0f9864b005e 0x1ec2651c4110af5 0x47c0ae47678ece)) (q (w 0x150455e866099a3 0x2e5e49d8b9699af 0x336e2f6839d0d0d 0x135a66ec11509a9) (w 0x4345f74cdf8822 0x3386091834297df 0x24fa671c90112b9 0xe4c67186551202))))))))) (q (q (q (q (q (q (q (q (w 0x3396327895299c7 0x338c19c4ce792ae 0x17044054ce98426 0x10245298573007a) (w 0xce456c839319d2 0x33a6082807f0426 0xfcc675c52f0999 0x1332676c43b088a)) (q (w 0x16ac49e4cef8816 0x33945494cf18b62 0x15413782f70fce 0xcd40fb864b19da) (w 0x57c671858b042a 0xe0c1c98ce9020a 0x21b46764ce38722 0xcd40fb864b10db))) (q (q (w 0x33a4082858b042a 0x33ce67183910726 0x7dc325831d10d9 0xe4c6748105066a) (w 0xe4c673486d8722 0x10f427a8cee99eb 0x13d625e8c6902f6 0x33b2677cce31399)) (q (w 0x321e0f98105190e 0x1a6a675c40b19d5 0x153c6334ced8726 0x11746768cf78c62) (w 0x117621c83e908d2 0x119422d8cf70d35 0x33ac21c845d099a 0x13d40b9899107d2)))) (q (q (q (w 0x1e464384bd18d2 0x28dc3f38cef04da 0x33cc43681f319ea 0xe4c1c1839119c6) (w 0x13a46748105071e 0x1d54328891688bb 0xc7463e8cab09eb 0x21b617b81050666)) (q (w 0xc7463e823d09e9 0x2ab2643c1050666 0x5841f0815105ae 0x21b413685c31962) (w 0x33a414282f7190e 0x2d345ee8c7d09d2 0xccc18e86490c7e 0x41422e8339041a))) (q (q (w 0x21b6328895284db 0x2f74136828b132e 0xce410683330636 0x24ea136c10508ba) (w 0x41422e8c7d10da 0x29cc315827690db 0x7443fb4a738102 0x2404643c85d155b)) (q (w 0xf844ec82d514e6 0x1a54188810518fa 0x32c4199831b0516 0x834136831110da) (w 0x11745ee81050672 0x9b622e826d0582 0x49c22ec54109a9 0x29ce328892a90db))))) (q (q (q (q (w 0x41463e8ce3926a 0x193c49b4ce984da 0x24d4674839319d7 0x193c49a426d84da) (w 0x33b6292868499d3 0x185c30d82930f29 0xec439b83da99df 0xb541568c8a8e6f)) (q (w 0x6f40dd81a10346 0x1f2e3e586909917 0x1172679c53d0d15 0x14fc4d8445d8232) (w 0x4267ac1ed0a7a 0x19fa67bc4af0952 0x133267cc8710be2 0x7b45114cfb8c8e))) (q (q (w 0x1c960f687249447 0x1a9a351c1ed0d45 0x7b435846a783da 0x1aa60f686a88d63) (w 0x1c42357c1ed0d5d 0x7b4389471183da 0x1c360f6870c8e27 0x1b1a35ec1ed0d79)) (q (w 0x7b413d46c783da 0x26c60f689b084f7 0xbd216fc1ed05bd 0x7b400442f583da) (w 0x2cae0f68b2a8013 0x240a11ac1ed0469 0x7b4105490383da 0x82e274892683db)))) (q (q (q (w 0x1f041aa4cfd903a 0x1abc37c823699ff 0x340e38587769a03 0x1622092c12509a9) (w 0x34162b082430b7a 0x186a683c49f0f95 0x14d43484d09893e 0x4400b87789a17)) (q (w 0x10da686c9310036 0x118c62c4d0f8d62 0x9dc017827088c7 0x3446322867e98b3) (w 0x344e15882af034d 0x224515c1f51455 0x36427c817c9a2b 0x1b243ba850881b3))) (q (q (w 0x2ca404880ba89f3 0xa941f3450980f6 0x103c2694775855e 0x1b4a68cc53f1a2f) (w 0xa0c1d146d38d4e 0x107c2c643a384fa 0x347632d82451a37 0x13324f1c65d13c5)) (q (w 0x19241b74d1f821a 0x194c4a9436f8c82 0x348e32789569a43 0x34962e785d50d01) (w 0x3412693c2270b21 0x13c2104d298cba 0x15462a8855e9a57 0x161a5cfc071173d)))))) (q (q (q (q (q (w 0x1642696c58900b2 0x17441268d2f9532 0x3f440c4d318ba6 0x329620f8ca49a67) (w 0x1cd269ac653118d 0x292269bc12f0272 0x26144be4a49845e 0x231c1c986809a73)) (q (w 0x1754327865312ae 0x177c4d84d3b8b9e 0x34f611782608bbf 0x34fe1a88c4106a5) (w 0xa144ab8a931a49 0x258462083509a4b 0x1ed43304c418632 0x10442144d418f4e))) (q (q (w 0x351620680889a87 0x16441ac840d1329 0x89c36049958cba 0x15bc01d856c9a8f) (w 0x352607d81608077 0x9826a5c12309a9 0x40439a4d4d80e2 0x3c40be4d4f81e2)) (q (w 0x147c2af40f181fa 0x24ec4cb856e9aa3 0x174c2e78289050a 0x265e5ed87bc9277) (w 0xd3a5edcd331071 0xc641a84d33826a 0x35564b5895e9aa7 0x1ef4397822f130d)))) (q (q (q (w 0x356608886f09aaf 0x2f6a6adc20304c5 0x18fc1984bdb83be 0x357e03982629abb) (w 0x303a6b0c1050665 0x355c3304c0f8756 0x13413482509ac7 0x359602c842284d3)) (q (w 0xca25edc1e517b5 0x10442ca4d6783f6 0x1d463a887909ad3 0x1cf43e7876b12bd) (w 0x127c446473d8a6a 0x176c2ec89b09ad7 0x10444f48a8a9adb 0x35be029842293d3))) (q (q (w 0x22b26b8c039043d 0x1d14200493b9276 0xb941314d738d62 0x4fc53142e58402) (w 0x21fa531c4bd0642 0x34d220ac231082a 0x173c2ea8ced073e 0xeb4346487f92a6)) (q (w 0x75c43f88389aeb 0x254c69188191262 0x254c34b8d3a90ff 0x35de03984309a77) (w 0x21fc4798d3b1a45 0x1aa243fc93112a6 0x326269dc70d045a 0x76447988390732))))) (q (q (q (q (w 0x35e62e785d503ca 0x21fa463cd21118d 0x193c4ab88191af2 0x474358481992a6) (w 0x1804386487f822a 0x35e602b84209a43 0x311a6bdc9851515 0x104c3544c4792d6)) (q (w 0xecc1d687109afb 0x36061e283e89aff 0x2062659c9d51965 0x1e405a4d8389d6) (w 0x110c1428c9f02c2 0x28140de80f11032 0xa241e68819088e 0x149464640b5850a))) (q (q (w 0x360c49840f18d2e 0x206445d8d369263 0xdc0d34d378632 0x16dc2d5893a9b07) (w 0x1ec249dc59312a6 0x272c6914bbd977a 0x23740ef8bdb1072 0x254c4988661177a)) (q (w 0x348e27f8d6a97b7 0x23cc67383930d0a 0x14d42e785d517b6 0x24c433087bb0d86) (w 0x1ebc0b045cf92a6 0x34c42dd8d4f0bab 0x10344a2865d0b0e 0x174409a89e112be)))) (q (q (q (w 0x25ac49885350ba6 0x24c22e8c3191032 0x174442c45d383a6 0x254c33087b10ba6) (w 0x1cd22e8c5cf129e 0x1fcc00f80a702d2 0x1a9c50281bd1072 0x18143cc81df03ce)) (q (w 0x1a4411489e108ee 0x4a40918859132e 0x2f5c43683b10222 0x174446e83cd1aae) (w 0x242c144828507a6 0x111c22185530a9e 0x26144b58535099e 0x254c49886610f62))) (q (q (w 0x3492142c8ad0b9e 0x23cc67289570d2a 0xa162e7894f050a 0x1984144cd550f61) (w 0xc644f1894508ef 0x24c429a82851a6e 0x2d442c45cf92a6 0x23745eb886d0222)) (q (w 0x154c2a783d30b9e 0x25ac26784470886 0x254c49886610f62 0x9b447940b5850a) (w 0x154c40c8285016a 0x2d64a98d351262 0x1aa2142c07f1a91 0xa6430e44438252))))))) (q (q (q (q (q (q (w 0x173e24f8554888f 0x20622e8c32114c1 0x2d605a892309d2 0x1ec42e9c96b0de1) (w 0x2d449d88c68e6b 0x17c08e815c816b 0x1e665d7825c80bf 0x1fce21b853d1711)) (q (w 0x20661cf8525163d 0x8e241cc393133d 0xade12f8263056e 0x2c9242cc06d04c5) (w 0x217a456c3930d2e 0x2532463c8e3161a 0x5ac0dc48dd8c2e 0x1a342bc834491e7))) (q (q (w 0xe0413d87328af3 0x270435583588703 0x1a5c34183e70c72 0x3f44e54733816a) (w 0xe4c34b83ea9217 0x24c61768b369247 0x23e4416890b119d 0x2516126858c9277)) (q (w 0x284a4a7ca1107c9 0x7d414549538c72 0xd4c1aa83bf0786 0x941314957816a) (w 0x1d402d40258042 0xddc194499f814e 0xa4c13149cb83fa 0x1cce5c08732940b)))) (q (q (q (w 0x1a3a509c3c507c9 0x17c42b94b37876e 0x2ebe053805a9703 0x2f6e4028b73100d) (w 0x1c32672c35d0d1d 0x8e2673c2e705c2 0x103c20884370df6 0x21bc5bc88f89a4b)) (q (w 0xce25bcc0b5116e 0x359c5884d319526 0x34d62f289a906e2 0x34de349869511d5) (w 0x35260fb81f506a1 0x10b2065c1230195 0x16026a7c41300c6 0x2dec45f4d67845e))) (q (q (w 0x361649b88d711d6 0x1d6a612c0511849 0x19042b64d878272 0x362e2dd856c9b13) (w 0x97a6c6c1230681 0x338435880270046 0x362e2b08d8a99c3 0x2304461898d1192)) (q (w 0xa2e05a828a9b1f 0x1e724c8c0b51321 0x2d4514479d816a 0x281e05a8a069453) (w 0x280a50ec0b51439 0x2d451c4a03816a 0x27ce05a89f29473 0x2a5251bc0b5146d))))) (q (q (q (q (w 0x2d44c04a95816a 0x2a9605a8aa49303 0x2b7a546c0b51519 0x2d44e14adf816a) (w 0x2c1605a8b049387 0x27da583c0b5160d 0x2d41e749f7816a 0x2a0e05a8a82879f)) (q (w 0x2c72008c0b50021 0x2d44874b1d816a 0x270605a89c0921f 0x5a594c0b51651) (w 0x2d400d4017816a 0x2f3e05a8bce8037 0x2fe25e9c0b517a5 0x2d45584bf9816a))) (q (q (w 0xc2e05a830a9563 0x11ea55bc0b5156d 0x2d41c2447b816a 0x285605a8a14870b) (w 0x325a635c0b518d5 0x2d43f34c97816a 0x213605a884c8fcf 0x33da5a9c0b516a5)) (q (w 0x2d46454cf7816a 0x32c605a8cb09917 0x34525e1c0b51785 0x2d42844d15816a) (w 0x2d605a8a2a8a13 0x28ae3df80c70da5 0x2b7a6c8c12d0eb5 0x310c12f4adf8d32)))) (q (q (q (w 0x364e008877a9887 0xd3c1a98c250381 0x309618c8135078a 0x235a6cac145069d) (w 0xbb430e4d97969a 0xe4c5ee8b1c9b33 0x4400d87609b37 0x367e2fe8cc49b3b)) (q (w 0x4400d80170ec5 0x8542e08c229b43 0x6c00b8d929847 0x8442f4856e9b27) (w 0x7dc0f983349b47 0x26443f383e09b4b 0x36a61c387e69b4f 0x36ae008801b0e8d))) (q (q (w 0x9e26d6c4550c2d 0x14826d7ccb10422 0x1f9c4e087ff0cca 0x248c16082f7150a) (w 0xefc3f342c18726 0x244a290c3eb07ca 0x14841c38b070fce 0x2c464e81c09227)) (q (w 0x23c01e49238266 0x2a162de8c88807b 0x32261b983770e21 0x1f623aac13f0ea9) (w 0x25c2fb4c9d83c2 0x36c60d38685012a 0x36ce00c800f0ec1 0x5a4145809b0ec1)))))) (q (q (q (q (q (w 0x36cc0d381a302d6 0x36d610a8a849b67 0x29fe0fa8a7f06a9 0x6c450182f90175) (w 0x36de04781a1034e 0x26ea6dcc0ab0175 0xc1c14549bb8272 0x280c6d9430785f6)) (q (w 0x5ac1454db390d6 0x69c0d180951b77 0x28244774dbd9406 0x370610a8a269b7f) (w 0x370e1e583c90515 0x36026e2c3990a41 0x8546d84d819b52 0xe7c19983390c8a))) (q (q (w 0x209c48588989b53 0x2bc02d4dc79136 0x344c342423d847a 0x6c00b801c9b93) (w 0xa9c3434dcb8022 0x373e0b48c8a9b9b 0x238a6e8c4930861 0xc844f14d879b0e)) (q (w 0x36ae00b8daa9ba7 0xa2a6cec0171b39 0xc644f143bf877e 0x280c562828a9bab) (w 0x278c32487dc958b 0x20245ed881e9baf 0x28432289a097b7 0x69c1998da9041a)))) (q (q (q (w 0x369a4b1c9630672 0xf8418181a302d6 0xb0634b82c09343 0x369e46b8b73126d) (w 0x36a60f98b7b112d 0x37660a2813f0ead 0x14826cac2411b29 0x17413745219b02)) (q (w 0x371634b8dc49b03 0x582290c6970a41 0x373a6edc0790266 0x90c1344dcf825a) (w 0x34cc1f081610476 0x2642134c3c5026a 0x37761f283eb0606 0xe5c1c387e71609))) (q (q (w 0xefe1e183be9bbf 0x18ba160cbdd0581 0x2324460898d0b82 0x378e32e8af09bc3) (w 0x379609f81450ef1 0x373a6f3c6010d19 0x370c6994dcf8032 0x289c1068dc29a67)) (q (w 0x37ae1e589ce9bd3 0x34126f4c9f71bd1 0x341632e8a091536 0x37b62a285491b25) (w 0x36ce11f82451b65 0x157a6f7c6210111 0xa2a6f8c693094e 0x186250fcdc3143e))))) (q (q (q (q (w 0x280c6e44df38c02 0x19241ac83cb1b86 0xf2c6334dc98c82 0x319e3ee85891536) (w 0x36226ebc5bf1bad 0x362660a85c10bca 0x219a6fac30b07cd 0x281a6fbc1f313fe)) (q (w 0x4fc48b4a07826a 0x21a42c64df9828a 0x37ee54d858890d3 0xf3a6fec88b09a5) (w 0x37fe18c8a3f12ae 0x302618c8c09146d 0x328a700cd2b04ed 0x291a701c76d0f1e))) (q (q (w 0x4cc48b4e058422 0x18242c44e07825a 0x12a425787b69c13 0x1ae635c8c5a9c17) (w 0x1eda706c1c910b9 0x15246f84e0f8a92 0x384e30586329c23 0x135270ac079122d)) (q (w 0x1fda631c53518c6 0x13448b4e1783c6 0x2d7603b8b5c9c33 0x386e23c840f189d) (w 0x15ba70ec6931829 0x2aaa70fc5e50b82 0x17c41454aab873e 0x388e523828a9c43)))) (q (q (q (w 0x389619885d71665 0x388a713c12713cd 0xb1c4fb869f15a6 0x20f234fc27504f2) (w 0x4b43b04e2383ae 0x3f451c83389c53 0x38b60ef88ec9c57 0x38be34685fb0b11)) (q (w 0x1a7e10a89d10d3d 0x340239ec5fd0e79 0x38c634680690c02 0xce418d820d0515) (w 0x38d651c8e338666 0x177a5aec30516b9 0x2c11245df8bba 0x144c291801a9c6f))) (q (q (w 0x38ee16e8ab29c73 0x38f64148399116d 0xfe271fcda910dd 0x1a7c70f807f00f2) (w 0x390610a858b0b82 0x337a721c5611c3d 0xc1c70047e98fd2 0x375c18f897b090e)) (q (w 0x1d724f1c24313c6 0xb8c6f94dd780f2 0x2c8e59185889be7 0x2226c8c1331b21) (w 0xb7430e4e018bf6 0xfec60c4e458926 0x391e0f087f69833 0x15c2724c4131a1d)))))))) (q (q (q (q (q (q (q (w 0x4cc7144e4b8c76 0x15f63c6857c9c53 0xfd23c6ce0312bd 0x5143ad4e039532) (w 0x6cc0d14e4d827e 0x313a4d0c9a11c9f 0x69a627c4111892 0xf2c1ac4e519016)) (q (w 0x395657488e09ca7 0x68272bc12f06a9 0x7d41384e5982da 0x10347004e5b83e6) (w 0x844182826e9c03 0x1a82699c0811a66 0x14d449a4e5d8c26 0x217272fc8f70d2e))) (q (q (w 0x124c2144e618a82 0x39965018c1e9cc7 0x3772733c4210b21 0x190470f4ddd9bbe) (w 0xbdc4e04ddf9c3a 0x39ae0e6885c9cd3 0x192418f8e090515 0x39b632e8dc306b2)) (q (w 0x198c25384ad1785 0x38746ef882f1b12 0xa5614a8380905f 0x36da6efc3bf07c5) (w 0x2044358e2901f6 0x4b409987569b6f 0x1ca45018bce9cdf 0xbc6178874c8e53)))) (q (q (q (w 0x2f3e0f98e1f111d 0x1082164c2c91381 0x128456e4e7180a6 0x39d63e98bcc9ce7) (w 0x339a73bc0cd06a9 0xade15b82630dee 0x243c1f483871651 0x29340ae4e79878a)) (q (w 0xd443558d3e949b 0x39ee54588ee9a7f 0x264273ec2a9017d 0x39fe34083e30bda) (w 0x2562740c0af0515 0x16322d4c93f0b52 0x2c1c1f34e8380aa 0x16b465388809d0b))) (q (q (w 0x164c0f981f910c6 0x169e57085a69d0f 0x2262570c98b11ad 0x22622d6c8c10b5a) (w 0x390a744c8c90b66 0x2d41384e43842a 0x1ffc10a8e050fce 0x32ac2104e8b8ac2)) (q (w 0x34542f2847d1026 0x2c1c30486350c5e 0xe5c05a83111cb6 0x1cf449a4cab870e) (w 0x3a366fd858c9cb7 0x1f124c4c5351311 0x3a3e0e081b90a8a 0xd0a4c4c11f1311))))) (q (q (q (q (w 0x2dfc1df4a9f953e 0x954743888e96ff 0x26446fa4e878b66 0x39a673483e69d23) (w 0x3a4e495852110a9 0x211a74ac3c51a91 0x166c49c4e978a42 0x2d9c1854e99927a)) (q (w 0x2d430685889d37 0x198c3328b570516 0xa2a74ec86f0c72 0x2ecc3438e9f8bda) (w 0x3a8634186410cca 0x1082544c3011511 0x38440448e6d028a 0x18ba751ca030492))) (q (q (w 0x3a9e7048ea5858e 0x3a924d6c9ad0515 0x75c4194ea585a6 0xec14f856e9d53) (w 0x198c28c86849d57 0x38061138e008a33 0x3a8a756c4110d75 0x3a8e50183a10c12)) (q (w 0x30ca757cdc30381 0x370c3ce4c338b76 0x8a43578c889d63 0x3ad63328e209d67) (w 0x1a142f88dc31359 0x17bc296867e935b 0x19fc320803a8a5b 0x3ae622887949d6f)))) (q (q (q (w 0x1a1a75dc45f10e1 0x3ad650186831d6a 0x394a75dcebb0cfd 0x9342104e538492) (w 0x3af630785890b0e 0x37362f88dcd148d 0x2a8275fc2a70ae5 0x2a8624b84790bfe)) (q (w 0x3ad250dca1b1641 0x2e4c5a94ec18a4a 0x2902761c65d1b86 0x197472940fb81f6) (w 0x394e03a89169483 0x2cc05782d91ccd 0x2d1e01b8b469d8b 0x38a2763c3191175))) (q (q (w 0x1a4c5ef4e29826a 0x24c62d9893097bf 0x2eca5e7c1f9179d 0x166c5534bb38cba) (w 0x34f62d18d3c9d93 0x363a369c7bf0da5 0x7dc53f4d8f8cd6 0x38d66d28e3494ff)) (q (w 0x1422719cbdd1c65 0x4c4914509801e 0x177e2e585de9247 0x3a2a6b6c5cb1ad9) (w 0x22047494e8b8b7a 0x3b161688ec49d27 0x254a1e7cda5079d 0xe7c4b149538c8a)))))) (q (q (q (q (q (w 0x3b2e34b8b1c92c7 0x278a70dc4971c35 0x190474e49e38b7e 0x34962098d249d3b) (w 0x288a6d9c2431b65 0x18ec6e44a23970e 0x1ca62df87289b93 0x15ac630800b1805)) (q (w 0x1914342864b099a 0x42c19c852b0666 0x16646514c03873e 0xb061c982c09d9b) (w 0x373a491c4411245 0x1a5c6ee40ef81de 0x34961f88d249b9f 0x26b26dbc1351b6d))) (q (q (w 0x7e46e449ad9406 0x3b3e0398cd09b93 0x161a768c1d71069 0x75c4154ed388fa) (w 0x47c4b98ece9dab 0x3b6675c861a9daf 0x3b6e2da85a5128d 0x3a7a76ec1d7104d)) (q (w 0x3a7e34186870cca 0x1dac4f04edf9406 0x85470f4ee18f9e 0x90c32e8c669dc7) (w 0x18e4322835898cf 0x383e2a28e0e9dcb 0x28244f184871af1 0x77c41e49e39a52)))) (q (q (q (w 0x287a773c90b1af3 0x2a7a50fcdc315d6 0x3ba611785fd0b3e 0x3bae0ef81e50ff5) (w 0xa1a776c1e51039 0x286c1314eef8716 0xc6409a85d49437 0x3bc6707855e8bab)) (q (w 0x1bf2779c4a90f6d 0x1ea43954ef5800a 0xba417187129def 0xba61d8869085c7) (w 0x108277cc9f71c65 0x259c0d34efb8c1a 0x229c2cb88a89dfb 0x168c496458f8b1e))) (q (q (w 0x16cc4994597914a 0x16ac4534eff914a 0x16dc6184f018b6e 0x3a1e74388629863) (w 0x27844cb8e010d21 0x1ec44c2896b0a6a 0x3822781c3b11c03 0x24446194f058c72)) (q (w 0xeac34849118ac2 0x22432485fb06b2 0x135420681110b1a 0x19744b5898513c2) (w 0x1143694f078a6a 0x14d478189e109aa 0x2132369c7b112d6 0x184c5e785e50a4a))))) (q (q (q (q (w 0x2d0c1454f098d26 0x168449c4b4393ee 0x34ac68a4f0b8b56 0x21ce141860910e6) (w 0x3a62786c5ab1101 0x190434148e791ce 0x3c3e16b8d049d33 0x232c788c659127d)) (q (w 0x298625e8a609e27 0x33d278ac6591279 0x4fc3bd4de79bce 0x10602082389e2f) (w 0x16ec2f2891118d9 0x10bc24d8de69e33 0xdcc1ea8ef509a2 0x28644e5832902ba))) (q (q (w 0x1c1438f89850dba 0x1cc13186ff0dfa 0x27121eac5b505da 0x4242668ac50c96) (w 0x224c7588df90812 0x15cc26481a689a3 0x13442f883a1012a 0x1fdc41e83d503f6)) (q (w 0x7340f081d710ba 0x24d428e8f1912b2 0x24544a8856103ca 0xf564588f1311c2) (w 0x232a37fc1e5117d 0x214a1eac81d07aa 0x7540e287ed1cf2 0x14ac646471f90fa)))) (q (q (q (w 0x379e3048634991b 0x154c73cc4cf09d9 0x3c6e1df879c9deb 0x270278ecf191e21) (w 0x24d278fc3e705fa 0x3c8644988f7142a 0x3bc42c8847d0f6d 0x17bc12482cd0cc6)) (q (w 0x3c475a83e70d06 0x1fdc0ea883d0732 0x224c42e83c51e42 0x24d434b851d0cba) (w 0x3c7a790c56111ee 0x20f41cc8eb50786 0x3c840e581c50fee 0x147447088931e22))) (q (q (w 0x3bd447b89350d2e 0xf561ea88cb103a 0x22da790c6531169 0x14ac4124f238ca6) (w 0x3c9e17f83e69e4b 0xd52794c07302b9 0x2322795c1f703ea 0x16dc3304f159e2a)) (q (w 0x3cbe22984009e5b 0xa2a798c6531191 0x194c4024f338492 0x3cde32983d49e6b) (w 0x3c5279ccf2d1859 0x17c424985a71b32 0x14c4514855f0bda 0x190c322895306aa))))))) (q (q (q (q (q (q (w 0x314474c86830bae 0x1ee43d487b1130a 0x2ea514c51d0cba 0x26b415285c9159e) (w 0xd5432286490d0a 0x4243bd824d014e 0x25451481a70d26 0x20a413e8a650742)) (q (w 0x75c28e8eb10fc2 0x22dc45f884703c2 0x44408c8f2b1e6e 0x19741ea8f391dea) (w 0x19747958eb09453 0x23c08481a69d63 0x1b7c5148f289e2b 0x30b41ea8f390f7a))) (q (q (w 0x28a61ea8f2107aa 0x152479bc0ad0381 0x70423f80c09e77 0x100c2b94f3d815a) (w 0x9247724f3f8bde 0x27061f386831382 0x3bd47a0c653117d 0x7d47724f4387aa)) (q (w 0x3a3a4e0c6831382 0x2c1c52086491d8a 0x211c1e289c10732 0x197426781110232) (w 0x270643386970a3a 0x1b7c61686531e52 0xf547a18f390f7a 0xb241f54a299452)))) (q (q (q (w 0x28a479042c987ca 0xf561ea8f3507aa 0x9c462c82ab0449 0x28a63b784d2844b) (w 0x316628a85270f6d 0x3ca649a81e511ed 0x16243ee8a411535 0x19743418e990c8a)) (q (w 0x12bc4384f438486 0x319c2af86410ac2 0x25c17c8bf49e8b 0x12bc0eb883d1406) (w 0x7843fb8f451c1e 0x11f42c84f459e86 0x16f47884bff97fe 0x3a8c4178f109e8f))) (q (q (w 0x224c32e84cf1d42 0x3d12417c8cb0a3a 0x21ea7a2c51d1126 0x388a43dc2430cba) (w 0x21c420284cd0212 0x21ec32086470ac2 0x20bc7a281451bf2 0x191e28e88f7099e)) (q (w 0x2ea417c49b0c2d 0x3d1c3234f4580fa 0x232c47b81cd10ba 0x4246e4887a8c8f) (w 0x3af27a4c2430016 0x3cec2ac8649112a 0x1dc6e18a1f06b2 0x29947a4891716ba))))) (q (q (q (q (w 0x147444982430cba 0x133c7118ebd8d26 0x2227a4c1e10fee 0x10e444a860f0842) (w 0x158434285f70aba 0x21ec654807d0c82 0x1fdc7a481451bf2 0x147412184cf03c2)) (q (w 0x34147884ca98d26 0x1fdc2678ebd0746 0x32a4465869303c2 0x280c7114ebd91ee) (w 0x37e403e855d112a 0x32a40f087f71d7a 0x2242654c8f71126 0x221c0d38685006e))) (q (q (w 0x32a275ec51d0212 0x191c73588cb1e8e 0xf5479488e111ee 0x20f40e2885c8c8f) (w 0x39e46e28dcf1953 0xf5432388e11126 0x14542938dca8c8f 0x1bfe32986fe9b8b)) (q (w 0x3d262b0821714a5 0x4fc328877b1182 0x1bfc3234f4b828a 0x325a37fc6471e46) (w 0x1f727a6c64103f2 0x34a27a7c3f907ea 0x3a8c4144f0f9e1e 0x19743498ea103ae)))) (q (q (q (w 0x1332751c51d10ce 0x26040dc8465032e 0x25ec68887dd05b2 0x370c52086490c96) (w 0x147412183a11406 0x1f760eb8828832f 0x14744338f43032e 0x26042ac8c669303)) (q (w 0x34ac0f087e1112a 0x15847518f4b1a0a 0x24246948a09090e 0x211a2acc653099e) (w 0x15663298559039a 0x3d344c0cdfb152d 0x260264bc3ab192e 0x12cc6f349818c82))) (q (q (w 0x37ee3498edf0626 0xf5432385591e45 0xdec38845598dfe 0x126c22c46ff86ea) (w 0x13c2751c5d907fa 0x17644174f438a7a 0x24222ecccf3086e 0x191c1ea85590b7a)) (q (w 0x20be74a8a7e8ab3 0x278253fc6971225 0x34a420685fb0ede 0x22fc29a89091412) (w 0x15644178a7f0ca6 0x191c1ea84cf0cba 0x14340b284f087ab 0x1b8c398870f19ea)))))) (q (q (q (q (q (w 0x37cc30e8c890936 0xdcc1ec86850bae 0x596335837106ee 0xdce32383d51e41) (w 0x2eba1bbc1451481 0x29c426943d580ee 0x3cd21ecc6910bf6 0xdce1b9881d06e6)) (q (w 0xd146c68e3119a1 0x1cbc36f89850826 0x31c43de87b11936 0x13c608f833b11a2) (w 0x7844148dfb0fc1 0x14742df886703ae 0x13c446481e5117e 0x15dc32988b70762))) (q (q (w 0x53a286c37304aa 0x28c0e0800d0016 0x225405d84af1bda 0xe641cb8b070156) (w 0x1a5c18788671e3e 0x1bc445f414f8a3a 0x1f8464083ab029e 0x21b402e806f108e)) (q (w 0x1ec436f896b19a2 0x47c19d84cf0f7a 0x53e1b986530a1a 0x18245e18b07178d) (w 0x1a541888de10c0e 0x23242b08e1f0806 0x194463889091b1e 0x156643385770cd6)))) (q (q (q (w 0x53e2868653029e 0x2f5a286c0f70ef5 0x3b3c44c4647823e 0x3ce43de86df0ca6) (w 0x29520a7c373029e 0x3dc48b46e381ee 0x22411f8245158a 0x10342b08e051e92)) (q (w 0x1a3426b893f0bf6 0x2174449851d0cb2 0x28343ea8f47107a 0x75c1d8872d0e5e) (w 0x47c0a78bd5039a 0x1cc60a788f706e6 0x3ca23b7c1e51269 0x311a398c14f0e62))) (q (q (w 0x3bcc061482f8a6a 0x264433182b10bea 0x1a5c78f8c510d06 0x9ca158c51d1126) (w 0x19640fd893f0b7a 0xe5c1c38329016a 0x1cbc5dd4a5586e2 0xeac42e8c750a82)) (q (w 0x224c34b8f1f0562 0x58c06542b18a3a 0x26440558d01037e 0x311c42e83430a62) (w 0x1c7439181c512e2 0x2c1c52a883d056a 0xc3c1588399072e 0x23442bb88930fee))))) (q (q (q (q (w 0x57402e82550676 0x184034806f023e 0x2172065c11f02ba 0x1b644b5886d1b9e) (w 0x6fa065c8930196 0x120423f82db1b76 0x39a404b8695096a 0x29c4c880bb0182)) (q (w 0xc3c48b824516ba 0xe642958f150dc6 0x73c41e87f710ba 0x57402e81d903c6) (w 0x32c49a8893023e 0xb6e41786d88563 0x1cc406589350562 0x53c4658373029e))) (q (q (w 0x1cb436e8ece8197 0x47c5ea82b19162 0x32c0a7837311ee 0x20f40ea8b3a8dbb) (w 0xb241f48399070e 0x1a5c1588c750756 0x3b3a158c8930a3a 0x22c4158893505b6)) (q (w 0x1b741b980cb029e 0xd0c02384d88197 0x194c40e40478252 0x32c158c805029f) (w 0x2f5460689868197 0x12dc67b840a85b7 0x16421b9c45b08fa 0x3b7c41546dd8c1a)))) (q (q (q (w 0x1c8e0fa8243047e 0x1cc631c86411c5d 0x18841398d2b0111 0x16fc2af8df10c52) (w 0x541838bde8c43 0x1334303842117a6 0x199433185890b1a 0x147431c86410c86)) (q (w 0x12042c846298b7e 0x116c1b980b517a6 0xdce60f855f0742 0x37c43108e370841) (w 0x116e2df855f1bde 0x190c33183730999 0x307c75d838d0c82 0x10821b9c51d0abe))) (q (q (w 0xe8c6824621802e 0x37e40cb43a39056 0x217444985bd1e92 0x15c633419791c2) (w 0x16f42b08a0910f6 0x29562d88616930f 0x18820cbc653032d 0x100c2c68589090e)) (q (w 0x199433184cd016a 0x16f42b086390c86 0x18d40a28c168c43 0xe8417d86091cda) (w 0x16fc75087291dbe 0x1ca629582430cba 0x265253fc6531269 0x28443208645179a)))))))))) (q (q (q (q (q (q (w 0x24fa4cac96b130a 0x18843414a118ca6 0x14742b08dcd0746 0x26e450443a38b7a) (w 0x18840cb86829777 0x16f428e85611b9a 0x39432c8a110746 0x65e26780cb01ba)) (q (w 0x324a5e1c51d0c41 0x2b3c00b82730976 0x341443d8487059a 0x158432e8a091a52) (w 0xd344674bc78b7a 0xe3405a8197178e 0x2f0c341867f0a5a 0x15842de8dcd0746))) (q (q (w 0x37426786591422 0x65e28e80cb01ca 0x36721c6c6531079 0x116c2a284490e52) (w 0x17ac34183a11c22 0x294428e86290cfe 0xd3447b43a3899e 0xe3478483a30ca6)) (q (w 0x37428e81970e46 0x65e53f80cb01ca 0x157a1d1c0e50719 0x2714732452d9d76) (w 0x196446c888110aa 0x14b628e852d0c8a 0x2174760827d09a1 0x14b432988e11126)))) (q (q (q (w 0x14c428e80dd0746 0x2f4c26643a38a82 0x25ea314c6430cc6 0x157c391cd110c4e) (w 0x3b7c1248609138a 0x194c470889310ba 0x14c42a083a3071a 0xe8e28e80cb01ca)) (q (w 0x3ce43d881551349 0x26920aac0e5107a 0xe8444d8eb10222 0x23644408ec28e53) (w 0x13342338659036a 0x190c32286290cea 0x152428e8c1f0742 0x2e2410282b688cf))) (q (q (w 0x237c46c811d02ae 0x6d475884d5119e 0x119c33f887108da 0x25ac2d385770e52) (w 0x307c1d08985170e 0x357a08ec0dd0a3a 0x215442582ed040a 0x14b408e884510b6)) (q (w 0x1c1c3d885a702aa 0x117406e8f390f7a 0x3c4479c87b112d6 0x5c00d83f2823b) (w 0x55e20484030892 0x9f4735851d09a1 0x238444988f71d82 0x4760aa811d0ca6))))) (q (q (q (q (w 0x2f4c00d83f70999 0x55622480170022 0x399a15bc2491dbd 0x3ac47088649028a) (w 0x92413e865d138a 0x3b7c73584678c12 0x194c470889311ee 0x4741c6851d099e)) (q (w 0x13b406580e50746 0x3c1a08ec4cf032e 0xbec11241978486 0x47677a811c844b) (w 0x1a0c08883a11d61 0xada1c6c995134a 0x16fc0cb42b783ea 0x10bc1fe8e48832f))) (q (q (w 0x102c44843a38862 0x69c04e8ced07fb 0x280c5628ebd110e 0xfc61f884d289a3) (w 0x133c7888557130d 0x194c47088f71cd6 0x1632296c11d0d42 0x19244bd81451df6)) (q (w 0x197412489c515f6 0x9340a2805a8c53 0xfcc043841d0162 0x133404d809502ae) (w 0x190c33181a70dc6 0x16e4d68a03158a 0x514266840907e5 0x271457d864b0642)))) (q (q (q (w 0x18a4268405b80b6 0x155c02dc05b0b92 0x3742678e6b010f 0x39441e88930a3a) (w 0x14b432988e111ee 0x2c6065811d0d42 0x474058869314fd 0x4762a984ec8163)) (q (w 0x3c7a058cef50161 0x69c6898967077e 0x1a0c32184cd0732 0xe642958c8d0a5b) (w 0x194c4708893107a 0x2c406580e501ba 0x1ca639f84008c53 0x2c4314869709d9))) (q (q (w 0x1f7445b40b1899e 0x261c1b946298162 0x192c52043738cba 0x119423684cd036a) (w 0x2eec4ca84d10cfe 0x25ac1b985311bda 0x133c1218c710f62 0x6d6464851d10ce)) (q (w 0x1c1c1c6822714f5 0xbb43de87b10a62 0x226479c8e8900b6 0x37426788c9036a) (w 0x211c45a88670196 0x147446588b7069a 0x3b7a02dc6290162 0x1474314805b08ce)))))) (q (q (q (q (w 0x211c45a8867099e 0x16e05888b7069a 0x2c402d8ef5117d 0x301c03b8f1680b7) (w 0xbe40558895143e 0x219c0f0855d0fc2 0x14744c384d104fa 0x133c2ab80dd10ce)) (q (w 0x75c414834d108e 0x14740eb8829010e 0x32c06e84cf0d42 0xd3442388b510ce) (w 0x21e02d80b1116e 0x16c04386931cf1 0x150474b88be80b7 0x1562043c8670a6a))) (q (q (w 0x14844238119157a 0x76445f808710ce 0x133425d8d92810f 0x1f841fd84a9095e) (w 0x157c24981d51aee 0x46628e86970a62 0x46608c89c109a9 0x76445f41b59132)) (q (w 0x1eec4b58a19036a 0x21c79c8e890f62 0x232c45a80cb01ba 0x3c2043c0b100b6) (w 0x14ac1cc86970a5a 0x6d6124899481e3 0x21c41480f109d9 0x219c06580dd099e)))) (q (q (q (w 0x21e02d80b1116a 0xdce34a88671225 0x3c42d681191051 0x219c06e851d1e32) (w 0x28643d8896b1132 0x3c61b98f390f76 0x14ac34182b71329 0x14d40ec88290732)) (q (w 0x3ce43d880f1117e 0x16c043869506e6 0x32c05888cb116a 0x198c25d8a3a80b7) (w 0x351462d40878a56 0x2fc04b87b70c1a 0x381456282f90156 0x224c78885610b7a))) (q (q (w 0x14c40438e0b0a56 0x1cb45068a4f10ba 0x20f45ea872f0faa 0x24d408f81e10fee) (w 0x7843fb8dbd047e 0x1cbc3ea8a4f10ba 0x20f4295811f17aa 0x1cb450684d51126)) (w 0x2834378811f17aa 0x194c47b8bd50e5a 0xb1823e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(2,27716730942),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,10920940892388331790341),(20,130868728892618215167950853),(21,62871669684270893469147278),(29,71335183677961894102401192),(30,59243416400319521383055493),(32,10847144912193109417993),(35,12618969113984703586311),(45,76473081297118850762326041),(47,10330568516986596392967),(51,89464348029139843910148101),(67,1139532766213562525),(68,1071984270166769830),(82,3800484194429417340950),(88,42041521078736465678543662966043279385),(90,1040433780048076967),(101,9335092931777203462164),(108,116010960257179),(118,869298644079050780),(119,8191345248066774179987),(125,8117414155484079988869),(142,14362542177),(146,1540282755445940231),(152,689133764974657566),(157,968374537145335958),(167,10200981528),(170,8412706209390170570900),(171,125908712800453),(178,1415548599151068712773271770442945173797597805848787940258792578711570),(184,75564874335441879278280851),(191,981886983952621719),(203,124830483246286120871010391),(218,124830852181167595464671319),(246,3456759802112935745219127549122165059881156612),(247,20871757886),(248,170981440626743),(261,10268639318),(271,810742502202318980),(272,1026915284316102788),(273,1026919682362613892),(274,596758736350681629164043575462),(282,421967749342159459622661945971799740268548),(283,10847144907794660253702),(284,10847144912193109417990),(286,59848285192545700758487175),(295,819750800968704134),(296,1035923583082487942),(297,1035927981531652230),(308,58337607596429223683891348),(310,1008912431551160473),(317,1806001728584532012),(322,761194658957279365),(323,1026924081684324520),(324,207264854818903),(325,102266259734690),(330,307041168638452088749129244700),(334,126034501461787381667758092),(344,12080840728),(348,25635987503),(349,8412530502476195242009),(350,170427993677839),(352,1139534413736353961),(354,128452426897000134244352014),(356,9445872497404247769250),(365,767611684168205085623946952744),(367,14905446628855839596585),(369,15089945617330784911409),(370,89464348029149190027550728),(372,1720435537103822903),(376,4169428079253095849992),(378,277330607695589446404865884176),(387,1085469776657326242),(389,1085473625552068770),(420,13909313428480787251208),(422,47833118138393),(423,104465886920854),(427,99517413433477),(431,1878035133500973082),(437,1108009767241474203),(438,7674552683927042113669),(439,1022421581635739802),(443,8523220018653901873287),(448,307041168638452088749129302044),(450,9445602249538486378641),(465,3657466509564609364549745593785629328673931268),(466,9298023808193998979227),(468,1135011022027219100),(471,1396151622303997977),(476,210013029621791),(479,869299743725289634),(487,9076662876011016405140),(490,59848063818106017361830023),(492,7748727293939270622022410609287230),(495,636364051456599911014633447560),(502,80273342496835),(503,991299),(504,188022797295683),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(510,9261292466677205860484),(512,1459221259950268420),(517,125358017388676),(522,108203325431501441642864647),(523,12027736550504854511622),(528,117661570228358),(529,126457663250566),(539,15053020595190753755202),(541,923326993851793540),(543,932334193106534532),(545,119989097627488584571437060),(546,986377388634980484),(547,111225344837124888237309997),(548,119860593524899),(556,129661279064764051601522700),(557,191585055290438824690051937197822895054649760182247590),(558,188022327074841),(561,1153060606586691772),(570,1612345848116158543),(571,544992736429457495),(572,227056735150159),(573,7121298999747663904913),(608,968373436358566035),(621,1031424932129874068),(632,2454451367321549030135030175965204),(634,125354124558468),(636,262472305979671133941301526556),(644,58337533764408135539343493),(646,6641535013599545688116),(652,1139540462795194525),(656,76472859994753809337565343),(680,633893310309017318452102807710),(684,931007382623961647768725823540),(700,115463853218432584549589014),(702,495453140528119846),(709,1031423831812808851),(711,1035953269896061033),(714,1612350795918647366),(715,8486511172590022500448),(723,1080989266169765993),(724,131956697137257),(743,1585329197751713884),(744,63475357754257671850197139),(745,227055661408278),(746,68915524041608742856499348),(748,555404300915976843947222945646310935085122),(751,309519165997544756919495245870),(753,13429788191944442740780),(763,1080994217999302828),(764,1135039063399170220),(770,13503521126143398363182),(775,131957436039342),(776,131407076245678),(784,5132071145447509560596825059434644),(790,131957436039345),(803,1860034479222349849),(820,138555311210682),(847,9335097462316812542088),(849,1751936540138848260),(850,1134992876326625305),(851,1769950938648330244),(852,1787965337157812228),(853,1153027620096827559),(854,126033025614159698469126149),(855,1823994134176776196),(856,1842008532686258180),(857,7748447747163028619411),(858,1878015339741216787),(859,23019110462),(860,31435871731111196889497625),(861,31133418915278655752429609),(862,1751958533056086060),(863,3547445),(864,227052842434582),(865,3514721),(866,3514641),(867,1769972931565568044),(868,14352044320389790793794),(870,1026918033095172228),(871,3350805),(872,3186967),(873,62644575392349825509127824534417850372),(875,3350807),(878,74357461319989076585472166),(879,3547417),(881,990895282786115731),(882,3547421),(886,3350817),(887,421967749281312230811706925688909971111940),(888,188022998622230),(889,3186983),(891,3252519),(893,3350823),(895,14905446628856040898589),(896,3449129),(897,3481897),(899,3547433),(900,14499618272979467206722),(901,14794766178158820032578),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(905,1842030525603495980),(906,3252549),(907,3252551),(911,633901772937215966405370028057),(913,5192923329041268353362563037552806),(914,2150190453584585897409895756611588),(915,2548009),(916,1747451636101980164),(919,3547447),(920,14094443003379419758654),(921,42540427871886547525338012640223707286),(922,207264452108310),(923,292766964819296278),(924,2695489),(925,3547457),(926,62129319977047),(928,3219781),(929,80273342496875),(931,756685010740740136),(934,4169428079251954999304),(935,3481929),(936,1616849446199934984),(938,68915523942520203527618660),(939,864771401797632064),(940,14610298737421724516418),(941,1134987379439861884),(942,1080944183911415920),(943,963850593599782998),(944,819735405523927094),(945,1035908187637710950),(947,207264250781766),(949,3449175),(951,123153355907097),(953,684627416702812184),(954,1153051809688305837),(956,1008886589873487968),(957,810728206269186100),(962,968378385771675798),(963,657604719426961424),(965,31435871654534059164729352),(966,495453140528382039),(967,3481959),(970,307042076661112988414421516332),(972,49186425787276915460773513363131277348),(974,1040435979809554582),(978,3121521),(980,3481969),(981,508966136084504593),(983,8412530547011919970441),(986,3449209),(987,119860593524856),(991,548888),(992,824242854582845560),(994,981885336094474395),(995,1396163717603188767),(997,34156213156235533949059120),(998,8560329705973257527462),(1011,869296994543542434),(1012,463918594536169494),(1017,8276168936519639868079556853768251),(1023,1031430430090764457),(1029,138554573168781),(1030,210560637919254),(1036,76472970819332340091953300),(1041,8781695141208258961583),(1047,1860039978256883737),(1052,1139514621720789020),(1056,1153027620095909937),(1057,711649014467035166),(1062,5192923329041194566386265514852509),(1063,1153060605781213341),(1068,89464347790445215033270289),(1072,508963939410231334),(1074,1139543210634780829),(1076,74357498236005668575559814),(1078,188022327271455),(1081,596757225156450586629024088233),(1082,99516809379987),(1083,824251650810216583),(1085,70126220951341721758015622),(1087,15089828501747556081668),(1089,9335097462319832539309),(1091,72544293960510362747117716),(1092,1031423831812767891),(1093,1035926876180766772),(1094,1585320401323090000),(1096,138003474841748),(1098,7674633757517367353480),(1103,1040435979809603750),(1104,1080990366486618164),(1110,76472970819353782246613160),(1117,99517749076101),(1123,76169447826614099730939934),(1128,1491011),(1129,824258248953725061),(1134,111230030337156604477898832),(1139,1080990369707925609),(1145,7010605008561659625614),(1149,9224412492627606724791),(1150,138553766936697),(1152,16913301625),(1153,262470492037476332793527459884),(1154,125356406153316),(1156,15302295673),(1157,1139511323186667673),(1158,1026919679208005684),(1159,9445602263833748193425),(1160,596758434119240263244606505128),(1161,9445872482560169549986),(1163,80273342496888),(1165,1153027619761283217),(1169,8191286701271551254663),(1176,13577348635934729969705),(1181,58035117751975800247599132),(1186,74357498236005667501957255),(1191,1720515808097435742),(1193,1720513058646966366),(1195,9076667379610442629270),(1199,188023401332823),(1200,1107989974220185750),(1201,76473413518672111051448468),(1202,210013029589023),(1203,108313439240333),(1204,869294245831483545),(1205,3383639),(1206,227059285286982),(1207,3800452665381587591190),(1208,3383607),(1209,154485544902678),(1210,210013230915615),(1211,170427993677865),(1212,131401304367238),(1213,1071984270166614182),(1214,210014305050686),(1215,66498963570875804693971084),(1216,7748501988852452751263043002089534),(1217,423386197889835039),(1218,3383679),(1220,436896996771946521),(1221,5838921759),(1222,8744567407048492089396),(1223,1153060609405583580),(1224,869299742987010207),(1225,3137913),(1227,207262103035942),(1228,210013029670967),(1229,84122639171612),(1230,135802303979668),(1231,59847953106113079178043527),(1232,4462608014484280901109552730267796),(1233,756688860037414952),(1234,227055460081686),(1235,84122639728692),(1236,9445872508951536042172),(1237,1153060608666992819),(1239,1080948033208582196),(1240,262470492037476332793191841836),(1241,103366241001619),(1242,12617949331),(1243,9445872513898734166197),(1244,188029843783767),(1245,855784545856987271),(1246,1107989974219931795),(1247,140754468380829),(1249,105015844151461),(1250,1040432131183337631),(1251,8855464059666629992472),(1252,59546533321462762991394950),(1253,11363487112520941248532),(1254,99516071198856),(1255,855784546259771542),(1256,127554691555464),(1257,3088705),(1258,3383655),(1259,1139534415481462938),(1260,106115489980583),(1261,1008928926440472731),(1262,67707742001203571594543246),(1263,9076816018191838306482),(1264,188022998622278),(1265,72846304058985436283216034),(1266,86871619936321),(1267,47833118138390),(1268,62129319952471),(1269,3449161),(1270,51681409032230),(1271,83572547723273),(1272,1031427681043259565),(1273,76171182117838041390874820),(1274,188026622558295),(1275,1139514621721690274),(1276,13614165527149926465544),(1277,3837346153530684653636),(1278,89464347885020807342129157),(1279,100617461989524),(1280,1139531116677685405),(1281,1139514621251829917),(1282,89464532510089730620424200),(1283,74355690229871275607793812),(1284,1040457421293019305),(1285,86871083065409),(1286,3514711),(1287,2810167),(1289,1153027620096893087),(1290,9335065917328345809041),(1291,391851654179504150),(1292,3514697),(1293,279805884528780543951089467400),(1294,9445602257235269116061),(1295,549700692145365843257385468049),(1296,117658348167263),(1297,115456548303288441397321772),(1298,756690501184462857),(1299,103366375415972),(1300,60479448473670),(1301,16321605477540953281576964),(1302,12101573072442370629640),(1303,12101573072442370629657),(1304,8117414171977157157004),(1305,12101573076292473503812),(1306,12101532525202183102489),(1307,869298644079460514),(1308,851279847053607069),(1309,75566055071195379098968221),(1310,756695457309204614),(1311,99517749108884),(1312,8523220018653901873302),(1313,864776896872185881),(1314,105563586043929),(1315,9335097462319832473764),(1316,93695551328666361425813529),(1317,436879402975092761),(1318,257506036793989630105254789128),(1319,210012559908895),(1321,1044961022799282309),(1322,13577348635934931648592),(1323,7674638263315883761806),(1324,8892267487367984693388),(1325,999903581552361495),(1326,963862685744357416),(1327,1126035161940942995),(1328,6567757048903082606739),(1329,100615985537171),(1330,824246153520529555),(1331,8855139752659871146012),(1332,594278926303732229409510375560),(1333,1134992876326625345),(1334,113260906021007),(1335,72543814246061062355009672),(1336,9076870067985174544455),(1337,125359358943328),(1338,8117553784115361456276),(1339,188026622500934),(1340,76169411045732989051043988),(1341,10920940892388331929625),(1342,10920981424784978264089),(1343,15033172021),(1344,1540287703248265241),(1345,9445602264933125603473),(1346,1040457421158686884),(1347,12101573076290661130248),(1348,8892267488468435869832),(1349,210014305050718),(1350,9445818439364976591007),(1351,8117414164280441471121),(1352,968374535333118072),(1353,869298644079460476),(1354,869298643609600157),(1355,14094443002827449352254),(1356,1107994922022486151),(1357,131957435981998),(1358,8117414164280978415764),(1359,4058752127205888016406),(1360,508963938336628784),(1361,1107986125795147926),(1362,9445602261084499361949),(1363,13577312604388730921008),(1364,1135024764445753439),(1365,1139510222534189209),(1366,79172891058207),(1367,9445840957362778030255),(1368,9445602259984048185489),(1369,4169428079251955064849),(1370,138001327235220),(1371,1139543209829392546),(1372,7932915186250788618268),(1373,4464580488032411901977),(1375,1139548159779283132),(1376,860283745827127432),(1377,75564874335441879278280861),(1378,626464157218722869561510830228),(1379,105014636109975),(1380,9445872513900143747260),(1381,1080981565830127687),(1382,12618428730962988507223),(1383,9076843046387410083975),(1384,9445872482560035274900),(1385,124807187701924),(1386,1477288986652835848),(1387,12101573076290526978065),(1388,124806717800596),(1389,8892371100950437871782),(1390,12101532530699741241361),(1391,8892344059559316725922),(1392,1008906378532282399),(1393,1040432131183132807),(1394,1153054008711487661),(1395,13208364209916567281702),(1396,86869472370743),(1397,8191210148874180280465),(1398,1031423832416747653),(1399,1108016912255041711),(1400,1107986125795221654),(1401,1040435979809603759),(1402,1040435979809628310),(1403,963870386419851397),(1404,1080943079768596521),(1405,999899734335545494),(1406,1153027619761283222),(1407,1612345298226176038),(1408,9445872497403912102053),(1409,792725353370058887),(1410,9445602257235940229279),(1411,1139516821281816738),(1412,810734800721338420),(1413,9076870068535266418886),(1414,869295344537821334),(1415,1130533264211607716),(1416,77380587570812985120686244),(1417,8486322015906839584791),(1418,7896021713497137275014),(1419,14094069163918753251368),(1420,125355601207437),(1421,103366241173637),(1422,77380587534764394274947234),(1423,68916889132202542184505492),(1424,12101573076292473487368),(1425,61149477853342630497674589169261543472),(1426,77380587534779238151790760),(1427,141303352131649),(1428,869296994543485073),(1429,14647012062339038109700),(1430,13208364209916567019561),(1431,13208377720715449131049),(1432,210013231210558),(1433,1139540462862303411),(1434,8892262976071775912072),(1435,210013029621815),(1436,4990067043843388858169645962961063),(1437,869296994543140880),(1438,1396149973036507155),(1439,968380035039142047),(1440,10921089541962360733732),(1441,77380587498728999716487330),(1442,170428262178854),(1443,108313439338637),(1444,125356540370998),(1445,125357211459648),(1446,103366375415956),(1447,13208337187766832390185),(1448,1720435537305067551),(1449,76473265944715673285705885),(1450,125358687854678),(1451,981897982156210240),(1452,1004420928095117432),(1453,1396146123806261255),(1454,6383334645262242160775),(1455,5679758047641222033877368202919940),(1456,170427993546777),(1457,1153027620096835647),(1458,1026941675413602445),(1459,9445872508951535780027),(1460,74357498236005668643004591),(1461,15301845112),(1462,16913301624),(1463,968361341193584760),(1464,9298127387684947132540),(1465,1139516820879220884),(1466,18858582120),(1467,10920940888539839889433),(1468,475422778704764485921533329460),(1469,1139516820879220900),(1470,9482446177196128600118),(1471,76471679394125893476884642),(1472,9335083949869669654692),(1473,77380587539282837779161236),(1474,77380587498735597255950484),(1475,25636462686),(1476,210013029670971),(1477,120960709066900),(1478,12101532530699875459097),(1479,108312969494662),(1480,12101532540045589946385),(1481,74357461157846294518423702),(1482,8412530531066719535204),(1483,1026940575633997924),(1484,19932323944),(1485,968378385771700374),(1486,9297974246605583335548),(1487,4464580466589988847633),(1488,3088713),(1489,74357461157846294518218887),(1490,990910128676315293),(1491,21542936680),(1492,1477288986652753928),(1493,8892262985418564313228),(1494,995374690807808016),(1495,59847953106111429574983815),(1496,139100368961693),(1497,8892375605650314944687),(1498,981902380337037398),(1499,9445602263833748308143),(1500,10921224649951181832200),(1501,103371681004237779574177879),(1502,207264250601527),(1503,981897982155882520),(1504,227053312335894),(1505,5132071145447509583114823196287124),(1506,106115154485405),(1508,89464348038150891455676424),(1509,9445818439365111021713),(1511,1139536611148849264),(1512,170980568129567),(1514,170428664832022),(1515,227053513662486),(1516,14610298741271156064322),(1517,45944641940083268456448024),(1518,12617949347),(1519,9335137996365679403184),(1520,9076798001593969721415),(1521,99515802632220),(1522,126455112474729),(1523,869294244891959444),(1524,8892267488467496321164),(1525,1080983771162443888),(1526,238047958655001),(1527,896315842521899142),(1528,609136625549358428175966994566),(1529,8117490733720443977873),(1530,7674638264415529607308),(1531,8892267488468435869836),(1532,815249400767201437),(1533,6493970066010503446663),(1534,8154348193072454975652),(1535,609139043400997663483308130470),(1536,846776247694688413),(1537,16980025501),(1538,1067467472507117710),(1539,936845489248256133),(1540,74356059200793093166407842),(1541,3088737),(1543,100616454529047),(1544,9335065917328211591316),(1545,9335178533710866424028),(1546,9445872513900143747292),(1548,1044961018638082117),(1549,855784546259615879),(1550,1585389670891225168),(1551,633901773527669423098173825172),(1552,1049447026616762533),(1553,8892362075606959333524),(1554,67102504256082619969822873),(1555,9335178527112722612397),(1556,9335178522162772713645),(1557,120960977502356),(1558,98967321780264),(1559,8892375604550803300525),(1560,131952670613609),(1561,1085497268072390820),(1562,707149264204210309),(1563,1062977070912282820),(1564,6752265023136403062824),(1565,815243901531111464),(1566,1477256001304002628),(1567,1540287703718486038),(1568,74357424264358147300638888),(1569,732917933985560745725237952520),(1570,609123930057148854216512536616),(1571,1860038328989442073),(1572,227054990180374),(1573,116010624778388),(1574,1035925232349929606),(1575,3837386685927330594824),(1576,1153060608667295932),(1577,8191210153272226791559),(1578,1031424932129906845),(1579,9076622340864584441991),(1580,139103053660280),(1581,1540278906014588953),(1582,8120721449),(1583,9224480049372071608498),(1584,8117513251720191443078),(1585,436896996973273110),(1586,1540287703248216083),(1588,99516138307731),(1589,5132068668962635908014202881851551),(1590,9335137994716412084412),(1591,981889732597473426),(1592,25233924209),(1593,131956831363177),(1595,9445818456959444811921),(1596,9335137992517187502225),(1597,99517749035161),(1598,1031427680908943508),(1599,7932955736241568268438),(1600,1860034479021023257),(1601,1477255999693307972),(1602,1697914238821498888),(1603,86871083253857),(1605,549711874340248885204465402004),(1606,1153060608667033757),(1607,9445872513898734166173),(1608,1139516820879220889),(1609,8744788136213368578196),(1610,633901773121827537180123504788),(1611,4259790824104901494761716555087875914058743970),(1612,1139548160517439645),(1613,1697904892972556313),(1614,702640711069302809),(1615,761192459732680849),(1616,72846488539946319787458735),(1617,1612349146718330967),(1618,74357461301979076927676551),(1619,9335137996365948010660),(1620,86871888560153),(1621,348491185451042873032619328034278568919064),(1622,74357129229057803783684231),(1623,1139548704904274066),(1624,7121289985950399873183),(1625,24093073512),(1626,633901773896568241688337932434),(1627,8117436686676624883860),(1628,9335178524913699397813),(1629,1441187618913443888),(1630,1396163717603188761),(1631,13577312605488242237457),(1632,1135039063399170237),(1633,8449626711987856973988),(1634,111225344864159681416273961),(1635,8892253978219175354504),(1636,170981642264638),(1637,20871848040),(1638,77380144848956864486310063),(1639,227054990139423),(1640,10330568524683177787400),(1641,1031424932129702021),(1642,1031424932129742981),(1643,544992735355199510),(1644,1153045214429700177),(1645,9445872508950931742893),(1646,1540282755445891091),(1647,188023401275414),(1648,556753465871342752221904209435695251767302),(1649,15302656096),(1650,210013029638203),(1651,14610330271413866733609),(1652,15033409632),(1653,138553498476640),(1655,500916249433740747871160036878566971506754),(1656,131956697145449),(1657,210014103625815),(1658,262472003526792244406432153644),(1660,77380587633869427217891501),(1661,124809335308436),(1662,8053768216),(1663,74355690216362675346112632),(1665,12876304794493026664514),(1667,34156213156237184156024880),(1668,13577312605488242499632),(1669,1720435537305329726),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,1153060608667254963),(1673,1067474069576982676),(1674,71939646596761015184359593),(1675,188022797295695),(1676,22951944271),(1677,74357498236005668642668679),(1678,8560329705974398263431),(1679,990907379897245829),(1680,14610330274165867102252),(1681,1585388572453380183),(1682,262470492369517728868474404903),(1683,9076870067985174806567),(1684,1071983720276615337),(1686,9076870068535266394247),(1687,609138438938087841873123393671),(1688,7121258459652959666300),(1689,567031852584698718711627063441),(1690,6247616059698279057990599152410644),(1691,1157564208629153856),(1692,227056735281214),(1693,17613609726801645310645872814238875652),(1694,89464975227449398050234376),(1695,5192905994554511962466671706652840),(1696,24764162152),(1697,12101532543345400348740),(1699,227060358766614),(1700,135252682399907),(1701,1540282755446136851),(1702,10920940892388331929617),(1703,12101532534548031938567),(1704,1153045214564843677),(1705,1107989974220185766),(1706,227056064118871),(1707,1697913688730034217),(1708,188026622582871),(1709,89464347812967061796225029),(1710,135802303979684),(1711,10920940892388331913241),(1712,103366241173657),(1713,4464580496828169379881),(1714,126457663250599),(1715,108202919607636518030991401),(1716,1612350795918647383),(1717,1585329197751697495),(1718,279807395833728110513388732462),(1719,126457663250575),(1720,810742502202318997),(1721,30225949706249592599789572),(1722,210014103412795),(1723,12101532530699741241369),(1724,85769960824897),(1725,227056735281246),(1726,14647106646730057334788),(1727,1819512527936544812),(1728,792726454291169289),(1729,8117454704923425013893),(1730,67705896988974545163960372),(1731,76167972019532010070442038),(1732,77380587593330983257538729),(1733,1085497268072390852),(1734,1396163717401862163),(1735,76471790025011701868167220),(1736,9297875169613139968124),(1737,981897982156111924),(1738,855784545857036423),(1739,8264988121267559989302),(1740,111225344855152482161532969),(1741,9445872501802294223016),(1742,981897982156128310),(1743,111225344837137533896237097),(1744,1035947774888738918),(1745,8892375604550803234985),(1746,12148039828),(1747,67706967156864590407270454),(1748,869295345544487036),(1749,981897982156013608),(1750,111225344864159681416372293),(1751,4706086062922787807425692590923912),(1752,5132068672287477190466748827205777),(1753,5132021624519178293435735890624566),(1754,1040457421158785193),(1755,5131994374424140835062396730089526),(1756,6494042131301458346120),(1757,6420241645857945133211),(1758,626464157218677831915835392145),(1759,69218308948382454345678912),(1760,1031427681043259561),(1761,860288145685758111),(1762,1139532215585308700),(1763,76470756885714495001133084),(1764,5132011720999380514724000937722004),(1765,981897982155915292),(1767,9335065917327406284959),(1768,1477295583722504200),(1769,1040432130579153043),(1770,1040432131384615062),(1771,72541784865505680842326128),(1772,7084373970457585549376),(1773,761195758468890759),(1774,9445872482559229968543),(1775,77378373745326066140283042),(1777,1040432131384664214),(1778,8264965591174996852832),(1779,77380144830941916288123055),(1780,626455392838612595821153370271),(1781,824254950418931862),(1784,9335137992517187502287),(1785,13577312604388730609711),(1786,77380144655278989490208930),(1787,100616253898804),(1788,824246153117728888),(1790,12618608873293983965236),(1791,9076622342513583374484),(1792,113949818828313847023517751),(1793,74356280534697629862477956),(1794,9335097462319832473769),(1795,716156463525953656),(1796,74357830281905344559308966),(1797,1013429776952729720),(1798,86869472452637),(1799,1013432525396369528),(1800,9335137992517053178015),(1801,77380144848943670346776751),(1802,6235688627930359955576),(1803,79172891058201),(1804,752181411314696312),(1805,508963938336628744),(1806,9335178533710396661980),(1808,9335119980315284979874),(1809,85769960562713),(1810,9335043396581295685741),(1811,47833118335007),(1812,716156463525953590),(1813,6678505071188846551193),(1814,1026926274868420637),(1817,846776247426293908),(1818,815247201408360596),(1820,1013431426018943123),(1821,6530656365481761644561),(1822,9334903780586948034588),(1823,824258248550875200),(1824,9335137994713458876569),(1825,9335137995816191828137),(1826,13577744987886713667688),(1827,79172890796057),(1829,1112516666678870180),(1830,9297983259302731743356),(1831,66497967581804913314947220),(1832,76171182140351089174880404),(1833,5645361291824506896504),(1834,100066162311255),(1835,9076622340864584392851),(1836,8117553768172308562060),(1837,1008872294812803159),(1838,141302278127729),(1839,9482765930569507987520),(1840,86869472436311),(1841,1477295583722520644),(1844,633901772789642017670159474850),(1845,86869472190489),(1847,7084265880767993774144),(1848,117661570228367),(1849,12101532540045590077457),(1850,28724551774),(1851,9076622340864584360083),(1852,15033630807),(1853,14094348405789092986944),(1854,7674638263316420632718),(1855,5192923331761461956805540697096351),(1856,6862963503626974257287),(1857,74357498236005667501695111),(1858,77380587377136757714043042),(1859,1139503075641204841),(1861,76473081517817778801025186),(1862,74357793388417197140197542),(1863,557130448407167381323044274318),(1864,633898145016036473604085661855),(1865,626466575771387917061055053854),(1868,1153060608063275196),(1869,633901773564567400001813487778),(1870,5132071145749814730407088525484096),(1871,77380587593326033307549858),(1873,15827815377532200001548),(1874,9445818463007429484711),(1875,5192905997880718380563311133212847),(1876,1008892084880941081),(1877,71335183677961894102442152),(1878,3800466176181140906025),(1879,67102135271651103913197710),(1881,144290691023950803611259243151416832868356),(1882,77380587539282836839481501),(1883,5192923327529889708908190853595304),(1884,307042076661112990063823175724),(1887,8707894651363545030829),(1890,74357461319992923332534415),(1891,100617462030469),(1892,13577348635934797389872),(1893,76472970819338938034225314),(1894,1612349146651205719),(1895,10330568524684251570196),(1896,1026906483658858521),(1897,74357719601440902302277839),(1898,819740898450915353),(1899,3210012722241680384020),(1900,4103505915361204218941152709762555478542778412),(1901,131956831232041),(1902,756690503667613721),(1903,77380587593326032367927453),(1904,210562986991686),(1905,9335137994716478873769),(1906,1130507972356915350),(1907,76471310414191926243500097),(1908,508963386433019926),(1909,85772108308545),(1910,83570937569345),(1911,1139536062601142440),(1912,77379554481075717401731192),(1914,10201342039),(1915,3023159),(1916,9334867748498441519252),(1918,66498188942740944655122576),(1919,8855446054064213532768),(1920,125355600846953),(1921,113949818828313847023542327),(1922,75868987556423631027691686),(1923,124830151204892793897754711),(1924,76473450461726246408888477),(1925,126459139006569),(1926,125355265302633),(1927,8855477612801408032937),(1928,15301804085),(1929,15302295672),(1930,990895282651799685),(1933,8523265057398753345686),(1934,5132046386646576279020045434028085),(1935,633901772789642017670159417489),(1936,100067638714422),(1937,105565196853312),(1938,139103053307932),(1939,9445818439365111021743),(1940,123158188195865),(1941,135252212474006),(1942,25233924137),(1943,1459221261091119108),(1944,131953475919984),(1945,8523233532201361793186),(1946,98966248038424),(1947,8191286718314182787217),(1948,206720266993785),(1949,8301967182756440096913),(1950,62568921720526025079791752),(1951,1139536614974398628),(1952,123157382897760),(1953,1891562427138105370),(1954,6494015102006911402117),(1956,1044962122512277637),(1959,574474000446768720772995268740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694931,get4 s2694931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c12d822d1d65 0x1cac39b8703064e 0x25644588bd505da 0x2c4329895111ee) (w 0xcec468811f01ba 0x2c607080e701ca 0x3b7c426823f0449 0x3862df86931e12)) (q (w 0x3c72073c11f0de1 0x2834073893501c2 0x23dc2958bd50e5a 0x2c43298893107a) (w 0x1ec2058c11f01ca 0x47c63880e197ae 0x26116800881e3 0x387208cc0f11191))) (q (q (w 0x39c45f851d1786 0x1584702872d141a 0x133c2df89090682 0x3ce2073c3b1023e) (w 0x22dc08c80e701c2 0x32c06e80b11196 0x7b2058c05b023e 0xb22073c20503fa)) (q (w 0x7b61cc81198d2e 0x1fdc1f082fd1b79 0xeac1de885d03c6 0x7b449a83991312) (w 0x194c41e88930a56 0x39402d80b101ba 0xeac64040e58196 0x219c2ac87b11cd2)))) (q (q (q (w 0x1ec2102c51d0d2e 0x188446042259902 0x29542eb8d6d0cfe 0x14f4344855f0926) (w 0xedc28e84cf0a62 0xe5c58382b5044a 0x1ea4623853f040a 0x1a5c63887b10f72)) (q (w 0x219c19d88d101ba 0x20bc3d842059192 0x232410288bf18e2 0x304c70e845a840b) (w 0xe5c1c38663016a 0x211c7088e691b26 0x320443685310756 0x219c267896b188e))) (q (q (w 0xc445ef851d0d2a 0x1ec441788bf0b7e 0x1f82102c2050ab2 0xe1c5828b2903aa) (w 0x7b441482c9072e 0x22fc43386970a3a 0x25ac4368847105e 0x232c1028f390f62)) (q (w 0x32c02d80b101ca 0x2c62e9877c80b7 0x3c7a065c5b51aed 0x25c1fe40e5878e) (w 0x14ac0d38f151b62 0xcec46880e6840b 0xdc01880bc81cf 0x1a246b68618844b))))) (q (q (q (q (w 0xade1d983ad07ae 0x1352164c2970f29 0x1bdc16d43738a7a 0x1b2c07542db8e1a) (w 0x3482075c7bf0d46 0x126c30e861b0bc2 0x1aa21c6c75919ce 0x840754125824a)) (q (w 0x3ae02d82b08043 0x29fa158ca2b09a9 0x374a1fec0eb09d6 0x293c429445b825e) (w 0xf2c7724467826a 0x134660f86831d6a 0x16440b6848b0a9d 0x3b144ee81b90382))) (q (q (w 0x13441d08a031b86 0x55a268c65d1b92 0x1cc454b85c9083a 0x13ac075452d8cc6) (w 0x16b61778d4c8ab3 0xff61fe8559117d 0x38522acc0a70179 0xef44c145e180fe)) (q (w 0x1b2e32989168c53 0x22fa395c12916b5 0x290414547dd94fe 0x19942f68e90905f) (w 0x3882426c6830d0e 0xc7c74786851d8a 0x158432e83591dca 0x1914332882e90e3)))) (q (q (q (w 0x20be34386830be2 0xfa41f582cf160d 0x261e18883e29307 0x24462f285bb1221) (w 0xd424c4c52b1099 0x1fc24cac63d0c96 0x276c0e049ad8942 0x27060558f3d0372)) (q (w 0x15ca4edc20d0661 0x294610d8a1197fa 0x39fc4c8864513b5 0x276e1c98311130e) (w 0x1fda3e3c9710f8d 0x72441e4a7f80de 0x9f413f83d0957b 0x2f0e0828ad096b7))) (q (q (w 0x5c1fb810f0999 0x55c224801b0022 0x4440524bc78bde 0x2961a88353044e) (w 0x323a5e6c3bf1a7d 0x198c0ab4bd38a56 0x34d25eacc151b12 0x18ca5fec4cd01ba)) (q (w 0x30362538df10916 0x305e2b98d710999 0xe1c583830b1c25 0x311e1178afe983f) (w 0xc645bd8b1b0441 0x26445e54c678726 0x7140ea88530fda 0x2044508821b10fa)))))) (q (q (q (q (q (w 0x26a432086451ac2 0x26fc41983931592 0x12ac3f64c758bca 0xb7417586331913) (w 0x33b632888a699cf 0x6c224884d1085 0x3a7a426c0170022 0x149c6864cf7960e)) (q (w 0x33341454d018a2a 0x19043328e05060e 0x2202666c5c10bca 0xe4c1984d058ca2) (w 0x2a02695c1f303ee 0x31e43f24a8192d6 0x36543ab4d3583aa 0x1bdc3cd4d459b86))) (q (q (w 0x1e6e6668bd48def 0x1ae2698c1051a61 0x24f26a6c22f0822 0x32e47984d718ca2) (w 0x305a6c4c51d0cc6 0xe5c1c986410c86 0x55c2f78c510cfe 0x2fae28e8d8917d6)) (q (w 0x7040df80d302f9 0x15244c880b31b13 0x2c1c41d81c510b6 0x11041cb8399070e) (w 0x2b2c35c4db1911e 0x2e12565c4cf045e 0x14743418643192a 0x92c20e8590992b)))) (q (q (q (w 0x2f3446f4dcd8c1a 0x10fc6e689471596 0x3cc464a810d01f2 0x1914332828b1862) (w 0x1a0c74c85f10c72 0x223c40d8db118a2 0x2b2e28e84eb115e 0x26dc10a86450661)) (q (w 0x3340874bcd8726 0xf9c3168588992b 0x374e48183409b63 0x2be657c89ef04c5) (w 0x22a2224c44907ed 0x378676d88af0b3a 0x35326f6ccdb1685 0xbfc5834def8b4a))) (q (q (w 0x26261cc89889be3 0x9f46fdc3010055 0x175608285d49c27 0x2c7270ac1d91025) (w 0x20d471688c11102 0x194449588c1137e 0x7644124e1f8ca6 0x7644144e219002)) (q (w 0x38be1c98b249c5b 0x30b2012c0250561 0x38c64d482b18726 0x7644018bc31859) (w 0x218c44e8c8d104e 0x398a646ce1f0bca 0xc2c1fd86331116 0xe5c4888867182e))))) (q (q (q (q (w 0x19044d485e50726 0x38de60a86650c86 0x133431984ab02ad 0x20243f281050602) (w 0x37b441c8a4503ba 0x38dc43788b7137e 0x198c34585fb0ca6 0x179460a89a90c86)) (q (w 0x28643d889850a6a 0xaa71bc6610f76 0x364a724c0bf055a 0x307e1c98867183e) (w 0x3a6c0f98a1110cd 0x191434585fb0c66 0x179460f8ac90c82 0xa2a732c5270a2a))) (q (q (w 0x2d9c320864514a2 0x2b470989f71592 0x7740e487e51096 0x21bc45b882d16ae) (w 0x155424986531cca 0x13fc29585150a4e 0x1eec4c286c31c6e 0x14d42f286610f62)) (q (w 0x294670f8c8d0b6e 0x1f6c3eb8e290381 0x1f6e241847f0956 0x2c46588832f0999) (w 0x26fc646c1df104d 0x11da71bc6531132 0x26a448888c30b46 0x168e71b86530a6a)))) (q (q (q (w 0x1fec7148af11bd9 0x77c4158821104a 0x2614527899903ca 0x38a629a86610f62) (w 0x2f946f686071d4d 0x55c71485931d0e 0x168c4df8b110812 0x18e432086430cc6)) (q (w 0x168e2f28c151352 0x2cc25583011c91 0x37144108bad13ee 0x77c0f388291e4a) (w 0x149c295866b03a6 0x86c709828a9c53 0x2eb450884ab015a 0x20a47928dc51042))) (q (q (w 0x19140e981df03ce 0x38a45648b670c82 0x168c29585270ca6 0x387c2f2866b14a2) (w 0x387c63a87dc8b47 0xc0414547dd8b46 0x1f6c5fb87ec94a3 0xf6c0ed81d70756)) (q (w 0x293c4298ce71976 0x1ef43d8873b130a 0x55c30585b70cc2 0x2c444198b470812) (w 0x22fc4df8cdb13ee 0x305432186630ca6 0x229443e8e1f0bca 0xdc42d187dd11d6))))))) (q (q (q (q (q (q (w 0x1fb42558e128fb7 0x71c42980b303b6 0x34044198f4113ee 0x21f43ed852b0a4e) (w 0x1f6e2d187dd11d6 0x37ea5d6c5b71149 0x2cc0ed87ed0956 0x1ec44c28a4f10a6)) (q (w 0x284410d86610516 0x20cc5d68653117e 0x191429585271a02 0x2b245b389a90c82) (w 0x21f43ee88eb0fb6 0x168e70f85e50b46 0x24223edc7750bed 0x30b23eecb4b1b36))) (q (q (w 0x20825d6c827137e 0x26fc41587fb0baa 0x1ec44c289991212 0x74c0f285350cc2) (w 0x168c2d387dd03be 0x31d641c8e3c8fbb 0x2272673c49f15a9 0x92456642b18562)) (q (w 0x2c3609a8b0c959b 0x211c17e83c707d1 0x7740e48b070fc2 0xe4c3298c7510ce) (w 0x134612484d09b37 0x1334113863d0b21 0x1ac21883fb19c2 0x17ec47786a90ac2)))) (q (q (q (w 0x10dc20684110826 0x11e43b38cef0eb2 0x155427f85030a02 0x1cbc47888e50ac6) (w 0x1b0c50c87bd0e0e 0x4143dc87a90f76 0x1ec44b585351a96 0x10444e288ee91cb)) (q (w 0x239446787670632 0x27dc404884b093e 0x31d445b81d90392 0x14d433586610ca6) (w 0x366c47a85b310de 0xac63ee85a30562 0x23226cdc24d113d 0x37ee44786531786))) (q (q (w 0x1fd429580e51d69 0x7640f1885b1076 0x223c6fd881b039e 0x22644d18ad081cb) (w 0x26144a749a390c6 0x268c2d986610f62 0x39473c85350ca6 0x3963ee82b10b46)) (q (w 0x23924a7cbdd10cd 0x22dc4df882d093e 0x23bc0da88cf0ca6 0x17c43328a8b0516) (w 0x14d433586870d06 0x19843d8898510de 0x1eec3618d230b66 0x39ea0dac5b30cc2))))) (q (q (q (q (w 0x202452289bf01d6 0x19843d88985036a 0x227447a85b30a6a 0x1f742d182b101ca) (w 0x6d61178a9e81cb 0x77c41d89bf1e61 0x1622158c0e50b46 0x134445047dd859e)) (q (w 0x280c29581351a12 0x219c41488b51336 0x1ea42678653108e 0x1ef439d8cbb0f72) (w 0x2eb417685b30cc2 0x168c1b881d303be 0x20da268c0e50562 0xc6409a8a411af6))) (q (q (w 0x2094410882b13ee 0x14d43d884d1137e 0x19843de873b1976 0x77c5d682ed0b66) (w 0x394158837103a6 0x3ac545881489a3 0x14d426887fb137e 0x16cc33087b1130a)) (q (w 0xac40f281df175a 0x37346d544d181ca 0x2d0c31c86631876 0x158443186831706) (w 0x175c24f8d989143 0x19843dc87a90d0e 0x1eec3618d230b66 0xac471b85b30cc2)))) (q (q (q (w 0x1332072c0e509a2 0x171c75b42b1820a 0x13462bb8ec90bae 0x239607283931e81) (w 0x24b24d1c0e51e81 0x7046f1853113d2 0x20443f680ab026a 0xed40eb81db10a6)) (q (w 0x32ec1ed88d70756 0x21f44d189f7174e 0x23ac17683711dfe 0x22942d1893311ca) (w 0x26fc7a043b581ca 0x3941da88e59066 0x268e1d58a96876b 0x3b2254bc0e514e5))) (q (q (w 0x198449687b90f52 0x2d0c68687791b9a 0x18e433180f9021a 0x2e0c2eb85f10bde) (w 0x21f434386831d32 0x2b4643e8bc2953f 0x3b3a0dac5fd0369 0x18fc2b3833701ba)) (q (w 0x89c20685910112 0x158408f834309b2 0x2e9c3448c80974f 0x1cbc2eb86190bf6) (w 0x1ec44b587bd0dbe 0x24b433087b90f52 0x1fb25d3c11f036a 0xa2c03683e705fa)))))) (q (q (q (q (q (w 0x7ec10d82631322 0x1a0432286651422 0x6d44968561174e 0x21f408f886d10a6) (w 0x1ec44b587bd0e0e 0x2a7c56888110cc2 0x1b438f88d680db 0x23ac45f8ad11022)) (q (w 0x1c7e1d5834080db 0x1ef4397811f07ce 0x2b4656888110cc2 0x235c6c2821b1bbd) (w 0x22fc03682dd15a2 0x21f43358a970ca6 0x168c4998eff114a 0x239407288eb076a))) (q (q (w 0x414503406d81ca 0x3d0c24d89b0940f 0x2b461bd8375030a 0x1ef43da873b07b6) (w 0x1984238892f11fe 0x35041768df31b32 0x365a5d3c5d70762 0x75c4084bad820a)) (q (w 0x2e9e5d38bad17bb 0x2b04059812d0381 0x214c298843f0fda 0x26646e681db00ba) (w 0x26144968263149e 0x1ef43d88d570e0e 0x2ce5ee866110fa 0x370c6f287070f31)))) (q (q (q (w 0xd3433088530f7a 0x2cc46b8bad1022 0x86c10e828b0146 0x19143328a1103f6) (w 0x2e9c34086390c82 0x2a7c27f85271a02 0x21f40c08653117e 0x1b417683b51dfe)) (q (w 0x39445285a31266 0x1b607288e5152e 0xf74583896b1599 0x32643218b648167) (w 0x14ac07f8887034e 0x12ac06040e58732 0x1d1c04b8075002e 0x3ec0d386e302da))) (q (q (w 0x492096c0ff0346 0x142a090c4d50242 0x42c58f41259a06 0x20b42958c75116e) (w 0x1b434a8b4a876b 0x142e6b883dd8aa6 0x1a060c8818d0651 0x2cc1a9831f08f5)) (q (w 0x22d43ccc65d078a 0x23963f088471186 0x1e74059827f08f5 0xf1409a8d7b1272) (w 0xeac70040b39102 0xe4c777847b0b92 0x194c6bd88c11272 0x1fbc42a80b311b2))))) (q (q (q (q (w 0x142c328888111da 0x154c03681dd0392 0xf742d386610f62 0x142e03a81608167) (w 0x2c82059c5350165 0x32623f7c06b07fe 0x39441a4887910e 0x14ac44340e591da)) (q (w 0x2cc32880e4910f 0x11c35840b387ba 0x352c1f887bd0e5e 0x1552023c7b112d6) (w 0x3852072c49d0a06 0x35ec49c43f18ca2 0x24f441a8c0301d6 0x169c33087b10ca2))) (q (q (w 0x14d41ee80b307e2 0xf76498894c8167 0x32821f8c0ab1c25 0xe7c58f449d8602) (w 0x23042d3c52b0216 0x2cc0ef88350ca6 0x300c44c40b38ca2 0x18c2498c8270ca6)) (q (w 0x1584755868b0bf6 0x100254bc5e50b76 0x127c516842900d6 0x2a7e18d847a945b) (w 0xeac44c83931ac2 0x218c3308653132e 0x2b360ee87df113a 0x8dc56687991135)))) (q (q (q (w 0x134c26a84130222 0x1f7c42286010df2 0x7740e48cef0e1e 0x158c33580e50a02) (w 0x1ee43d4896b0166 0x22ac43181530f7e 0x35ac24f87b108f2 0x22a433087bb0d86)) (q (w 0x297434a88af13d2 0x133c2a9806d113a 0xe4c79847999262 0x1d463048ab8d2a) (w 0x26bc6b081610c96 0x44445586531192 0x19843d8896b09aa 0x22ae34a81dd0fea))) (q (q (w 0x1a3c6b083ab153d 0x22ac33d86531192 0x1ec44c281dd0fea 0x22ae34a888f0cc2) (w 0x22ac41d8c031e61 0xcf400248ab8d2a 0x11c0358b2119c2 0x11e426a84370e5e)) (q (w 0x1ef438387bb1432 0x1633087b112d6 0x584082886711c9 0x1004590805d0ca6) (w 0x444002812b0006 0x1b54516841309aa 0x1404364870b0e7e 0x25ac07281dd0392)))))))) (q (q (q (q (q (q (q (w 0x2e1c0a987bf1432 0x1b0c24f8555130a 0x19843d884790f76 0xb9c130400593d2) (w 0x11e35386c700d6 0x11c37485ad03d1 0x1efc6a5833d076e 0x1740b040478356)) (q (w 0x10043298b211336 0x1d04368812b0006 0x54c0f486e90dce 0x171a001c1ab0222) (w 0x7ec2b985750ac2 0x187413183fb0bae 0x396177807115ba 0x1ef43838047132d))) (q (q (w 0xe320d5c7b112d6 0x582090c3b90242 0x1b1c67283291336 0x4840f48a2b0dd2) (w 0x95c02e806b0356 0x2c8430082e704b2 0x115c22986170c3a 0x1efc3de86bf024a)) (q (w 0x135408884d30826 0x1b0c24f855508f2 0x1ee43d48153170e 0x19ac4c287bb1432) (w 0x48633087b112d6 0x33cc16180470005 0x39409084331662 0x1426984d50826)))) (q (q (q (w 0x158c5c388ab093e 0x25ac3de87070166 0x1eec50c87b1130a 0x54c33087b90f52) (w 0x154c03686950f32 0x273445b40038a6a 0x1554218868100ba 0x1b0c50c87bd0d7e)) (q (w 0x3802002c6610f76 0x89c78388cf067a 0xfec002842504be 0x1584619856d03f6) (w 0x135447781110b76 0x1ef438384d312be 0x23d433087b112d6 0x7a435486ea800b))) (q (q (w 0x11e3df86291a96 0x197454b86250b0d 0x16ec3358b7d1276 0x97a090c56111ea) (w 0x380419e804700d6 0x7ec1fd8e730242 0x16ec2b08c330ada 0x1354206841311de)) (q (w 0x179400284d312be 0x2cc2a9806d11ea 0x26144b587bd0e0e 0x19843dd8a190f62) (w 0x16001879902a6 0x12023c6a30e7d 0xc2a9806d1cba 0x230a001cef50a6a))))) (q (q (q (q (w 0x39142ac40058ca6 0x1b434a8c308243 0x16dc44e41ab8aa6 0x30ca001c0030356) (w 0x257c45441ab83f6 0xc04096839f1222 0x19843d8896b0166 0x14ac07f8dbd0156)) (q (w 0x21140ef882710c6 0xc0f387df03a6 0xf4c2a9806d0d42 0x345c09241e98006) (w 0x3c1c126801c824b 0x1b4c4158409018a 0x16ec2b08f030ada 0x95e20887b1106e))) (q (q (w 0x58212cc3011381 0x3fc161c4d50222 0x10c402e806b04ae 0x155409284530852) (w 0x1b0c50c896b0cd6 0x1efc0ef81d30f76 0x17940f4800303ca 0x1ec44c28b870166)) (q (w 0x6ac13141258cc2 0x134c2088425106e 0x1ef43838b8905be 0x1ec44c28b8712d6) (w 0xba469241ab8cc2 0x215c6de82b50c0a 0x7ec6198885135a 0x2e2416f826104c6)))) (q (q (q (w 0x1ef43838411084a 0x1ec44c28b870bca 0x1e7c24c84950cc2 0x1c3c0d584d301fe) (w 0x25ac09284950932 0x7943df81df03a6 0x2cc2f281e90006 0x19843d88985170e)) (q (w 0xf5c0ff8262824b 0x95c3478a2300d6 0x7944c287bd0e0e 0x134c21a81df03a6) (w 0x19843d8896b12be 0x236c485888a84af 0x8e412e81fb1866 0x18144e587a10df6))) (q (q (w 0x288c1d983d7004a 0x95c347868b1332 0x26143de86bf0e0e 0x10d42f281d303ca) (w 0x134c26a804512be 0x9633087b112d6 0x7a400180b3024a 0x9438781aa808b)) (q (w 0x37142aa84710932 0x1b0c02284ff0a56 0x7943df81df0f76 0x2cc2f281e90006) (w 0x19843d88985170e 0xf4c2a9806d0d42 0x154c0368e5d0006 0x14d477a800307a6)))))) (q (q (q (q (q (w 0x16dc6468002804b 0x194c6e34045804a 0x4b2092c1811c4e 0x2ac180803b073e) (w 0x79c3ef8dbd04fa 0x3a1c0018125108a 0x14ac07f8be50ac2 0x942c985e5008a)) (q (w 0x30c401285b70166 0x3772001cef5004a 0x211a012c857110a 0x9b448440459bba) (w 0x24e2059c0030aa6 0x327a092c8d9032e 0x22dc3f28e6f020a 0x1bdc302412d9096))) (q (q (w 0xafc4af8d19046e 0x2f5c4cb86910252 0xc12a8b4b0762 0x19843d8898512d6) (w 0x4920cbc6130166 0x19843d88d550ca2 0x2d2a092c1970006 0x4d464f41978166)) (q (w 0x2cc0e98b4a8357 0x10fc0998c8a83d3 0x11fc047819901de 0x2ac17c8a690176) (w 0x2046de8205112a 0x79c29580ff0fea 0x23d4447883b10b6 0x2ef433041998aa6)))) (q (q (q (w 0x77c5a54205832e 0xa14532875684af 0x233c07f8877026a 0x208216fc84b105a) (w 0x6ae41587d90356 0x25ac50580810585 0x36dc64f42c38f62 0x116c142878685d3)) (q (w 0xba43f187f1026a 0x13fc0d582c31bb6 0x1eec361849f0aaa 0xc3b3841103ce) (w 0x4e44dc83d48587 0x20ac3ec88210482 0x40c07980ff003a 0x66416f81e70586))) (q (q (w 0xc0f4820504ae 0x2cc33087b112d6 0x194c02240b3824a 0x184c5e78e410d2a) (w 0x390479180030166 0x77c05980458006 0x8fc58341258392 0x16f40cccdaf04ee)) (q (w 0xc3c04089e91186 0x232442388670fc2 0xc2a9826d0ca6 0x4940ee81c90166) (w 0x22ec3258d1e83d3 0x22dc09684ff0812 0x23d424f86530aaa 0x7240ee812503d2))))) (q (q (q (q (w 0x1eec361800303be 0x112092c0b30cc2 0x37f2022c0b30c52 0x1141d886531c02) (w 0x25ac00185c11c82 0x11605986610f62 0x268437182850ef5 0x20a44238ddb0a56)) (q (w 0x31d463e894f116e 0x49431486531336 0x258a096c0030166 0x7a641d88c90a56) (w 0x20dc04085bd0d3d 0x3c0a102c7d91052 0x8144b1888b0b7a 0x155427f87670822))) (q (q (w 0x194c4cd81e9093e 0x494022812d03ce 0x19843dd86c30006 0x278c46140458166) (w 0x133c4af8653116a 0x390433087b112d6 0x2cc0018613179e 0xba43f8412d808a)) (q (w 0x2eec1448946840b 0x1ec44b5800311be 0x4b402280b30cc2 0x27a45dd883684af) (w 0x36fc46742899056 0x91406981508587 0x16f4044816102a3 0xb7e3f188db0102)))) (q (q (q (w 0x2541f08885077d 0xb7c50487f1061e 0x215a16fc1a903a2 0x222134ca0904d2) (w 0x212446d85bd1b66 0x1a2c2fd82df04d2 0xb0c1cc81a70346 0x3fc3b3840d0822)) (q (w 0x127c2aa84ff0512 0x2cc4c284cf04ae 0x1eec3618045024a 0xc33087b112d6) (w 0x14ac07f82e884af 0x9a641d885b0fea 0x40c07982410039 0x20843ec81ab1a66))) (q (q (w 0x2702144c82b104a 0x36dc04482f905ae 0x16f46d980811b7a 0x21ac42488db0fc6) (w 0x81442b42c381fe 0x103420882c31412 0x13fc14480ff0ece 0x79c134849f0aaa)) (q (w 0x494096825703a6 0xc2a984cf008a 0x2cc33087bb0d86 0x2ce13688ec808b) (w 0x662092cc031059 0x4b62de8081061e 0x250a0ccc1230885 0x2372102c5cd1d9a))))))) (q (q (q (q (q (q (w 0x100212bc5cb0b9a 0x8e21784290046 0x112134cc0b0cc1 0x1a544ed40458a6a) (w 0x47c39a86608513 0xb7e32888128587 0xe4c5bf8695130d 0xc0629a847685d3)) (q (w 0x3bd21dcc21516f5 0x42c6de4045808a 0x194449c43d58a56 0x10962d0804487af) (w 0x2cc4094433800a 0x20241c98ad28167 0x2cc72082151dc6 0x1ec2059c5530b56))) (q (q (w 0x16c447a44358f8e 0x23d44478e8a8887 0x112229cc730b62 0x31cc022447799e2) (w 0x162c6eb869e892b 0x164c2d884999036 0x14d431480248b5b 0x109400188ef0d2a)) (q (w 0x942d088da804b 0x32ac1f54025808a 0x158c79183110d2a 0x2cc2c984cf1212) (w 0x2ce0128003008a 0x215447688810511 0x73c72186510513 0x94059815300b6)))) (q (q (q (w 0x390440a40258006 0xc7858433084a 0x2ce01281e5008a 0x34542068ee11331) (w 0x14ac5a982830c12 0x381432988290a6a 0x24242f28bcf0ac2 0x184c02285930006)) (q (w 0x2cc0128f2103be 0x300c2d58834884b 0x77c05984251c86 0x960228003004a) (w 0x300c41a40b3892a 0x3ac4e381d90ca2 0x2cc0128045032e 0x1fd4096885a832f))) (q (q (w 0x7240ee85b1111e 0x10962d8883a825b 0x5846d7815104ed 0x284040830f13a2) (w 0x69c0d18c990bde 0x14ac07f83990c42 0x3814221812d084a 0x114c2b08f4901d6)) (q (w 0xc26780b3032e 0x2ce01280450b26 0x3fc32985b103d1 0x9405981df084a) (w 0x16b2096c003008a 0x4b407589c71e92 0x9405981e518e6 0x9602285930006))))) (q (q (q (q (w 0x379a059cf0b0089 0x278a096cded05f6 0x36543aa4151979e 0x37b46e189cf032f) (w 0x2e5477c41e999b6 0x110e763823b0482 0x9c22e6c5a11185 0xe2c4fb83070476)) (q (w 0x2f3c21982151b82 0x1142c980030166 0x2432059c613004a 0x3d3a183c0450ca6) (w 0x164c22d8f0d0272 0xc1c7638dd509da 0x2cc0228553099e 0x2cc0a88003004a))) (q (q (w 0x9400184cf0c26 0x11da059c495008b 0x3c3c4dd4151808a 0x108402b8dd501d6) (w 0x5446948a09090e 0xc01280450166 0x13ac16f4003899e 0xc69b85a3004b)) (q (w 0x36745248da0808b 0x18d4253884d1b56 0x2f7c1f383ab05ae 0xe4c4db82ff0cc6) (w 0x353447740b38a3a 0x37b4059889d119e 0x19843de872f1212 0x34dc2d1851d008a)))) (q (q (q (w 0x235a022c58f0006 0xc49688a51ac6 0x205462388128167 0x326a0a8c803100e) (w 0xc1e454889b0822 0x355c219c1d7106d 0x5441838b490cc2 0x19843d889d509d6)) (q (w 0x163c0598693137e 0x29ca022c0451212 0x341402240b38006 0x54627580b2808b) (w 0x34da022c5c50089 0x22942cb88d71ac6 0xc1e001892d00da 0x227222dcf3509d6))) (q (q (w 0x353442b44779c62 0x12567088156890f 0x121c7918397182e 0x25ac436845b08ee) (w 0x190462886610f62 0x304c3218be50cc6 0x1a4c022851d0bca 0x202222dcf21060e)) (q (w 0x227446788ef1a9a 0x314422d839309d6 0x1142f28be50d26 0x2ff46c9445b860e) (w 0x30342af8157095a 0x32ec4cc82dd0a62 0x1ec439d86bf130a 0x31441b886610f7a)))))) (q (q (q (q (q (w 0x304c32186630d26 0x28d2243c51d0bca 0x121c790458f87f6 0x116c183804517ca) (w 0x32ec16e8c0c890f 0x19843de873b0d26 0x17162088a348b47 0x168c44d88db100e)) (q (w 0x55c33087bb1432 0x121c2758b1107f6 0x190c3318be508b6 0x1a4c6288c1306e2) (w 0x1142f283070a3a 0x10041758d5a808b 0x1d643b28715094a 0x10b4217844d0e12))) (q (q (w 0x3d02183c53f0a7a 0x398c318445b8006 0xb1c16983fb1842 0x19ec4fb834f099a) (w 0xccc2f2863d1b86 0x119c2ea8a07147e 0xc6443e810518f6 0x1eec50c87b1130a)) (q (w 0xc0368d370cc2 0x121e0858ea888cf 0x333c429846709d9 0x133c33084110f62) (w 0x116c001806d1a6e 0x129635786fe88cf 0xc496859708cd 0x194c60f4467808a)))) (q (q (q (w 0x305c2018157094e 0x31b42f28693072e 0x387433186430c82 0x2ea45fe45978a3a) (w 0x165c45b841100e6 0x30b44848e1d0c86 0x1eec35f8a191e6a 0x147427586610f7a)) (q (w 0x168e5f284670d26 0x336c302cc671695 0x1142d1851d0d26 0x10442c7462588ce) (w 0x190c4048b110b1f 0x31b470e84770726 0x1eec50c86250bca 0x14742d184eb0cc2))) (q (q (w 0x11de5f284670d26 0x11dc47785971211 0xe4c5db459788ce 0x23bc67b82ff0b2e) (w 0x14740228477110a 0x257a23bc4670d26 0x12545fe4307860e 0x190c3498899108a)) (q (w 0x125628e8e1d0cc6 0x215a2cbcebf182d 0x165c0ab858f1c22 0x198c52784951e6a) (w 0x31b470e86410c86 0x261450c89090bca 0x1ef43d887bb0d7e 0x119c28e84eb0cc2))))) (q (q (q (q (w 0x119a24ac47717ca 0x1ac43f94597804a 0xb941ff84750e4a 0x113420a8aff040a) (w 0x17145c68ed1040b 0x3174208807318ca 0x27544b587bd0e0e 0x1eec50c87b1130a)) (q (w 0x165c1eb82e58cc2 0x1a4c4df847719da 0x10565f28467092a 0x3b9430582c70c65) (w 0x211461c8ded1b86 0x1ff223accdb10c6 0x163c21945979c22 0x55c25384750b2e))) (q (q (w 0x198c5888a4f0812 0x17946368e1d0c86 0x1eec4c28a19082a 0x26fc27586610f62) (w 0x1145f28477092a 0x11623386930a3a 0x359a20ac65110a9 0x314c3bc44679966)) (q (w 0xf1408680f91bca 0x116c23388d71b4e 0x17f4298854110a6 0x229433588eb13d2) (w 0x24cc59380030822 0x30c4001892d00da 0x35a4453445b808a 0x22bc63887b113aa)))) (q (q (q (w 0x11d62fe8ca288cf 0x31c43d8847793aa 0x163e5658bea892b 0x23d22cbcc31092a) (w 0x30c42cb85a3892a 0x116c0228909000a 0x1a5c2d188ee8b2f 0x11461885970b47)) (q (w 0x1474717459788b6 0x2104346462588b6 0x18942c785fd1d92 0x26141c98c510bae) (w 0x19843dc87a90f62 0x114618845b0b2e 0x4441df89608b1f 0x374767815d11b6))) (q (q (w 0x1cc1eb8b830be2 0x163c4548885102a 0x13ac33087bd0dbe 0xe4c65c8c510c72) (w 0x116c28e80451862 0x14c42af458f8b2e 0x20245c6849313d2 0x19843dd8a1909d6)) (q (w 0x227447788f50822 0x14740228c310b1e 0x11461885a308b6 0x35a440d458f88b6) (w 0x1ec44ea82e51026 0x26fc23384eb0cc2 0x116c0228c311212 0xa3475c42e58b1e))))))))) (q (q (q (q (q (q (q (q (w 0x13447648cc519e6 0x206c17685fd08f2 0x26143d48c2d09d6 0x19ac33087b10f72) (w 0x30c43df85630a3a 0x275423a88ae88cf 0x23222cbc7b109a3 0x1254183c411060e)) (q (w 0x165c1ee8c5d00e6 0x1ef438385630006 0x1eec50c87b112d6 0x119c33087b90f52) (w 0x30c422d858f05ca 0x13ac4014467808a 0x1896275881a8b47 0x17f44f48cd91989))) (q (q (w 0x1ea428e85a30c4a 0xb222d1c6610f72 0x17f4764826319e6 0x75c41d82ed092e) (w 0x1cc2e28b8d089a 0x1ea42d1859718ba 0x1ee438389851432 0x19843de87b10f76)) (q (w 0x26fc2b1866b0822 0x11461882e508ce 0x229a164c58f08b6 0x2e32172c8af0b2a) (w 0x319403985c5040a 0x237c42d85d51036 0x1c1c49e8c47199e 0x28644c2896b0f7a)))) (q (q (q (w 0x27541728c5d0f76 0x81620886610f62 0x13ac14b8d5f1025 0x331467984510f2a) (w 0x17f46b484791d92 0xb9462e820505da 0x1c1c4ea89850f52 0x19843de87b10f72)) (q (w 0x114618866b0822 0x816484845b0b1e 0x126c11880271ae5 0x17145c68a7d04c6) (w 0xa5e2088c6500e6 0xfdc57c8145143d 0xaa401a81fb0aae 0x1b8c0d38339099a))) (q (q (w 0x75c41d839f0216 0x1cc2e283fb060e 0x216c46f862502a6 0x158c28e8003111e) (w 0x28644b587bd0e0e 0x333c62e83dd0f76 0x1ee43d484d11aae 0xb9661886610f62)) (q (w 0x31c064819303d5 0xa6414d812b0a0e 0x1e5436b86ed0eee 0x114411884370e16) (w 0x31242c08cf3198a 0x17f47648297197e 0x355c17282ed08f2 0x13441ee8c5d199e))))) (q (q (q (q (w 0x27544c28a190f52 0x1ee438386e512d6 0x19843de87b10f76 0x30c4001866b0822) (w 0x11416482050ac6 0xf5c063c58f08b6 0x4ae27588148193 0x35da0c9c45b018e)) (q (w 0x27d20f5cd991832 0xeb41d9834f19ea 0x14f44a942058756 0x45443f8165086e) (w 0xde4193815d0222 0x32f446d820507b6 0x241c461820303fa 0x1cc1768aa11286))) (q (q (w 0x2ec421941659152 0x7ec0f5849b02ca 0xd3453e8263044e 0x1ea4064819300e6) (w 0x1c1c4b589851432 0x1ed439d872f0dbe 0x1ef43d887bb0f72 0x22a44a382ed0cc2)) (q (w 0x116c28e858f018e 0x1140018c310b8e 0x9601280b2808b 0x2362063cd2b10cd) (w 0x230417482891316 0x11432980c70ca2 0x2aec46c40c99696 0x27a420885411d26)))) (q (q (q (w 0x1140018651127a 0x2d2c06488e7004a 0x59608687728193 0x47c1d885791935) (w 0x1ec44c287bd0e5e 0x273c07c8ef88327 0x3b1c6ca8de50ef2 0xf2c6f441eb90fa)) (q (w 0x7ae43e81eb040b 0x24144408ec703d1 0x64c328885511b2 0x2cc28e8693069a) (w 0x32401280450cc2 0x75c41d41e99e16 0xa5e4648c030513 0x110c1028197069d))) (q (q (w 0x236432988c11d8e 0x64c328888110aa 0x7a44738661069a 0x32602280c9004a) (w 0x2f3c28e879b1c39 0x24ca0cbc6930c26 0x204445f8e41092a 0x11406485a10ca6)) (q (w 0x81627581e98006 0x206a14cc6971799 0x7a40cb8205092a 0x7a606480450b42) (w 0x1ae466882271b01 0x19843de84110dbe 0x36143f38c7d01ba 0x22fc10a87ff0726)))))) (q (q (q (q (q (w 0x21f433588eb0ca6 0x7ac46b42058006 0xd340c981eb90a6 0x8143308653117e) (w 0x2c220c9c5a10006 0x232445a89e90a42 0x212a102c0c70532 0x150407c839d1a8a)) (q (w 0x27a426d8ec71b82 0x21bc47a88b7119e 0x14742088abb040a 0x7a43298193032e) (w 0x65c63980450192 0x11406481e90326 0x194c23b8296840b 0x64c0cb86610f62))) (q (q (w 0x7a410280450192 0x7a40c9819718e6 0xf5c064c0450192 0x324095892c8327) (w 0xa64002412b8006 0x32449681930a3a 0x20da002c0450006 0x194c46181d71806)) (q (w 0x324095800511de 0x121424481be800b 0x2c10c8bf11322 0xe46cd8778808b) (w 0x36146d38319078a 0x3e419288eb11ae 0x2fc2095c8eb1b4e 0x21620c9c63f0c92)))) (q (q (q (w 0x122c0df41e985de 0x89c1d58591091e 0xc6c1a1834102fa 0x81631f8649063a) (w 0x161c2c480590841 0xc1fe800480b3 0x19e465089f6852f 0xb2632387b08537)) (q (w 0x20b44d285311a69 0x1a4c1c98f2685cb 0x1ec464083ab05ca 0x1a4c6f689bf0cc2) (w 0x54416f811f0a3a 0x2d22172c2970166 0x336c17282e98c0a 0xa5c059851d0d26))) (q (q (w 0x7cc5c2886e85cb 0x1a4c14b851d05ca 0x3b5440342e58166 0x1ff41f887d6860f) (w 0x17ac31381c703b6 0x194476843278ff6 0x26fc172802506f3 0xb9614b80b30d26)) (q (w 0x229a1d6c1d71049 0x22721d9c6511d9e 0xecc17443d79d9e 0x19843de86df05be) (w 0xa5c3498cdb02a2 0x3342174c0b30a3a 0x1b7c16f81d7144a 0x26fc0a886610f7a))))) (q (q (q (q (w 0xba414b80b30d26 0x2221d9c2e501ba 0x93418c865d1532 0x304a1f8cded0c12) (w 0xc9c6cd8a991346 0x197433087b1130a 0xfc46f6824d0632 0x2efa193c6931002)) (q (w 0xc9c3b943f19b9a 0x211461c8a40864f 0x75c4e288208867 0xeb46f684438632) (w 0xecc1838327039a 0x37407c810d05d2 0x1434989bf05ca 0x2cc0a882970a3a))) (q (q (w 0x17dc23184cc85cb 0x32e434382ab0c86 0x147434b8393170a 0xb9c100829c85d3) (w 0x3d0c7518d6d1362 0x62c0c681890306 0x300c1dd83b7105a 0x23d46408ecf08f2)) (q (w 0x202444e88f111da 0x1eec3d8829705d2 0x1ecc3de86df0f6a 0xb9405981510cc2) (w 0x37341e38db08403 0x15240dd429d8d56 0x325c5df8ac700a2 0xa745a187750bea)))) (q (q (q (w 0x1a1c40087730ffa 0x18e434b83931d32 0x1622028ccb90cc6 0x1f6c21c862d1a8e) (w 0x47c64083ab07ce 0x18e4657886d00a2 0xe4c65c86871d32 0x25ac28e80050d2e)) (q (w 0x54433087b1130a 0x43407c85c90166 0x2022028c2970216 0x80406e805107ae) (w 0x54433087bd0dbe 0x336426a405185ca 0x37c0718f430746 0x1cc0ae818d0306))) (q (q (w 0xa765808b428403 0x44452089f716f2 0x20b40e2884b0402 0x1474002866b137e) (w 0x1ef436f87b5064a 0x21bc3dd8a1912d6 0x1ec423c831911e2 0x36426642018cc2)) (q (w 0x1f940558225037e 0x51409f81d50eae 0xe2c4fb8dc31482 0x89618c886f073a) (w 0x30c05f80491479 0x7a413187e505ba 0x89419c81fb1632 0x169c1da81c51096))))))) (q (q (q (q (q (q (w 0x1cc100855d0aae 0x227447688f5119e 0x1433582e917b6 0x1c1c14b83250a3a) (w 0x2cc0a886610f7a 0x8061f7805105ca 0x26042ae8c050d09 0x27dc1d58dc3192e)) (q (w 0x1f945208359014e 0x5740ea884b0222 0x197418c824d038a 0x233c3ab882d00e6) (w 0x22b4404889d10de 0x37407c810d0216 0x147400280510402 0x26143de86df052e))) (q (q (w 0x2cc0a886610f62 0x1461f782e50b92 0x44426a853d056d 0xdc44fb83db1482) (w 0x80617683191002 0x3b72112c9f70539 0xe7c1bc429d9032 0x98c1768d70856f)) (q (w 0x19843de870700e6 0xa7415b833903f6 0xb940598297004a 0x81c014429d80a2) (w 0x1aa41148ce100d6 0x3a8c1c689b1086e 0x6440c2818f1e86 0x32ec6c6837b06ea)))) (q (q (q (w 0x1cec3da87bb0762 0x1ea43de87070e5e 0x26c2014c2ed0f72 0x3d0c75185d71be6) (w 0x6440c2818f0d0a 0xf6c398828d06ea 0x8041ac83ab1b86 0x197418c824d028a)) (q (w 0x71c3fe8029100e 0x1fec1768479007e 0x200440b881b0ee6 0x1ed43dd88031026) (w 0x26144b587bd0e76 0x19843dc87a90f62 0x42c76e40298b92 0x176415f8238830b))) (q (q (w 0x29ec35786b10df2 0x20ec176847900ce 0x5740eb8115106a 0x1ec44c2870700e6) (w 0x17c3dc87a907ba 0x3b3c33087bd0dbe 0x4340858029030a 0x14414e80dd01f2)) (q (w 0x142bb83ef05ca 0x1ef436f82970a3a 0xa605981510cc2 0xa5c05982c11695) (w 0x34ac43740518052 0x4b4253887280bf 0x1a4c66d85bf1bda 0x7e443d886a80cf))))) (q (q (q (q (w 0x6445684115802a 0x1cec3da8cbb0c3a 0x1ee43d48df30f7a 0x1441648660825b) (w 0x19746a94151804a 0x370c0eb8820831f 0x2d476a818f1b4a 0xd341ce838b073e)) (q (w 0x8045a68b488403 0xa414b800502a2 0xde2014c02500a2 0xa5c01280290216) (w 0x3c34033402980a2 0x3c04012815300b6 0x147400284cf19e2 0x1a12012c0290166))) (q (q (w 0xa6322864b1926 0x1461c98d610672 0x19e342856b066d 0x1de2028c05109d9) (w 0x86c10e828b1b9a 0x267419c831d0636 0x13b443e85611ac2 0x1426780511a02)) (q (w 0xa5c4758393004a 0x3b3c09540518006 0x7143de88530dbe 0x42c408883318e2) (w 0x24cc02880dd020a 0x1b4002866b1a6e 0x1460018297114a 0x2ac2498c3d0175)))) (q (q (q (w 0x1a12059c9f70536 0xbac3f680b3156a 0x2ce452887d05ba 0x4ae114806b0949) (w 0x2cc12e826307b6 0x7ec1fd8b471a9e 0x15bc2b688531b1a 0x179443683b11106)) (q (w 0x1401285610b76 0xa5c036892f11fe 0x1ef4383872f0e76 0x1eec50c87b112d6) (w 0xc45285b70cc2 0xf4c03686a10302 0x4e41fb40b380a2 0x27dc3268a5f15e2))) (q (q (w 0x335432e83190ce2 0x21f42b088d7175a 0x1b8c125877882a3 0x214c562821d0e62) (w 0xec4441856f1932 0x15842dd85e510da 0x14012815110fa 0x1a840018833073e)) (q (w 0x26144b583d30166 0x16dc02886610f62 0x1b414b8151114a 0x2ce0018005004a) (w 0x32ec12e812b04c5 0x3224318412b8b6e 0x353c09582dd05d6 0x15b40fd8d8d07f6)))))) (q (q (q (q (q (w 0x16ec3038c330762 0x1cec49788ff0ac2 0x28643de87070e5e 0x1a842db86610f76) (w 0x14ac68086771066 0x1401281510166 0x1441e9829700da 0x133c2768003114a)) (q (w 0x414243881080db 0xc14b805100da 0x23ac74583fc80a3 0xc43e8025000a) (w 0x1a7c03c877880db 0x191c0f540b38b16 0x204433087b1069a 0x390c49985b10166))) (q (q (w 0x16f47a4806d052e 0x14012800300a2 0x2d5c1fd8c2a8007 0x124c25784a91aee) (w 0x1f9426a85310abe 0x1eec4b58a1903aa 0x16dc08f86610f62 0x2e0c1c9889d1012)) (q (w 0xc14b84eb0a3a 0x29c42164051804a 0xfec31f82c7059a 0x3cfc2b983350056) (w 0x112c3ac406d8ac2 0xb74116802b0d52 0x1b40fd826304be 0xe7433c89f70156)))) (q (q (q (w 0xcca036c33b11a2 0x1b4014c3390052 0x6340c187e51e86 0x157406f80e31096) (w 0x286476781c503aa 0x1eec3da86df0e0e 0x1cc3308e1b0f7a 0x23c44048c3111ea)) (q (w 0x14434b8693113a 0xa5c275851d0302 0x14600280250006 0x20e45c186970249) (w 0xc14b851d00a2 0x2dd47674051804a 0x1b644e88090b6e 0x1b7c76783f10ee5))) (q (q (w 0xa2c33088a10f7a 0x198c61885ef0be2 0x31b434386390cca 0x1b434b83931972) (w 0x14406e80f9021a 0xa5c275851d0ac2 0x14600280250006 0x1ef406e86df1d9d)) (q (w 0x21bc3308697170a 0x7cc74388631002 0xa5c275851d00a2 0x14c40df40518006) (w 0x102426680d909aa 0x4fc0a2875700db 0x3b1452083cb0222 0x1ec44b581c51096))))) (q (q (q (q (w 0x16dc32e83190cc2 0x27dc41c889d119e 0x26fc5c183930716 0x2f6c28e8561099e) (w 0x19ac002802509d6 0xc14b832500a2 0x36620485728167 0x20e40e289c51095)) (q (w 0x49618c800513ee 0x21c20a8c1450ead 0x7144258dc31bb2 0x29020f5c4cf0302) (w 0x212c1ea86e302a2 0x89c0f5882d08ba 0x8740f4825f0fca 0x49419b81fb0436))) (q (q (w 0x1ef43d8870712d6 0x23d403983190cc2 0x1a4c44e88cf1862 0x19ac5ed80b30d2e) (w 0xa5c27583250a3a 0x14400280250006 0x31141e182248167 0x226c32e831916f6)) (q (w 0xe4c08c4125913a 0x29044fb882e8233 0x7140ae884b0222 0x233c41680730632) (w 0x1ef436f81191012 0x37409285b70cc2 0x14b433785728233 0x212a092c3ab18d6)))) (q (q (q (w 0xc6412681c518ae 0x233c3ab882d0cba 0x42c08c86971012 0x147405980f9021a) (w 0x94001829709d6 0x21aa059c051000a 0x19ac02880b31c7e 0x3a947824051852e)) (q (w 0x158470e85bb0bca 0x46676e88028167 0x14414b84eb1806 0xbb465d41518006) (w 0x299c65d41eb9036 0x1cec0a881eb03ae 0x300c61886610f7a 0xc028829709d6))) (q (q (w 0x54434980b282a3 0x94002837113ee 0x54600182970a3a 0xc14b851d0052) (w 0x1b43b94029804a 0x2904088813f028a 0xf6c3fe83ab1d8a 0xbb432e8319038e)) (q (w 0x133c3fd881b100e 0x25ac3de873b0ac2 0xa5c27581190f62 0x14740598c310cc2) (w 0x14400280250006 0xa5c1cf8ed480db 0x1b40e684430167 0xe2c1b88029000a)))))))) (q (q (q (q (w 0x14414b89f7073e 0x36610e80d880db 0x226c1a683190865 0xddc3fe41eb9006) (w 0x297c0e387730403 0x1fec403865d0632 0x1414b80250ac2 0x741bb8820840f)) (q (w 0x197418c8a5f03ae 0x36410381cd0166 0x27dc03686790ce2 0xa5c2758561073e) (w 0x14012800300a2 0x2e8c1fb406d8052 0xf2447d8c3914be 0xc6414588450cca))) (q (q (w 0x226c0f5834d0cba 0x1401285611006 0x1dcc66782008167 0x10437a86a7018a) (w 0x1064038577056a 0x1a142eb85671645 0x89c020828b0cca 0x98c12e806b00c6)) (q (w 0x201c176865d0632 0x31b400285611036 0x1c1c3d881fb0a3a 0x19843dc87a90f7a) (w 0x86c10e80b318ba 0x1d72020c297004a 0x20ec1ac86e3028a 0x197418c81d71b86)))) (q (w 0xbb411388df10b6 0x1cc0e6826304be 0x1ef438380b30082 0x7ec10d821d0cc2) (w 0x1b463683391862 0xa5c275851d0052 0x14012800300a2 0x53)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,139103254290519),(2,139103656943703),(4,1338775222962880103470760982626308),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1033125766064871907334),(17,99143871166988698312605766),(18,139103522725975),(20,9334809195104806314071),(21,62871669684270893469147278),(29,71335183677961894102401192),(30,59243416400319521383055493),(32,23112503730049994148655120062320391930238932008984),(34,184100248574886902533577313351789391974496412806365317),(35,1463706163987136516),(40,1139503072822353984),(44,74357719601440902302318798),(45,9335092931777203462169),(47,139100368953408),(51,5132068668962635935038549425275028),(67,1139532766213562525),(68,1071984270166769830),(82,609123930057148818479163097175),(88,194070312574998),(90,1040433780048076967),(99,139101174259764),(100,1139537157682946135),(101,12101573063096387575833),(108,1062975421308903557),(112,207262304362518),(114,500950148459636122885829694159596789506065),(115,421967749017621098016838501415330152333316),(117,1139537711398584407),(118,869298644079050780),(119,8191345248066774179987),(120,4464621020428722692121),(125,8117414155484079988869),(138,8560329699374241439798),(140,756690509506289704),(142,14362542177),(144,61148078186314737718653025574493978728),(146,157158592496408229821908381268477127177596683709165566780180258951),(149,29233333421621720095776993062837737007006682857478),(150,4203844295499598862397144886908173201013342237),(152,689133764974657566),(157,968374537145335958),(167,10200981528),(168,76471531716578963471654967),(170,8412706209390170570900),(171,125908712800453),(178,6678405983749633261592),(184,75564874335441879278280851),(191,981886983952621719),(194,6678478041338234601497),(199,1040435979809628326),(201,70126220825223339737153670),(203,1139543212245655721),(204,14647106643980540108804),(213,418470887030793752442518601744),(218,4169432591648145350678),(244,89464680084040120937947153),(246,9335065932172423872669),(247,20871757886),(248,170981440626743),(258,421988520862419844761249509009149143736342),(261,10268639318),(271,810742502202318980),(272,1026915284316102788),(273,1026919682362613892),(282,421967749342159459622661945971799740268548),(283,10847144907794660253702),(284,10847144912193109417990),(286,59848285192545700758487175),(295,819750800968704134),(296,1035923583082487942),(297,1035927981531652230),(299,1657456611449176144),(300,4888615376302194322882468875739272),(308,23690420328),(310,1008912431551160473),(317,1806001728584532012),(322,761194658957279365),(323,1026924081684324520),(324,1080949679992610841),(325,102266259734690),(330,307041168638452088749129244700),(331,139100301500503),(332,76473007712841929665716393),(344,990907379897245849),(348,25635987503),(349,8412530502476195242009),(350,170427993677839),(352,1139534413736353961),(353,4464580493531110891545),(354,128452426897000134244352014),(356,1697904892637011993),(365,51509735024649541701219624858757201960),(367,125354527105048),(369,15089945617330784911409),(376,4169428079253095849992),(378,277330607695589446404865884176),(384,544992736429482071),(387,819740904289476662),(389,1085473625552068770),(420,13909313428480787251208),(423,104465886920854),(427,99517413433477),(431,1878035133500973082),(437,1108009767241474203),(438,7674552683927042113669),(439,1022421581635739802),(441,188022595969046),(448,307041168638452088749129302044),(450,9445602249538486378641),(454,65804249997893968773498326056115322921),(466,9298023808193998979227),(468,1135011022027219100),(470,89620667179033),(471,1396151622303997977),(476,9335083931726855446697),(479,869299743725289634),(487,9076662876011016405140),(492,7748727293939270622022410609287230),(494,13577884568688433569833),(495,636364051456599911014633447560),(502,80273342496835),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(512,1459221259950268420),(517,125358017388676),(522,125354929758238),(523,12027736550504854511622),(528,117661570228358),(529,126457663250566),(530,1080949680596918300),(538,1697904892637011999),(539,15053020595190753755202),(541,923326993851793540),(543,932334193106534532),(545,571983613184602626672055009305),(546,986377388634980484),(547,111225344837124888237309997),(548,65894242622850078675615876),(553,626470203877003327057821507648),(556,129661279064764051601522700),(570,1612350795985772631),(572,227056735150159),(573,7121298999747663904913),(588,5132043911068876561469307408482328),(590,72846488539946319787450513),(608,968373436358566035),(621,1031424932129874068),(632,2454451367321549030135030175965204),(634,125354124558468),(636,262472305979671133941301526556),(644,58337533764408135539343493),(645,689133216293068935),(646,6641535013599545688116),(652,1139540462795194525),(680,633893310309017318452102807710),(684,7674561686727914750087),(702,495453140528119846),(709,1031423831812808851),(723,1139536062198382749),(724,131956697137257),(726,5132043910160411255263722178682904),(738,99135754595085518851350553),(742,1035926878462746676),(743,1585329197751713884),(744,63475357754257671850197139),(745,227055661408278),(748,555404300915976843947222945646310935085122),(751,309519165997544756919495245870),(752,761192459464155256),(753,13429788191944442740780),(764,1135039063399170220),(775,131957436039342),(776,131407076245678),(784,5132071145447509560596825059434644),(788,51682885427231),(790,131957436039345),(803,1860034479222349849),(820,138555311210682),(849,1751936540138848260),(850,1134992876326625305),(852,1787965337157812228),(853,1153027620096827559),(854,126033025614159698469126149),(855,1823994134176776196),(856,1842008532686258180),(857,7748447747163028619411),(858,1878015339741216787),(859,23019110462),(860,31435871731111196889497625),(861,31133418915278655752429609),(862,1751958533056086060),(863,3547445),(864,227052842434582),(865,3514721),(866,3514641),(867,1769972931565568044),(868,14352044320389790793794),(869,80273342496821),(870,1026918033095172228),(871,3350805),(878,74357461319989076585472166),(879,3547417),(881,990895282786115731),(887,421967749281312230811706925688909971111940),(888,188022998622230),(889,3186983),(893,3350823),(896,3449129),(897,3481897),(899,3547433),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(905,1842030525603495980),(907,3252551),(911,170437120548886),(913,5192923329041268353362563037552806),(915,2548009),(916,1747451636101980164),(917,1396163716931985415),(919,3547447),(921,42540427871886547525338012640223707286),(923,292766964819296278),(924,2695489),(925,3547457),(926,62129319977047),(929,80273342496875),(931,756685010740740136),(934,4169428079251954999304),(935,3481929),(936,1616849446199934984),(939,864771401797632064),(940,14610298737421724516418),(941,1134987379439861884),(942,1080944183911415920),(943,963850593599782998),(944,819735405523927094),(945,1035908187637710950),(949,3449175),(951,123153355907097),(953,684627416702812184),(954,1153051809688305837),(956,1008886589873487968),(957,810728206269186100),(962,968378385771675798),(963,657604719426961424),(965,31435871654534059164729352),(966,495453140528382039),(967,3481959),(974,1040435979809554582),(978,3121521),(980,3481969),(981,508966136084504593),(983,8412530547011919970441),(987,119860593524856),(992,824242854582845560),(994,981885336094474395),(997,34156213156235533949059120),(998,8560329705973257527462),(1006,74357719601440902302130351),(1011,869296994543542434),(1012,463918594536169494),(1015,99136086640990143778201605),(1023,1031430430090764457),(1029,138554573168781),(1030,210560637919254),(1041,8781695141208258961583),(1047,42540427886744549075971878885528952982),(1052,1139514621720789020),(1057,711649014467035166),(1063,1153060605781213341),(1072,508963939410231334),(1074,1139543210634780829),(1076,74357498236005668575559814),(1078,188022327271455),(1082,99516809379987),(1087,15089828501747556081668),(1091,76473782543651417588211860),(1092,1031423831812767891),(1094,1585320401323090000),(1096,138003474841748),(1103,1040435979809603750),(1110,76472970819353782246613160),(1123,76169447826614099730939934),(1128,1491011),(1129,824258248953725061),(1145,7010605008561659625614),(1150,138553766936697),(1152,16913301625),(1153,262470492037476332793527459884),(1156,15302295673),(1157,1139511323186667673),(1158,1026919679208005684),(1159,9445602263833748193425),(1161,9445872482560169549986),(1163,80273342496888),(1165,1153027619761283217),(1169,8191286701271551254663),(1186,74357498236005667501957255),(1195,9076667379610442629270),(1199,188023401332823),(1200,1107989974220185750),(1202,210013029589023),(1203,108313439240333),(1204,869294245831483545),(1205,3383639),(1206,227059285286982),(1207,3800452665381587591190),(1208,3383607),(1209,154485544902678),(1210,210013230915615),(1211,170427993677865),(1212,131401304367238),(1213,1071984270166614182),(1214,210014305050686),(1215,66498963570875804693971084),(1217,9445872482559699771554),(1218,3383679),(1220,77380587593311188155621533),(1221,5838921759),(1222,8744567407048492089396),(1223,1153060609405583580),(1224,869299742987010207),(1225,3137913),(1226,116011228913830),(1228,210013029670967),(1229,84122639171612),(1230,135802303979668),(1231,59847953106113079178043527),(1234,227055460081686),(1235,84122639728692),(1236,9445872508951536042172),(1237,1153060608666992819),(1240,262470492037476332793191841836),(1241,103366241001619),(1242,12617949331),(1243,9445872513898734166197),(1246,1107989974219931795),(1247,140754468380829),(1248,4543789646985258791548028705710216),(1249,105015844151461),(1250,1040432131183337631),(1252,59546533321462762991394950),(1255,855784546259771542),(1257,3088705),(1258,3383655),(1259,1139534415481462938),(1260,106115489980583),(1262,67707742001203571594543246),(1263,9076816018191838306482),(1264,188022998622278),(1266,86871619936321),(1267,47833118138390),(1268,62129319952471),(1269,3449161),(1270,51681409032230),(1271,83572547723273),(1272,1031427681043259565),(1273,76171182117838041390874820),(1275,1139514621721690274),(1276,13614165527149926465544),(1277,3837346153530684653636),(1278,89464347885020807342129157),(1279,100617461989524),(1280,1139531116677685405),(1281,1139514621251829917),(1282,89464532510089730620424200),(1283,9076622342513583448217),(1286,3514711),(1287,2810167),(1288,584376917884796147473245946020),(1289,1153027620096893087),(1290,9335065917328345809041),(1291,391851654179504150),(1292,3514697),(1293,279805884528780543951089467400),(1294,9445602257235269116061),(1295,549700692145365843257385468049),(1296,117658348167263),(1299,103366375415972),(1300,60479448473670),(1303,12101573072442370629657),(1304,8117414171977157157004),(1305,12101573076292473503812),(1307,869298644079460514),(1308,851279847053607069),(1309,75566055071195379098968221),(1311,99517749108884),(1312,8523220018653901873302),(1313,864776896872185881),(1314,105563586043929),(1315,9335097462319832473764),(1317,436879402975092761),(1318,257506036793989630105254789128),(1320,8892168410377017901201),(1321,1044961022799282309),(1322,13577348635934931648592),(1323,7674638263315883761806),(1324,8892267487367984693388),(1325,999903581552361495),(1327,1126035161940942995),(1328,6567757048903082606739),(1329,100615985537171),(1333,1134992876326625345),(1334,113260906021007),(1335,72543814246061062355009672),(1336,9076870067985174544455),(1337,125359358943328),(1338,8117553784115361456276),(1339,188026622500934),(1340,76169411045732989051043988),(1341,10920940892388331929625),(1342,10920981424784978264089),(1343,79172890468361),(1344,1860043276791570457),(1345,9445602264933125603473),(1346,1040457421158686884),(1347,12101573076290661130248),(1348,8892267488468435869832),(1349,210014305050718),(1350,9445818439364976591007),(1351,8117414164280441471121),(1352,968374535333118072),(1353,869298644079460476),(1354,869298643609600157),(1356,1107994922022486151),(1357,131957435981998),(1358,8117414164280978415764),(1361,1107986125795147926),(1362,9445602261084499361949),(1363,13577312604388730921008),(1364,1135024764445753439),(1365,1139510222534189209),(1366,79172891058207),(1367,9445840957362778030255),(1368,9445602259984048185489),(1369,4169428079251955064849),(1371,1139543209829392546),(1372,7932915186250788618268),(1373,4464580488032411901977),(1374,85769960824863),(1375,1139548159779283132),(1376,860283745827127432),(1377,75564874335441879278280861),(1378,626464157218722869561510830228),(1380,9445872513900143747260),(1383,9076843046387410083975),(1385,124807187701924),(1386,1477288986652835848),(1387,12101573076290526978065),(1388,124806717800596),(1389,8892371100950437871782),(1391,8892344059559316725922),(1392,1008906378532282399),(1393,1040432131183132807),(1394,1153054008711487661),(1395,13208364209916567281702),(1396,86869472370743),(1397,8191210148874180280465),(1398,1031423832416747653),(1399,1108016912255041711),(1400,1107986125795221654),(1401,1040435979809603759),(1402,1040435979809628310),(1403,963870386419851397),(1405,999899734335545494),(1406,1153027619761283222),(1409,792725353370058887),(1410,9445602257235940229279),(1411,1139516821281816738),(1413,9076870068535266418886),(1414,869295344537821337),(1415,1130533264211607716),(1417,8486322015906839584791),(1418,7896021713497137275014),(1419,14094069163918753251368),(1421,103366241173637),(1422,77380587534764394274947234),(1424,12101573076292473487368),(1426,77380587534779238151790760),(1428,869296994543485073),(1429,14647012062339038109700),(1430,13208364209916567019561),(1431,13208377720715449131049),(1433,1139540462862303411),(1434,8892262976071775912072),(1435,210013029621815),(1436,4990067043843388858169645962961063),(1437,869296994543140880),(1438,1396149973036507155),(1439,968380035039142047),(1440,10921089541962360733732),(1442,170428262178854),(1443,108313439338637),(1444,125356540370998),(1446,103366375415956),(1447,13208337187766832390185),(1448,1720435537305067551),(1449,76473265944715673285705885),(1450,125358687854678),(1451,981897982156210240),(1452,1004420928095117432),(1453,105015575683230),(1454,6383334645262242160775),(1455,5679758047641222033877368202919940),(1456,170427993546777),(1457,1153027620096835647),(1459,9445872508951535780027),(1460,74357498236005668643004591),(1461,15301845112),(1462,16913301624),(1463,968361341193584760),(1464,9298127387684947132540),(1465,1139516820879220884),(1467,10920940888539839889433),(1469,1139516820879220900),(1472,9335083949869669654692),(1477,120960709066900),(1478,12101532530699875459097),(1479,108312969494662),(1480,12101532540045589946385),(1481,74357461157846294518423702),(1483,1026940575633997924),(1484,19932323944),(1485,968378385771700374),(1486,9297974246605583335548),(1487,4464580466589988847633),(1488,3088713),(1490,990910128676315293),(1493,8892262985418564313228),(1495,59847953106111429574983815),(1496,139100368961693),(1497,8892375605650314944687),(1498,981902380337037398),(1499,9445602263833748308143),(1500,10921224649951181832200),(1503,981897982155882520),(1504,227053312335894),(1505,9445872482560035274905),(1506,106115154485405),(1507,5132036482521614609736889760186520),(1508,89464348038150891455676424),(1509,9445818439365111021713),(1511,1139536611148849264),(1512,170980568129567),(1513,1153060609606557853),(1514,77380587593330983257620649),(1516,14610298741271156064322),(1517,45944641940083268456448024),(1519,9335137996365679403184),(1520,9076798001593969721415),(1521,99515802632220),(1522,126455112474729),(1523,869294244891959444),(1524,8892267488467496321164),(1526,238047958655001),(1527,896315842521899142),(1528,609136625549358428175966994566),(1529,8117490733720443977873),(1530,7674638264415529607308),(1531,8892267488468435869836),(1532,815249400767201437),(1533,6493970066010503446663),(1535,609139043400997663483308130470),(1536,846776247694688413),(1537,16980025501),(1539,936845489248256133),(1540,74356059200793093166407842),(1543,100616454529047),(1544,9335065917328211591316),(1546,9445872513900143747292),(1547,4787215711312213245700121644335272),(1549,855784546259615879),(1550,1585389670891225168),(1553,8892362075606959333524),(1554,67102504256082619969822873),(1555,9335178527112722612397),(1556,9335178522162772713645),(1557,120960977502356),(1559,8892375604550803300525),(1560,131952670613609),(1561,1085497268072390820),(1562,707149264204210309),(1563,1062977070912282820),(1567,1540287703718486038),(1568,74357424264358147300638888),(1569,732917933985560745725237952520),(1572,227054990180374),(1573,116010624778388),(1574,1035925232349929606),(1575,3837386685927330594824),(1576,1153060608667295932),(1578,1031424932129906845),(1580,139103053660280),(1581,1540278906014588953),(1582,8120721449),(1583,9224480049372071608498),(1584,8117513251720191443078),(1585,436896996973273110),(1586,1540287703248216083),(1588,99516138307731),(1590,9335137994716412084412),(1591,981889732597473426),(1592,25233924209),(1593,131956831363177),(1594,1139514613868953628),(1595,9445818456959444811921),(1596,9335137992517187502225),(1597,99517749035161),(1598,1031427680908943508),(1599,7932955736241568268438),(1601,1477255999693307972),(1602,1697914238821498888),(1603,86871083253857),(1607,9445872513898734166173),(1608,1139516820879220889),(1610,6641530511650326749316),(1612,1139548160517439645),(1614,702640711069302809),(1615,761192459732680849),(1618,74357461301979076927676551),(1619,9335137996365948010660),(1620,86871888560153),(1622,74357129229057803783684231),(1624,7121289985950399873183),(1626,633901773896568241688337932434),(1627,8117436686676624883860),(1630,1396163717603188761),(1632,1135039063399170237),(1633,8449626711987856973988),(1634,111225344864159681416273961),(1635,8892253978219175354504),(1636,170981642264638),(1637,20871848040),(1638,633901773933556344464017268898),(1640,10330568524683177787400),(1641,1031424932129702021),(1642,1031424932129742981),(1643,544992735355199510),(1646,1540282755445891091),(1647,188023401275414),(1649,15302656096),(1650,210013029638203),(1651,12101951383609444933640),(1652,15033409632),(1653,138553498476640),(1657,210014103625815),(1659,77380587593326033643094178),(1660,77380587633869427217891501),(1661,124809335308436),(1662,8053768216),(1663,74355690216362675346112632),(1667,34156213156237184156024880),(1668,13577312605488242499632),(1669,1720435537305329726),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,1153060608667254963),(1673,1067474069576982676),(1677,74357498236005668642668679),(1678,8560329705974398263431),(1679,990907379897245829),(1680,14610330274165867102252),(1683,9076870067985174806567),(1686,9076870068535266394247),(1687,609138438938087841873123393671),(1688,7121258459652959707260),(1691,1157564208629153856),(1692,227056735281214),(1693,17613609726801645310645872814238875652),(1694,89464975227449398050234376),(1695,5192905994554511962466671706652840),(1697,12101532543345400348740),(1700,135252682399907),(1701,1540282755446136851),(1704,1153045214564843677),(1706,227056064118871),(1708,188026622582871),(1710,135802303979684),(1711,10920940892388331913241),(1712,103366241173657),(1713,4464580496828169379881),(1714,126457663250599),(1716,1612350795918647383),(1717,1585329197751697495),(1718,279807395833728110513388732462),(1719,126457663250575),(1722,210014103412795),(1723,12101532530699741241369),(1724,85769960824897),(1725,227056735281246),(1726,14647106646730057334788),(1727,1819512527936544812),(1729,8117454704923425013893),(1731,76167972019532010070442038),(1732,67103426624814251014062222),(1733,1085497268072390852),(1734,1396163717401862163),(1735,76471790025011701868167220),(1736,9297875169613139968124),(1737,981897982156111924),(1738,855784545857036423),(1743,111225344837137533896237097),(1745,8892375604550803234985),(1746,12148039828),(1747,67706967156864590407270454),(1748,869295345544487036),(1750,111225344864159681416372293),(1754,1040457421158785193),(1756,6494042131301458346120),(1757,6420241645857945133211),(1758,626464157218677831915835392145),(1760,1031427681043259561),(1761,860288145685758111),(1764,5132011720999380514724000937722004),(1765,981897982155915292),(1767,9335065917327406284959),(1768,1477295583722504200),(1769,6287809447624055307756440889163798),(1776,131956831748201),(1781,824254950418931862),(1783,463918594066292761),(1784,9335137974922786513058),(1785,13577312604388730609711),(1786,77380144655278989490208930),(1787,100616253898804),(1788,824246153117728888),(1791,9076622342513583374484),(1793,74356280534697629862477956),(1794,9335097462319832473769),(1795,716156463525953656),(1796,74357830281905344559308966),(1797,1013429776952729720),(1798,86869472452637),(1799,1013432525396369528),(1801,72845455396146612670701710),(1803,79172891058201),(1804,752181411314696312),(1805,508963938336628744),(1808,89620667891809),(1809,85769960562713),(1810,9335043396581295685741),(1811,47833118335007),(1813,6678505071188846551193),(1814,810733701343641625),(1817,846776247426293908),(1818,815247201408360596),(1820,1013431426018943123),(1821,6530656365481761644561),(1825,9335137995816191828137),(1827,79172890796057),(1828,62871669742819887648219278),(1829,1112516666678870180),(1830,9297983259302731743356),(1831,66497967581804913314947220),(1832,76171182140351089174880404),(1833,5645361291824506896504),(1834,100066162311255),(1835,9076622340864584392851),(1836,8117553768172308562060),(1837,1008872294812803159),(1839,9482765930569507987520),(1840,86869472436311),(1845,86869472190489),(1848,117661570228367),(1850,28724551774),(1851,9076622340864584360083),(1852,15033630807),(1854,7674638263316420632718),(1856,6862963503626974257287),(1857,74357498236005667501695111),(1858,77380587377136757714043042),(1862,74357793388417197140197542),(1869,633901773564567400001813487778),(1870,5132071145749814730407088525484096),(1876,1008892084880941081),(1878,3800466176181140906025),(1879,67102135271651103913197710),(1891,100617462030469),(1893,76472970819338938034225314),(1895,10330568524684251570196),(1897,74357719601440902302277839),(1899,3210012722241680384020),(1900,4103505915361204218941152709762555478542778412),(1903,77380587593326032367927453),(1907,76471310414191926243500097),(1908,508963386433019926),(1909,85772108308545),(1910,83570937569345),(1911,1139536062601142440),(1912,77379554481075717401731192),(1914,10201342039),(1915,3023159),(1918,66498188942740944655122576),(1928,15301804085),(1929,15302295672),(1930,990895282651799685),(1933,8523265057398753345686),(1935,633901772789642017670159417489),(1940,123158188195865),(1941,135252212474006),(1942,25233924137),(1943,1459221261091119108),(1945,8523233532201361793186),(1947,8191286718314182787217),(1949,8301967182756440096913),(1950,62568921720526025079791752),(1951,1139536614974398628),(1953,1891562427138105370),(1954,6494015102006911402117),(1956,1044962122512277637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b2031c1851005 0x11e409581fb1c4a 0x1fec40d803f05da 0x18c76783dd0ee6) (w 0x1b7c38387a91b1a 0x1ec43dc873b0e5e 0x30c433083b10f7a 0xcec468815118da)) (q (w 0x37401284eb0a3a 0xa4085810d01f2 0x18e0018051052e 0x19741248aef1a5d) (w 0x20aa036c8070ee6 0x1b40e681d70886 0x942b0832d13ee 0x42c08680f9000a))) (q (q (w 0x4941ac406d852e 0x71c3fe8145105e 0x1fec32e8319049a 0x158440380410ee6) (w 0x2614085810d01f2 0x31b461886610f62 0x13ac014806300da 0x14740288005052e)) (q (w 0x2a8a020c003004a 0x2f8c415824d0cba 0x1cc0ae81d70222 0x1ef436f8041030a) (w 0x1b46368c310cc2 0xa406e810b00c6 0x14414b84eb0a3a 0xa600280250006)))) (q (q (q (w 0x7cc4008bb10759 0x14414b84eb0052 0x1746e840298006 0x2ac13b80bf0083) (w 0x2d1c0ea87e505f2 0xe7c41c89f7016a 0x9ca028c3fb0716 0xa2c567897b059a)) (q (w 0xc6c3ab8063816a 0x212a036c63f063a 0x25ac50c886d00a2 0x233c63887b10f76) (w 0x16f470284db00ce 0x17c14c8db50ac2 0x174090827280a3 0x1ea40ea8cd10fca))) (q (q (w 0x1ef43dc884b0dbe 0x233c2788c71077a 0x2d1c32682450cba 0x42c2618757105a) (w 0x1b402880dd01f2 0x23d42298e9d1012 0x65c12a857700be 0xa646da8e051e92)) (q (w 0x15bc2eb8f3f0a3a 0x13ac2de8561042a 0x940018029052e 0x1040154051800a) (w 0x1f5c16e80ab04ee 0x1cec50c81db07b6 0x389c3de87bb0ffa 0x16b43fd86610762))))) (q (q (q (q (w 0x1092020c39f06e2 0x191c3d8866103ae 0xe7c6da83fb0082 0x16f4702838b016a) (w 0xe7c4fb83070ac2 0xc6c03183f28083 0x19a02fc63f063a 0x133c26d86210082)) (q (w 0x1442758f3f0a3a 0x36d402f8003032e 0x3d247028297042a 0x942b080290b7a) (w 0x19743264063800a 0x17c2b786750082 0x16f470282151b6a 0x1dc13940418ac2))) (q (q (w 0xf6c0ed82dd0fae 0x19e33087bd0e76 0x19c1bd837505b5 0x1ee439787a91be6) (w 0x1fec33083b10f7a 0x95440b85ad0932 0x13c41444067842a 0x9542bb80670762)) (q (w 0xc1c12280dd0b7a 0x130c1f980411b82 0x65c03180f90216 0x175c79f8db51e92) (w 0x16f42b082150ade 0xc014829709d6 0x1060288005004a 0x2f3c40080f10229)))) (q (q (q (w 0x16f426780510082 0x94001802909d6 0x1a5447b4003800a 0x960018f12800b) (w 0x25244ac8e5f13d1 0xc7884029800a 0x14635e87188083 0x18e00188931785)) (q (w 0x23dc4df80031af1 0x9449a881d00c6 0x76441e40638006 0xc036c93500cf) (w 0x18e0318025137e 0x2072059c1df11ed 0xc773411583b2 0x22c435d88e11dda))) (q (q (w 0xa42088025126a 0x3aa2014c00300c6 0xa44a441219806 0x75c47b40298006) (w 0x13ac40e8125915a 0xa428e8003107a 0x1a32095c025137e 0x125c2ed870f1afe)) (q (w 0x331430c8cf30936 0x27543c787a30fa2 0x256417685fd1ad2 0x22c44a488f71bc2) (w 0x1a4c48a8951127e 0xc014812b0d2e 0x1fbc35885d88053 0x27ac3d485fb1a96)))))) (q (q (q (q (q (w 0x1e0c2c3896b130a 0x11c420e877d0f02 0x1a1427f8c591ad6 0x245c110803f0556) (w 0x24fc2d78951122a 0x4ae29a80031162 0x316442e817d0089 0x2c63086290a2a)) (q (w 0x1924325831d0256 0x3bbc4ce83390c8a 0x32444d38d6111c2 0x14d419280031126) (w 0x300c41e81150726 0xc49a89590d42 0x18c01485c9004a 0xc6018d78804b))) (q (q (w 0x9400280411196 0x96001893500c6 0x1060ef81e70fb1 0x20744df81251079) (w 0x9428e802901d6 0x11601284eb0006 0x20f2031cc031c45 0x3ac40e81d70b4e)) (q (w 0x11434b88f70052 0x942758003004a 0x23403286ac804b 0x11610483ff01d2) (w 0x1964a6849f04ad 0x2c2a046c10d15d9 0x9941f141258c0e 0x4b61148d3a8257)))) (q (q (q (w 0xa2a0a8c5b51a11 0xe0c1854185861a 0x65e5728a8d160a 0x22f20f5c00311d1) (w 0xb5c1e642018ca6 0x7dc0fc864c840f 0x8963318cb48413 0x8b61df8b930515)) (q (w 0x8b42f683970d0d 0x5dc06b84e50846 0x12dc112801301a6 0x12fc32f843d0882) (w 0x35c116842281a7 0x35e220801302ee 0x35c0bc83630e65 0x10f42708cf9077e))) (q (q (w 0x34c63c86630cbe 0x144434b89d70abe 0x50c65a40d38a86 0x275c33180d309ca) (w 0x150c28884bf0cbe 0x2ca474240d38d2e 0x1c8c63f40d78156 0x35c25b8a6d12f2)) (q (w 0x70427280530846 0x11040ba83c50292 0x14e25f865f087a 0x198c0298c8f01a5) (w 0x144434b855f13ae 0x197c33182090a86 0x194c4934053897e 0x14444db80d3917a))))) (q (q (q (q (w 0x14e34b866300a6 0x1fdc4ac82dd0e99 0xefc50a8ab707d2 0x1a5c449894900e6) (w 0x5d652d8c4e81af 0x3ac341839701ad 0x198c28889b702a6 0x22c206bc0530d2e)) (q (w 0x5de34b88931226 0x13ac40e40d781ae 0x14c00180d702f3 0x35e4898b1c80a7) (w 0xa606b80eb0051 0xf9206bc6971226 0x2dec1c9821b077e 0x124c24181748413))) (q (q (w 0x14c42a0855f10ba 0x25244ac89e900e6 0x2f1c1df81791bc2 0x3054341867f072e) (w 0xc28e8bd302ee 0x14c06b820901d6 0x2c1a029c6971226 0x1a5c3228639155e)) (q (w 0xf9c71d87f681af 0x25244ac83bf1e3e 0x1a1c63685f1103a 0x3ac001851d01ae) (w 0xa402986970412 0x224a014c6971226 0x2afa014c0290006 0xc5c35583510c72)))) (q (q (q (w 0x86c1df83e31d36 0x2dec18c83930d2e 0x3b2c3358da9142a 0x247a029c66b1b52) (w 0x139c49340d78cb2 0x14c27380d282eb 0xee410040538052 0x14c014817509ce)) (q (w 0x247c328892680a7 0x139c029802901a7 0x16440fa8f328053 0x13ac01440538ac2) (w 0x5d64c9868c8053 0x350a0bbc6530ef5 0x1a8434341798b3a 0x8261cb89908403))) (q (q (w 0x5c2112c3c50f09 0xc5a0b8c665070e 0x294a116c27f0506 0x1d1a12bc21d15b2) (w 0x1d743ad87631c86 0x193c3bd85a10b6e 0x976329866118e2 0x392132c64f0eb5)) (q (w 0x1e5c2f142898946 0x20c0b042978e26 0xa6e51b8e328533 0x219a14ec0031179) (w 0x7cc32786531a62 0x7dc63d42818502 0x179461942b783e6 0x7d400a8868859b))))))) (q (q (q (q (q (q (w 0x193c44b41f983f2 0x198216dc8790006 0x31ec433417582ea 0x224c0f981f70ca6) (w 0x128c3a842e59002 0xc1e2ef861685d3 0x3122193c47d0845 0xcb64c2897d181e)) (q (w 0xcd21a6c1e505c9 0x7cc00a81f717c6 0xd34140886e86eb 0x56c56a8b8a8503) (w 0xe44600415b81ba 0xa04710865310ce 0xd3443781f303ee 0x14602882f28503))) (q (q (w 0x224a1a6cd7b0ec5 0xedc34642818502 0xedc1dd8d6c86ef 0x21f21bcc68d14aa) (w 0x245c16d828109ce 0x3e00a8019001e 0x197c0a483c506b1 0xb6e0a48a1e8503)) (q (w 0x17f411385910ec5 0x1d8434683450bf6 0xfe427281110292 0xdee00783f707ea) (w 0x2efa1c3c65b0ec5 0x139c68681e509d2 0x3c21d843f088a 0x1a1c5208a028717)))) (q (q (q (w 0x139c686439d9a22 0x9540f182f28747 0x15b436385c70e36 0x185c5cb85d70526) (w 0x184c24f8d0906f2 0x11141f6874307f2 0x3c21d843f07e6 0x1ea43d889850bfa)) (q (w 0x1d8c2cd86610f72 0xeec29c8533122e 0x196c32f8761076e 0xe8c1c584e90ee6) (w 0x3c21d8445087e 0xde432d834c86f3 0x1d8c2cd86610f62 0x2caa1a6c9170cb6))) (q (q (w 0x8bc0398d7713fa 0x1c6c0f182f3036a 0x185c149870d0d8e 0x1ef4383849f1a12) (w 0x1ee43d487bb1432 0x1d0c1d185fd18e2 0x111421f838b07da 0x13a43b9800f0876)) (q (w 0xe8a0dac3bb076e 0x3c21d8445087e 0x56c295826485e7 0x11140ae81d91b96) (w 0x1b7c007843b087e 0x1eec50c849f0f7a 0x245c274877304ba 0xb9c01386ee86f3))))) (q (q (q (q (w 0x46c0898a7d04be 0x1d0c1db8379067a 0x1c1c397856307da 0x28640398b210f7a) (w 0x13a43b9825d0f76 0x25840bb411b922e 0xde63b089170222 0x52427f8c1d09c9)) (q (w 0x5740e7884302b6 0x127c08d876106f2 0xeac00783f707ea 0x1ef436f8073069a) (w 0x9743dd86c31432 0xbcc48b84e90ee6 0x46e2c985bd0e8e 0x16342c382d30c1d))) (q (q (w 0xb4c08d84f485a7 0xd3430983f907ea 0x1a2a08dc00f087e 0x1d8459f8843035e) (w 0x31c43d88985036a 0x111421f838b16ae 0x167c2fe800f0876 0x1edc08d87630e8e)) (q (w 0x3c21d8445087e 0x245c34b8264835f 0x111421f838b16ae 0x289a179c00f0876) (w 0xc6460483510256 0x4ac0da87608257 0x6bc48b859b05e6 0x111421f838b16ae)))) (q (q (q (w 0xd341d5800f0876 0x1e1a0d7c11b0ec6 0x210c0dacab103c6 0x2d5c0958761077a) (w 0x13a43b983ab0716 0x10fc0d78d0d069a 0x4ae00784450876 0x1dcc1c581b516ad)) (q (w 0x10fc0d78d0d09d2 0x210c00784450876 0xe4c33441b5877a 0x310469f864d0506) (w 0x4ac0da87610632 0xe2c5ab83f707f2 0x3c21d8445087e 0x46e08d834d0756))) (q (q (w 0x11ea095c1cf1085 0x1a6c3c383930cca 0xe2c5ab861303c6 0x343427487730756) (w 0x111421d843f035e 0xfe4326811b001e 0x6d6007834d07ee 0x78c1c9847b0f0d)) (q (w 0x46c0da831b0d36 0xeac1c58b570c26 0x6bc68684e90ee6 0x3c222843b087e) (w 0x111421f87b702ee 0x1a3a08dc00f0876 0x270c1f54177901a 0x99448b41af87ca)))))) (q (q (q (q (q (w 0xdec2c98cca836b 0x210c3b1865b0b0e 0x14c429d85fb0bfa 0xfd41fc868f0d1a) (w 0x245c2738d0d0236 0x3c222843f0876 0x166c16987628237 0xfd41fc86130b26)) (q (w 0x166c1c3800f087e 0x261408d42f3922e 0xbcc48b86610f62 0x99600182648237) (w 0x344c2b982a71539 0x46c1328bb4854f 0x3c222843b087e 0x13ec00d4265922e))) (q (q (w 0xbce2b084190c9a 0xd3663484bd06d5 0x207a1bcc24104dd 0x1d7a1bdc0030c9e) (w 0x4921c3c07b00ea 0x120c05d41258832 0x179c2b6438b8186 0xeb617e8a948747)) (q (w 0xece1178411142d 0x31fa1dac27d0c1d 0x297c121828b06d2 0x196c0a18bb30642) (w 0xf360398bc88773 0x2fc21eac64501b5 0x145c00843d79d06 0x143c61543dd8a52)))) (q (q (q (w 0xfbe2db8d5e87db 0x69a1f8c2a9168d 0x1a6a1d2c1a1074a 0xf841f2831b0616) (w 0xff61c8896907f3 0x55a1ffc44d0801 0x110429744338a96 0x2c08744438872)) (q (w 0x114e274880488a3 0x1a3a22dc64f1199 0x364a22ec25f067a 0xeb4487446382da) (w 0xa7422d43ad954a 0xbfc5838e9a88cf 0x11de0b5819e88e3 0x362a092c65b0249))) (q (q (w 0x211a23cc1570bce 0x20140a08485839e 0x5cc1ea84fc890f 0x132426281570a96) (w 0x363c22d43d58972 0x12541ea8484892b 0x121c09285a10b56 0x164c68e8f490ef6)) (q (w 0x16c446485b71132 0x201448685cd0ac2 0x139c45f448789d2 0x14ac34d4487890e) (w 0x4440ae815b070a 0x1ef436f849f10ce 0x73c42381e5116e 0x286403981d91052))))) (q (q (q (q (w 0x121c63888990f76 0x201427388bf1192 0xed460b415b89d2 0x2fc581845f0b22) (w 0x349c53e43b58ac2 0x29c1da82dd0c5a 0x133407b81090ef6 0x15546c984ff012e)) (q (w 0x1394298854b0a9a 0x764423882902b6 0x1f8420683fb039e 0x1ea40728a2f1642) (w 0x1ee43838a190d86 0x1cc63887bd0f76 0x196c24384b91132 0x127c27488050ac2))) (q (q (w 0x39646484e7117e 0x196c26e8b390b19 0x364a0adc5bd0ac2 0x8c191844b13be) (w 0x1a8c2c4873f016a 0x295403480610bf6 0x1ee450c87a9085e 0x158c24388b90f76)) (q (w 0x103406288c9093e 0x15b42eb8a850422 0x196c272841907aa 0x73c42381410972) (w 0x201427388bf02b6 0x34747a4877b09d2 0x198407285bd0ac2 0x5041ea4023890e)))) (q (q (q (w 0x1844ba884680c3 0x158c27388bf092a 0x261409286130aee 0xee445a86610f62) (w 0x368c68e8f490ef6 0x219c2b080230b76 0x193c4c640b5890e 0x184c2b085630076)) (q (w 0xee05a80230b76 0x139c0308485117d 0x158401d85e90ada 0xee01185bb024a) (w 0x184c2bb85630929 0xa3c15c870c80c3 0x97c45a83770e2e 0x9342fd841704c2))) (q (q (w 0x2b6c2c38473044e 0x107c039842d1aee 0xfec204877b007e 0x1c1c4c28a1900c2) (w 0x19843de87b10f76 0x196c2bb84cf118a 0x226401d85bb0ac2 0x8e2438023016a)) (q (w 0x197c272403b88a6 0x76422940618292 0x147441480b5917e 0x232c22d829d0a56) (w 0x152c2a68d92818b 0x56e0a0877a81cb 0x392214ec69508e1 0x33da1dac2fd0156)))))))) (q (q (q (q (q (q (q (w 0x16ec09243b98d2a 0xf56084850c824b 0x28ea0adc14702b5 0x4c22844178a2e) (w 0x8f46dd81ba88a3 0x8f60a380a716ba 0x2a5405583c70381 0x2e2c4e481e5116e)) (q (w 0x22fc274880510ce 0x2ea229c3d509ce 0x22dc0d0830f0362 0x114c0ad81e5011e) (w 0x139c45f84e9100a 0x6c6433823d07aa 0x1f840e78847018a 0x1034218805d1722))) (q (q (w 0x28646bb88990852 0x139c45f86610f76 0x13a440288cb090e 0x22fc27488051c5a) (w 0x139c05a423d89ce 0x10a628b8e58816b 0x2f4062847d0361 0x1742148d93015a)) (q (w 0x73c423806f0fc2 0x139c45f84e9100a 0x6c2229c0b51052 0x5a40cd877b0836) (w 0x56c02e80ad0376 0x201403787e1011e 0x145c5c5419b89d2 0x211c229819b1b26)))) (q (q (q (w 0x22fc2748805039e 0x20a411e83fb09ce 0x118c0dd419b816a 0x6c40a380a70836) (w 0x1f840cd84c707aa 0x73c423805d00de 0x139c45f84e9100a 0x1dea037c0b51052)) (q (w 0x26445ae80951e8a 0x2b40dd81c102d2 0xc3c31c84171b26 0x103445b87e109ca) (w 0x10bc0f281e30222 0x12e4433806f02ba 0x211c50c87bd0dbe 0x121c33087bb039e))) (q (q (w 0x22fc46584e9100a 0x1be05a882909ce 0x2b40e083ab067d 0x105c4618d93045e) (w 0x139445a86390cb6 0x10343f0811100c2 0x1cc5c681e302ba 0x2d4414806f1132)) (q (w 0x201425c81cf108e 0x1ef436f872f09d2 0x22fc33087bb1432 0x1be465848709ce) (w 0xc2c4c880951755 0x704248816b040e 0x197c27184df0376 0x17405e419b815a))))) (q (q (q (q (w 0x4440ad815d011e 0x6165fb81848363 0x106c3bd808f180e 0x6ec272816902d6) (w 0x219c056819b0362 0x1b7c27488050972 0x232c24386610f7a 0x6c60d881ba8337)) (q (w 0xf5414580950851 0x199c0d880a70156 0x66c6c9816d082e 0x13a440284b910ce) (w 0x121c33087bd0dbe 0x127c46484931196 0x22fc03784a10fc2 0x13a44028e2d09ce))) (q (q (w 0x201424284e7117e 0x1be27388bf09d2 0x23c214838b1b25 0x37418781d91052) (w 0x73c423815b00fa 0x201427388bf00de 0x384330419b89d2 0xd1459e800881c3)) (q (w 0x2eac1cc869a8013 0x6fc0b58b2908f6 0x364c05680090756 0x20a40478429070a) (w 0x1f840cd889903b2 0x7c07088b703c6 0x211c030815b116a 0x22e408884e1039e)))) (q (q (q (w 0x13a440284b910ce 0x19843de872f01ba 0x121c27388bf00de 0x2b423140099196) (w 0x69a070c1c1037a 0x264404a8395018a 0x22dc423882901c2 0x219c0f281cf03b2)) (q (w 0x13a440281e30fc2 0x139c45f806f01ba 0xe6422d40098012 0x25c0f281a7116e) (w 0x232c243826880df 0x8e0118908818b 0x22fc27484851009 0x25f446440e189ce))) (q (q (w 0x61405f415b9186 0x5ac1d5815b0962 0x51c05381bb0382 0x1ba0adc09710ce) (w 0x1ec44c2815b07aa 0x121c27488050cc2 0x14a446584e7117e 0x8c00480b51052)) (q (w 0x232c274880501c2 0x240f187e08013 0x139c45f84e9100a 0x22fc0e788048013) (w 0x2a52011c4e909ce 0xf5404b81a717ee 0x29c05f406f90ce 0x20a2037c06f016b)))))) (q (q (q (q (q (w 0x76446688b710ca 0x127c464864f03ca 0x139c45f84e9100a 0x8c42380e51196) (w 0xc5403740e18012 0x28c2037c0970962 0x56e17e8b29152a 0x56c0d281b707c1)) (q (w 0xec461418590ce 0x233432a8a8b1182 0x1bc464818518ea 0x13fc45b8829012e) (w 0x3842aa81e503b2 0x2614011884701ca 0x78c3f086610f62 0x121c0048531018a))) (q (q (w 0x201427388cb117e 0x10245c5400989d2 0xee16b860e8047 0x1be59483c111e5) (w 0x316407837b1039 0x24e202809308dd 0x92441182d706b1 0xd845a640e18cba)) (q (w 0x39406a8af481cb 0x33457a40d181a2 0x19341b28369169a 0xc642b0865d01a2) (w 0x3460eb881c819b 0xabc06ac0f9066d 0x924145821b0ade 0x33400c83190ac2)))) (q (q (q (w 0x39418c8e7681cb 0xabc19b41858cba 0xa2a0cdc21b0ade 0x16240c2819b15de) (w 0x197400c80cd01ca 0x24a200cc3190ac2 0xe8c00b40cd8c9e 0xda432684bb02ae)) (q (w 0x1614210805706b2 0x2ecc617828b0632 0x181c32e81f90ac2 0x93410e81b481cb) (w 0x15c452983f2830b 0x66c2f281848337 0x64072858d049a 0x15b432e81f90ac2))) (q (q (w 0x1634126819b171e 0x7e400c856101ca 0x8740cd40e58cba 0x16242c3824d07ea) (w 0x19740fc80190ac2 0x6c6132875c830b 0x2a6a0dac19b043a 0x9343e6805701c2)) (q (w 0x6418c8561036a 0x3940c2865d03f2 0xd2412e40e1830a 0x89c03989170b6e) (w 0xfd42748adb0ee6 0x7ec10a821d0e8e 0x38400c819b036a 0x321479640198ac2))))) (q (q (q (q (w 0x62072c0730b6e 0x107c4a24019801e 0x158407080190cba 0x386327895a8033) (w 0x10f41b485ef0cd1 0x66e735881c830b 0x193c47c41f991ee 0x642c1818e847b)) (q (w 0x8742038572831f 0xd541e2814c84bb 0xc6432e889f1532 0x1d1443f84d6829b) (w 0xfbc5c6802707fe 0x1eec383896b1432 0x39433087bd0f62 0x395c701426985da))) (q (q (w 0x6ea1a4c31919aa 0x249a1b4c16d0a8a 0xe16451880f01ca 0xd6402b813f07e9) (w 0xc6410e821b1b86 0x38600180e08747 0xf5600c85bb12b2 0x26d444f83c3146d)) (q (w 0x24920a6c319029a 0xf5600c85bb07aa 0x26141ed82ed162d 0x19843de87b10e76) (w 0xd441d583cb0336 0xd242de85930632 0x6400785830cba 0xf6a1f7c37107aa)))) (q (q (q (w 0x10b21f9c66113a6 0x22c403983db0e72 0x4621edc3f3103a 0x15cc1fd83db05da) (w 0xd84145821b055e 0xfbc51c818f0756 0x16f42c9856106e2 0x160c32e8349081a)) (q (w 0x4661ea8019001e 0x63e001864f1165 0x642de82ed1162 0x103453b436187aa) (w 0x164c33087b112d6 0xdf43fd43db8032 0x9a662e8269103e 0xe8c13181590ff9))) (q (q (w 0x9a4085833703f6 0xfcc26b84d3035a 0x63c1ed83590756 0x1ef43d8870712d6) (w 0xc642b180030cc2 0xd2420685bd0b26 0x197400c800f0b06 0x5661b0811907aa)) (q (w 0xd240a683a303f1 0x6400785830cba 0xcdc0858e22835b 0x4640ac881d035a) (w 0x160c32e83490632 0x2d7a08cc019001e 0x8e4003804303ae 0x1bcc3678619057e))))))) (q (q (q (q (q (q (w 0x15cc39f87450bae 0x2e340fd802707fe 0x28643d48a7d1abe 0x1eec3dc86df0e0e) (w 0x1cc1fd86610f7a 0x203c493838505da 0x158c19d81191146 0x164c19285610aee)) (q (w 0x19741a4840d0b7a 0xf5400c800f0b06 0x23dc0f5823c800f 0xd240a680070087) (w 0x197400c800f0b06 0x13cc2348010800f 0x5ea08cc02301b2 0x13342b985290746))) (q (q (w 0xbcc27d8403030a 0x50c634834d18fe 0x2fbc326811907ea 0x1c20f84190972) (w 0xc642b0865d0b06 0x19a2003c019001e 0x12e420184cd0a4e 0x14ac100411989f6)) (q (w 0x5ec1d085f116e6 0x122c2a680530cd2 0x13ec27381190036 0x50c634834d09ca) (w 0x193400380190b76 0x19742b083190972 0x46e08d875c8233 0x19cc0a6c4691981)))) (q (q (q (w 0x8c10e80d9066e 0x31fc245803a82b3 0x52c12684e50b22 0x4340ac417b8cba) (w 0x46c07c811882b3 0x12e4326817b02b2 0x16ec18c85610cba 0x14a08cc0070032)) (q (w 0xe0c51b805395de 0xc6432e8b4d147e 0xa2a08dc007001e 0x26d451f836500a6) (w 0x3e4003800f0632 0x14e2b0865d14be 0x27c20acc21b1985 0x20f20bdc3bf146e))) (q (q (w 0x7940eb89351aa2 0x12040ba80630d3a 0x5ec021803b0916 0x3c2c983ab05ae) (w 0x9342c885fb0b76 0x46400385610cba 0x73441040078032 0xc6400383508087)) (q (w 0x464062865d049a 0x18e09c8ae2800f 0x334a003c319000e 0x16ec00381b1021a) (w 0x6c2003c0530032 0x2e0200cc0f5020e 0x55c2b640538436 0x46632b895c818b))))) (q (q (q (q (w 0x245a0b2c0f902c9 0x3622081c0f30206 0x5d611683170596 0x61621c843d0a9d) (w 0x992099c1330a15 0xce410e8333063a 0x7e60b581be835b 0x273a064c5770191)) (q (w 0x4140b242018786 0x8b613f850882cb 0x89211cc10d04ad 0xf040b842258292) (w 0x5ee1e1817a82e3 0x260a11ec00f1999 0x14940f641f583ea 0x95e34a898883db))) (q (q (w 0x1712134c5cb052d 0x167423a42978b4a 0xb2e6d28dfe857f 0xf320cbc699032d) (w 0x167462742f38b4a 0x17e0fb805e8693 0x8120fbc5b50719 0x95414442058882)) (q (w 0xd362d0894a8513 0x6c21b0c5b112b5 0x5b40b483658022 0xe162db88b286fb) (w 0x2121c6c3bf06a1 0xce2006c00d0026 0x2540d243a38202 0xf562598be8879b)))) (q (q (q (w 0x20fa1edca031931 0xffc21640c98192 0xec43f443ef885e 0xfd6117886087e7) (w 0xd1653e87270689 0x2a9a023c04707dd 0x144c27e43ef8b3e 0x1f9c13843ff82da)) (q (w 0x2332203c2150ffe 0x105e3298901042a 0x24a220dc1cf10bd 0x58408881370de2) (w 0x4de08087b112d6 0x1ec229c1e70ff1 0x74c42f4137826e 0x118e2fd8d0688b7))) (q (q (w 0x23e2238c12f1b0d 0x13ac49b826d03be 0xc643d74473907e 0x7743fc411b8236) (w 0x384c23580be88eb 0x10bc1fd84930562 0xb446aa8749085a 0x1a6c4a5834f0822)) (q (w 0x246c08d817b0a6a 0x1741c2889711c6 0xbf418e87af097a 0x1ec3ad89b51526) (w 0x24dc0b0847500ea 0x46e41f847309d6 0x264405581850381 0x124c4c5885f076a)))))) (q (q (q (q (q (w 0x10be54984cf112e 0x15541fd84ff0561 0x1eec50c86c30862 0x264457542b18cc2) (w 0xac4298853710be 0x28fc549811b085e 0x1d6c25e831d136a 0x17423a807b00ea)) (q (w 0x13ac49b838502c2 0x2574239883f112e 0xac623a883e8237 0x89c2c886230d35) (w 0x19843de872f0686 0x10840c982b11562 0xe1426788970886 0x192431f800b126e))) (q (q (w 0x238c45983b31296 0x102447e41938632 0x192c58a8193099a 0x64e0058111099e) (w 0x64c158c08d1201 0x64e275811b08e6 0x217c4c5847111c5 0x257408d81931b22)) (q (w 0x64e53588f88237 0x12f4359816908b5 0x23e422980750eb6 0xb0c49b41938326) (w 0x10be5498a268587 0x10c61c284350cc1 0x58221ac4eb126d 0x4dc6c881938326)))) (q (q (q (w 0x22cc2188f2d10be 0xf4c2748929020a 0x64a09bc95d086a 0x64e21a8105050a) (w 0x64a142ca6b0869 0x24a421a896b1ab2 0xa1409b83d309d2 0xcd411c805e8327)) (q (w 0x164c1a68561150a 0x1ec43308901082e 0x4dc71a827d0326 0x17e4ae8105050a) (w 0x17ec4f08a711295 0xcfc6858d55044e 0x26141fe85350756 0x1ef43d8872f12d6))) (q (q (w 0x25a431f86491e5a 0x23e4136811b1166 0x154c082889700be 0x13a4494895d086a) (w 0x225c503845a80bf 0x10d447c805f11c6 0x252c1a68300826f 0x13a449481370cba)) (q (w 0x257421a805f11c6 0x238c18c8969026f 0x46c09b405f80be 0x414274892900be) (w 0x46e18c813a80bf 0x8043ad804b06f1 0x4ee2958ba4826f 0x29620c9c30d14a1))))) (q (q (q (q (w 0x242334201812a 0x13412940099196 0x186c149805084a7 0x12246b740518c2e) (w 0xa4e1ef8a36850b 0x118425a847f1245 0x29c03a80c10176 0x30423080a280eb)) (q (w 0xc0613e82fd1582 0xe4c14e82870615 0x26a459242878622 0x21e414383ea86f3) (w 0x22143c3930d2a 0xe4c00443df946e 0x10bc07c81368727 0x1ffc3f384db1d8e))) (q (q (w 0x26d45ce4137912e 0xa6e44b8a370536 0x105c09b8abb11c5 0xd3402f881f1202) (w 0x4de001894b0822 0x225c09b85bd080d 0x8fc14d43fd8006 0xff4480429b848a)) (q (w 0x4de09b80030536 0xe1403984110f15 0x7ec02f881f1166 0x9344a58227085e) (w 0x26d418c8b1b0eb6 0x231a126c897146e 0xa6e471885f1c9a 0x28dc58d824d038a)))) (q (q (q (w 0x2f1441f8319112e 0x93602f881f11c6 0x24040468cd70535 0x238c18c834f0222) (w 0xff65cc825e8537 0x17c40f80731165 0x101c11383fc880f 0xff61c288b303f6)) (q (w 0xcd2203c0f91739 0xc64123840707fa 0xe1412683c30536 0x76449b424791c6) (w 0x91e123895c849b 0xaec14dc4e7126d 0x207c5b8808d07fb 0x105e494831900be))) (q (q (w 0x105c5cd817b07f9 0x225c47182471252 0x91e02f881f1166 0x105e40f84e70499) (w 0x10be085883f00be 0x207c2178ed71251 0x3b5a217c0dd00be 0xeac21744318756)) (q (w 0xce410d83fc885f 0x225c1e38991146e 0x217c267805f103e 0x17c40f842f038a) (w 0x86c4c8841a885f 0x42c49b83390576 0x10bc076883f09ce 0x17c40f8897099e))))))))) (q (q (q (q (q (q (q (q (w 0x28dc10d83388837 0x225c55483c71322 0x10bc06e8430885f 0x1cb4506890109aa) (w 0x106c494811f0682 0x22cc1d5805f103e 0x16ec0a6441b848e 0x8e406c80230672)) (q (w 0x24a44a583fd043a 0xd0419f811f045e 0x8d20a6c05f103e 0xd0c14783b70226) (w 0x1cc11782f31a7a 0xad466085bb1296 0xce468f8a9308d2 0x874204823901b2))) (q (q (w 0x1cbc383814d1202 0x1d6c00f86610f7a 0x2554324864b063a 0x101c02f881f1232) (w 0xa4a0a6c2b10227 0x1fe442f8a830ab6 0x7640ea81c5126e 0x3b402f881f112e)) (q (w 0x17c0a6875b001a 0xe1420d81130666 0x53620388b3048e 0x1fe442f8b291b71) (w 0xfc444b81d5038a 0x1d6c25e84cd001a 0x3b402f881f011a 0x2a4c19a83910706)))) (q (q (q (w 0x91c1c281130666 0x24040a684071166 0x24dc08586a4801b 0x207a089c05f103e) (w 0xcca0a6c05f049a 0x225c0a680ed07f2 0x44e20d84e70226 0x17c40f83850585)) (q (w 0x14f435481f6829b 0x13541db80df01c6 0x25ac3d483411d9e 0x1ec43dc872f0dbe) (w 0x256c3308e1b0f7a 0x24644aa885f032e 0x207c039811f112e 0x22cc0a681c500be))) (q (q (w 0x24a4006803f070a 0x17c40f82470226 0x1fe438381e8801b 0xc2c59487bd12b6) (w 0x207c44b83e10cc2 0xce418d81fb00be 0x3b441f810b0666 0xe14459841b001a)) (q (w 0x44e5a282f4801b 0x5362b085bb185d 0xf3a11ac3b706bd 0x145c53a42478c7a) (w 0xc244c881f8849b 0x3dc0d841f99652 0x2cac5ec40f78212 0xac65e88b608527))))) (q (q (q (q (w 0xb12161c54507fd 0xaf430182330572 0x194c00442338776 0x6f424681b8857b) (w 0x52c0a181b0858b 0x134025834e8287 0xcfe5e2800885eb 0x3649481370019)) (q (w 0xe8a09bc05f103d 0xc49042198432 0xe16001891c86bf 0x7021d1c003123d) (w 0x79440f43cf80ae 0xfe60eb883087e3 0x99678a86e304c9 0x13921e1c3c315e5))) (q (q (w 0x221fec4190a9a 0x28e40d342bb8576 0x35618e80d487ff 0x101e004810b17cd) (w 0x2220dcb1b0011 0xcac34243338666 0x198c28a84bb18be 0x10c60088448885f)) (q (w 0x28a21ac2ed0e6d 0xa8e06080bd0546 0x144c1b2c01706c9 0xd92221c5231c72) (w 0x23c25b43658036 0xdf6005837d0342 0x22090c1210011 0x5c21844499806)))) (q (q (q (w 0x114e5f687d48863 0x21d222dc6c90e51 0x75c64e446781f2 0x64e0c98c0688d7) (w 0xcc2238c3910011 0x2b0a239c21b071e 0xe461c8831b0782 0x9921e0c45316a1)) (q (w 0x114e29480971606 0xf9223ac18f1145 0xaf223dc3e91be2 0x301c04242bd9806) (w 0x13c19344858182 0xa1404a8a570176 0x101421481548177 0xf740478b8b0046))) (q (q (w 0xa16085800882ab 0xc9e2f281571b15 0x2207ec0fd0011 0x42c1ff431d863a) (w 0x180415c861a8217 0x10442d08aba87bb 0xe6e1cd800887ff 0x22106c20d0011)) (q (w 0xcc4004440592d2 0xcd619a80088663 0x221abc3570011 0xe0c004448792c2) (w 0xe3e1c780088707 0x22082c1050011 0xce40044337866e 0x43e192810e8673)))))) (q (q (q (q (q (w 0x22083c1070011 0x3e400440f581ea 0x406080800881f3 0x22086c10d0011) (w 0xc6400442138426 0xcae19580088633 0x2218dc31b0011 0x85400443898712)) (q (w 0x86e10d8008842b 0x87a10ec21d0011 0xc94111421f864a 0xcbe19780088447) (w 0x221cfc39f0011 0x28e4004448d944e 0x125e4ff8008892b 0x2224cca3f0011))) (q (q (w 0x2bc400444a594f2 0x130e5768008896f 0x22268ca830011 0x2b6400444d395a6) (w 0xea619283a889af 0x22260c4c10011 0x2c5400444dd91a6 0x1386444800889bf)) (q (w 0x22271c7af0011 0x2dcc00444f19736 0x13d65bd800889e7 0x2227dcba50011) (w 0x3b400444fd969a 0x141e5fc800881db 0x22284cbe30011 0x2ae4004450b9562)))) (q (q (q (w 0x143e62a80088a1b 0x22288cc7d0011 0x26dc0044513996e 0x148e35980088a43) (w 0x2226dc4db0011 0x267400445258b16 0x9b613680088a5b 0x22297c9bf0011)) (q (w 0x357400445339a3e 0x14e666a80088a6f 0x2229dc90b0011 0x369c00442cb8596) (w 0x151657a80088a87 0x222aacc250011 0x26cc004455b9846 0x15de6e080088abf))) (q (q (w 0x22160c2c10011 0x2b7c00445799822 0x161671580088b07 0x222c5caab0011) (w 0xc9402d458f9ac2 0x1656508800880b7 0x22102c2050011 0x8e400440d981b2)) (q (w 0x65e0cb80088473 0x2215bc2b70011 0xc94075437586ea 0x165e1928c9481d7) (w 0x221d2c3250749 0x5ec004459b936a 0x97612e800882f7 0x220dac1b50011))))) (q (q (q (q (w 0x594004415982b2 0x6600c800882cb 0x22192c32508a1 0x23400441ad835a) (w 0x14e0298008811b 0x22003c0070011 0x17c004411b8236 0x4ee09d800880bf)) (q (w 0x22228cc4b0011 0xa1c0044137826e 0x360068008850f 0x22123c2470011) (w 0x86400440d581aa 0xde61bc80088433 0x220a6c14d0011 0x119c004442f885e))) (q (q (w 0x11ce239800888cf 0x221c8c3910011 0x12c406140098216 0x167e72a89268217) (w 0x21422d0c1d91061 0xb4406045a3838a 0xf7a168c495058e 0x11a42b943b5876a)) (q (w 0x100c325832b099a 0xbfc5d582988657 0xa2c05183a70f6e 0x148c1b1816902e6) (w 0x28e48b88931c0e 0x5ce49f85390f81 0x25741df8655069e 0x89c18c84f30932)))) (q (q (q (w 0x16945a7857f11c2 0x77c47b826d1162 0x1e3c20889351126 0x73447b42998eda) (w 0xb7e16f881c85ff 0xd8e49b84e71251 0x12121d3c63f0669 0x7f450244698966)) (q (w 0x13ce34a847a890b 0x9b2291c4491251 0xbf41f0457f89d6 0x1c0c3dc8c7085fb) (w 0xbbc03885b304c6 0x249414380cc8b4f 0x41419c81fb0b4e 0x193c291428791d2))) (q (q (w 0xe1c05482fd0602 0xa2c10582870fd6 0x87410d831b0ebe 0x21e419c83330b36) (w 0x23a42bf88a3020a 0x54c3278cfc8417 0x82c1c98929050f 0x824546420b91d2)) (q (w 0x20c2104c69508f6 0xc7453042fd83be 0x4143af8131070f 0x74c48e447b90a2) (w 0x2e7a291c20b09d6 0x4cc3f585b705d6 0x166c0fd821d0ebe 0x249c10581050672))))))) (q (q (q (q (q (q (w 0x4cc23d82fc85d7 0x13ac48e81e70fd6 0x21441058105043a 0x13ac0f3891c85fb) (w 0x1d7c099847b8fd6 0x19f4066457f90a2 0x15fc20480d90a66 0x135c2288335063a)) (q (w 0x41449382eb05fa 0x17e2066c8510416 0x14cc2ad82af0cfa 0xcac228840901b2) (w 0xabe10a84d7066a 0xabc0988c9f08f5 0x41406688a30a22 0xe12066c5230416))) (q (q (w 0x12ec21841318a3a 0xe14675420b897a 0xbae1258e08855f 0x1ac217ec17b069d) (w 0x50c278432b99ba 0x11ee2f781188863 0x2fca23ac4e708e9 0x2e845c844f18a52)) (q (w 0xe6478a45118cc2 0xaf445945238a56 0x10bc16642bd8c9e 0x11d40ec88a4885f) (w 0x200a15ec2bd104e 0x63c45182bd09d2 0x127c52a418f9162 0x1ec44c283dc857b)))) (q (q (q (w 0xcda1eec7b90f52 0x30fc4934475843a 0x156e273880e8a67 0x224c6e781ed1951) (w 0x20744a48def031e 0x139c329892701d6 0x4142bc41ed89d6 0x3b4a063c1ed018e)) (q (w 0x9406944818902 0xb0462885f10aff 0x1a5c0f6839309ce 0xd942f7857e8b4f) (w 0xf9c78f81750a92 0x3c27385a71322 0x198c1c98c510a5e 0xb0434b851d0a42))) (q (q (w 0x1a5c160837903da 0x5d628e81ed0726 0x31c40785a31061 0x5d40f686970a5e) (w 0x31c0018ae8818f 0x20f2063c4e702ea 0x1124711417583aa 0x34c001881d11ee)) (q (w 0x32f20f6c0c709d6 0xb064ac83b11992 0x13643fb853118ed 0x32f43968a0d03c2) (w 0x47c20882c10d26 0x13ac075881d1292 0x23dc0f680d70a3a 0x35e0f68653018e))))) (q (q (q (q (w 0xdb20f6c11f07e5 0x5a42a7891708fe 0x5b60dc81c102da 0x245a160c0810049) (w 0x37ac24a855f0836 0xd966ca83191126 0xd946fc810709b9 0x1f403b891686cb)) (q (w 0x4240aa436d831e 0x20040a7817a8213 0x193c40e414f85be 0xde62bb818e82ab) (w 0x2f521f9c4c70d05 0x235211ecc15047a 0xd02263c0c70052 0x14c463c41ef83de))) (q (q (w 0x7844c287eb1332 0x13ac40786610f62 0x2d5411e818f0b6e 0x23a4349851d11aa) (w 0x3345aa423d898e 0x63a26ec4e9124e 0x1384495452184f2 0x13862db85ab031e)) (q (w 0x10c22bbc4710671 0x193c02f443182f6 0xcca2d1c3930aff 0x8540c745a78c92) (w 0x15de07e85768b57 0x216a10cc38f0431 0x9e22d6c83b0392 0x149410a85c10bc2)))) (q (q (q (w 0x9e60ee87f6842b 0xfac1f2831b1385 0x702202c577080a 0xed40c981851c0e) (w 0xe0c23884dd099e 0x134434d83df0156 0x28a0c2c3931126 0x12c4315820b0472)) (q (w 0x269c09981850956 0x2cec268869b042a 0xe0c4c885530fee 0x20f2051c3931126) (w 0x64e238818583ba 0x25740c980a316d5 0x245a051c393071e 0x8644d381330b36))) (q (q (w 0x64e44983151962 0x9b409981ad0049 0x64c4ac869b134e 0x13742a988930a16) (w 0x11240c240258146 0x2daa012c0250fee 0x1a6c1858cb10436 0x224c2c7831b035e)) (q (w 0x944ae85530672 0x17c3278025926a 0x9601284dd0006 0x21720c9c00309b9) (w 0x64c49a81ad957a 0x16b4499419380be 0x21744b288e08417 0x35ac282883c842b)))))) (q (q (q (q (q (w 0x14d410a87d30d86 0x64c105893509ba 0x64e0c9864f09fa 0x11240c9869b0809) (w 0x193c2cf41938326 0x17c27e84dd099e 0x64c19c81f30af2 0x64c27580248327)) (q (w 0x10440bb88da8327 0x257c589420b89b2 0x1a3c3e7876b0416 0x214a105c4cf1442) (w 0x16ec704421595c2 0x8844ec82150416 0xf841d58b5b07a2 0x163c165831b0616))) (q (q (w 0x169c296815f04da 0xbc012819303e6 0xf5a0afc4dd0672 0x2d6c10582210b76) (w 0xc2c02b83e10756 0xc6c26f8af7042a 0x584136858f09fa 0x1374267802502be)) (q (w 0xce40f985a70a5a 0x85426e40258326 0x6bc18d833282bf 0xce40c980250d32) (w 0x164c61b8948804b 0x64e12d8263045e 0x92051c0a31269 0x13ac0af41af8b46)))) (q (q (q (w 0x9423881ac82bf 0xe4c02f864f02be 0x6bc051415f804a 0x28e01284eb02be) (w 0x11c441e829913c1 0xf7c1e189490822 0x28c18c8025056e 0x6bc49a84dd035e)) (q (w 0x19540b98afc82bf 0x941ef839300be 0x39820b9c0a31bee 0x136c2ab89e90aaa) (w 0x160c4ac894909ba 0xc6401283df0786 0x5cc051815f1bee 0x941c9805f16d6))) (q (q (w 0x941c9805f0c9e 0x1e603c818e804b 0x19b2012c1050049 0x120c05b40a38f92) (w 0x9f4184822d0186 0x9d40c740b780f6 0x15342a58d0c82bf 0x16742d8894882e7)) (q (w 0xd4411d8494835b 0x1ff20d7c3191a92 0x1fea0f9c1d7038e 0x2042021c1f30086) (w 0x7ce4f28853039a 0x82e0ef81d31041 0x8567758ea91021 0x12640fd8dc31885))))) (q (q (q (q (w 0x1ef43838319092e 0x88679685b70433 0x370a116c53b0afd 0x96e18c82f50932) (w 0x4d408889e710b9 0x210a136c13d124e 0x15fa13ac77903a6 0x9b409e81d3070a)) (q (w 0x14e4136841509d6 0x4d409c812f04ea 0x76c419412f89d6 0x12dc2c280410fda) (w 0x58403d802f074e 0x13ac0a982e50202 0x17443bc402f825e 0x3f40b0824704b6))) (q (q (w 0x3cb2020c15305ca 0x1de402e84e10432 0x63c0a982e504b6 0x1fb40b08c9f126a) (w 0xbc020883303b6 0x41427583d3025e 0x266a017c4eb10a6 0x88441e404183be)) (q (w 0xcec10581ab031e 0x79c0ef815305ca 0xbc020816100ba 0x40611680fd825e) (w 0x96c1e580ab02d9 0x141c080885d0fee 0x54c172831909d2 0x1040b081e709d6)))) (q (q (q (w 0xbe07e812f005e 0x20cc29d8ce900bd 0x13ac01781c703a6 0x1061bd855a805f) (w 0x73401781a903e6 0x193c224885e81fb 0x51460d40fd81fa 0x13341d383cb171e)) (q (w 0xa141ba850714c6 0x18f40c083190a3e 0x4be1bd880e8203 0x5c0ca84af0ab1) (w 0xd2c0268f3b0372 0x29c31e86390586 0x40608080fc8273 0x19843de870716ed))) (q (q (w 0xd440c78be5044e 0x27141e581fb035e 0xdd428383350666 0xbc18c812f050a) (w 0x139c08080fd0302 0x3cac25b850681fb 0x7cc18c865f0292 0xaba080c02f01fa)) (q (w 0xbc080812f03ca 0x3bb449a40fd81fa 0xdf2080c02f01fa 0xf5425484af0886) (w 0x2ac083808f180e 0x4f423481b0827b 0x4fc0a2823b058e 0x138c05e413f8156)))))))) (q (q (q (q (q (q (w 0xd9408384c3011e 0x18e41618df91c16 0x2ac09f8351132a 0x141a05ec3190796) (w 0x66c05e800f0632 0x2f601780fd0202 0x41e07e802f1039 0x3f405e813f9c8e)) (q (w 0x4fe07e813e817b 0xbd470780970ab1 0x29c1008dc3143e 0x1eda0b6c4b31126) (w 0x9441618bf7012e 0x3cec1b286390c7a 0x12cc2438545069e 0x157c48b41ab82da))) (q (q (w 0xf2c6e1849506ae 0x224c0b681ab035f 0x6ae44981ae82db 0x31342e8813d122d) (w 0xd3c1b2863d04a2 0x640d584870a8a 0xb44296401982da 0x121c1a782f50272)) (q (w 0x295c36683308273 0x370c24a850f16ba 0xda470581390796 0x224c00c800b014e) (w 0x4fc08381cd10ba 0xc6407e8101017a 0x2f6068883c8033 0x26405f89c30919)))) (q (q (q (w 0x31bc0dd85491b96 0x546e181450026 0x39f2009c0a70792 0x1341aa8537053e) (w 0xc64009843d0546 0x546e181450016 0x34e43d84013814e 0x346259883b18e2)) (q (w 0x4c15082ad017d 0x11ac41b80a701a2 0x370c1d5821503ae 0x51418c8ae3002a) (w 0x10401780190086 0x2f40178019042a 0x322009c02f0032 0x75c41b88310c9e))) (q (q (w 0x121c32f80bd025e 0xc640a28ae30026 0x4e01780190086 0x121a00ac0031061) (w 0x20fc00a865f0292 0xbc00c80430c9e 0x1424252404383ae 0x75c02184e7002a)) (q (w 0x6410a83d30632 0x8540208013005e 0x6405e802f0032 0x193c09b4013805e) (w 0x5a407a81a28033 0x10600188d4805f 0x13e2021cb0f0d09 0x31c3b040c9889e))))) (q (q (q (q (w 0x95c09540d18052 0x3443bc800f0362 0x76400e40f58eb6 0x1d6c068877901ea) (w 0x2efc3658024803b 0x10ec222843f003a 0xc48b401d801e 0x1d6c274875f01a3)) (q (w 0x346068875a81eb 0x1de407a81e50ee5 0x1d7c00e875709ce 0x54c02d401d81a2) (w 0x346191817080b7 0x11e207ac54702e5 0xc641c640fd8872 0x2e00580b68203))) (q (q (w 0x6d205bc5990f19 0xb541804107801e 0x4be23883b48257 0x286a073c20301cd) (w 0xc0c0c741398b6a 0x4fe182818e827b 0x63a0b6c20f031d 0xbdc0c74171841a)) (q (w 0x6ae187818e82e7 0x63a0d7c311031d 0x16f40c741b58b82 0x71e2df818e8377) (w 0x63a0edc313031d 0xbe40c741f385f6 0x836135818e8417 0x63a040c081031d)))) (q (q (q (w 0x1f40c7407f80fe 0x1de03b818e80fb 0x63a107c213031d 0x8fc0c742138476) (w 0x886122818e8433 0x63a116c243031d 0x85c0c742118422 0x8ee133818e842f)) (q (w 0x63a11fc241031d 0x9bc0c7424184e2 0x91613b818e8487 0x93a0c7c273031d) (w 0x954128424784aa 0x87e12a821e849f 0xc5a111c2550445 0x9542e3425184aa))) (q (q (w 0x20e12a808284b7 0xa22042c2550109 0x5ec24342558c26 0x76327801c84cf) (w 0x245a135c5ab0ae1 0x8b42c6401d803a 0x9be0da857084db 0x9b2138c1b504d5)) (q (w 0x8b41a7426d8cba 0x8d47a181f684e7 0x62c0c180df0d52 0x7de19d88d101c6) (w 0x23da085c1db0215 0x7740f3883d0732 0x179c201857484eb 0x6bc34c863684ef)))))) (q (q (q (q (q (w 0x9dc32985aa8513 0x249214cc5b70b26 0x139c2d8829901c2 0x108402b879c81c3) (w 0x16aa02bc26d077e 0x15c42da85ef0232 0x3f42b089590ada 0x3842018593087a)) (q (w 0xb6416b81c284db 0x18dc30880cf0aae 0x76c08785970c62 0x78442e87f7012e) (w 0x207421c88f705fe 0x33ec14480cf895a 0x11bc10b85ab018a 0x256425682770bce))) (q (q (w 0x9b44a481ad0b4a 0x10f421c859301c2 0x386275851b0806 0x6bc34c81b50c6d) (w 0x190433f8118821f 0x9b634b81188387 0x9de3fb8a7f150d 0x10e4062826d0385)) (q (w 0xa26236851b087a 0xafc3fb8a7f05d1 0x11b428d81c28533 0x84458285508387) (w 0x10e40e18573041a 0x100c2738893087a 0xa2423684610a36 0x11ec23741c384da)))) (q (q (q (w 0x83628d8403095e 0x47c113834f11c1 0x17f41a485810222 0x21744c889490822) (w 0x104414c426d9502 0x179c08742899292 0x1dc060410f895a 0x5cc04f801d0152)) (q (w 0x2341ef847101f2 0x192426984d708e6 0x11bc0e185ab0ae6 0x2a644984030a36) (w 0x10f40548e0b0511 0x249c275881d01c2 0x2a6087895909ce 0x128c3a489d504d9))) (q (q (w 0x224c3fb8a7f04ee 0x13320e1c9490822 0x1dc00e84bd01f2 0x6ac10680c300fa) (w 0x17bc40585f30386 0x43c4ac80a908be 0x100c273892701c2 0x2a6275881d0a36)) (q (w 0x70417e80a7049d 0x150442e8df915f6 0x1344046855713d2 0x37bc47088930632) (w 0x43e4a484eb103a 0x43a05ac15b0169 0xefc014895d0cae 0x20746f788e11126))))) (q (q (q (q (w 0x139c493894909d6 0x11ec725810082b7 0x7a453e81fb044e 0x9dc17787530e0e) (w 0x256412d815b0fee 0x224c07085e70be6 0x2a46f788e10822 0x249c4a484eb103a)) (q (w 0x7a20adc40309ce 0x1d4c2ba870703f6 0x1fdc309827704b6 0x87c19f809e8387) (w 0xdbc6fa420d806a 0xcc04f819d032a 0xefc106857319f6 0x2740ba40338d32))) (q (q (w 0x2564256846f0066 0x224c07087f70386 0x2a46f788e10822 0x249c4a484eb103a) (w 0x56c28d840309ce 0xd641d4824e8067 0x160c2cb83e7064a 0x192467d8699062a)) (q (w 0x15d42b9825b0c76 0x256204ec02909d6 0x27410f8583021e 0x11bc04b8099077e) (w 0x56c01984af0126 0x224c0548def11c2 0x146c20184e7124e 0xce4a484eb103a)))) (q (q (w 0x11bc049c0970179 0xcc47b851b0806 0x11a04cc4af09d6 0x29ec1318231004e) (w 0x10443b5870118ca 0x2522023c29700e6 0x11a04ec95907de 0x1e9c04e404793d6)) (q (w 0x179c4ac82ed008e 0x3842b180990bae 0x207401988f7122a 0x139c493894909d6) (w 0x23dc275881d1c8e 0x998066 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,16979533911),(2,1157564208629350464),(3,127008962437172),(4,8117351107838344265780),(5,58337054081508224680427653),(6,9298122889581065871412),(7,163),(8,119860593524869),(9,12281454644),(10,1139528363938881564),(11,119860593524871),(12,138546585698328),(13,119860593524883),(14,9798992004),(16,1033125766064871907334),(17,1031445275376517253),(18,12953264180),(20,139103321989303),(21,62871669684270893469147278),(23,8117414156583860068404),(25,8486533721929878610040),(29,131957436039359),(30,59243416400319521383055493),(32,1139528365683712054),(33,76473265985273360310304932),(34,15385039450175134900229),(35,8539151965799054203319869654769689),(40,500914421684389411279827512961182669799440),(41,9335083949869669654580),(43,38552297673994586739347457191703756840),(44,74357719601440902302318798),(45,1139537705156648985),(47,138548733771828),(48,8191322758108935544991),(49,1040432131183157383),(50,1657456611449176161),(51,85769960824857),(54,123155772276761),(55,477898356109135971996419629198),(58,594278925196851023244053061767),(59,79723788034088),(60,84121834545192),(62,79723788017704),(63,84121834528808),(64,84122371432488),(65,648593671881523241),(66,684622468900487209),(67,1139532766213562525),(68,1071984270166769830),(70,125906027847732),(73,7563849697088332824641),(76,8486533721929878011945),(81,1927609367239819324),(82,609123930057148818479163097175),(88,194070312574998),(89,105561170124829),(90,4462645154196358469107155039518855),(91,495452590638350423),(93,8486398587000874836113),(94,85772108496961),(98,8707908163813708087502),(99,139103321989175),(100,262472305979671135590703185948),(101,12101573063096387575833),(102,1031441972680376372),(103,180359169769884943896847881868767066154650230323585064),(104,1139516821147476115),(105,15302574166),(106,103365100068916),(107,1139536065151549495),(108,1062975421308510260),(112,125909182554217),(114,544974042382540825),(115,51509734987502575441508606129801043986),(117,1139537709519003701),(118,869298640253255708),(119,8191345248066774179987),(120,4464621020428722692121),(122,1004420928095117408),(123,131951932645510),(124,10000425012),(125,8117414155484079988869),(126,1085494519159013581),(128,74356059173765447081541684),(129,84122639843448),(130,10268876852),(131,72544109497576520995094580),(132,7933027780640057204869),(133,8892253961175604199464),(134,10000310324),(137,51509856729003732233087007804929392656),(138,83570937569309),(140,16912416821),(141,968374536339898420),(142,14362542177),(144,9335061360394484744217),(146,1085494519158989007),(149,58337718240857721156993156),(150,2150098843603716459575852614696964),(151,515044718680813022298518986804),(152,1139532216121892960),(153,716156463324733575),(155,138546787024920),(156,34155733378734739530481672),(157,1139528916379344948),(158,106114751766568),(159,97318390079528),(161,1080982120351064196),(166,1085494519158644788),(167,869299743725125656),(168,13577312605487772336169),(170,10201571352),(171,125908712800453),(172,8449626711987856973876),(175,1044926384022028328),(178,81922609283096),(182,95118829854760),(184,95118829191208),(185,106114751782952),(187,51681207705622),(188,12101573075742046683204),(189,8449478085502699847732),(191,981886983952621719),(194,85769960824849),(199,8560081975006121230376),(201,49186223059744128876992497575864336392),(203,8892344059557907259444),(204,14647106643980540108804),(205,86871620124737),(213,106114751537192),(214,15435964521),(215,132504104607784),(216,131951194325124),(218,132506789388328),(221,128108608659496),(227,132506789404712),(237,132503030603816),(244,89464680084040120937947153),(245,1139528366354800704),(246,463918594737496089),(247,60477300727830),(248,170981440626743),(249,132503030849576),(250,1153060605781213351),(251,314319406581551241961446133450133964282480627672064006),(252,549703714644382320567417708686),(256,8892267487368790024334),(258,51512270585850958307759349847665573910),(259,1076465876877131958),(260,1139543209829220511),(261,97318524297256),(263,90718635196456),(264,125905692565544),(265,100617059360808),(266,123155772538945),(267,125905155432488),(268,127005338427432),(269,125905692565556),(270,125905155432500),(271,774709854475821097),(272,127004801294376),(273,1026911433608568873),(274,968380035039117471),(278,127005875298344),(281,15681453008141989371951),(282,1878034033922203674),(283,10847144907794660253702),(284,127558717841460),(285,91820295004200),(286,76473450434696399421382742),(287,100616522227752),(288,1044931881714614312),(289,792724804889280552),(290,1044931881714384936),(291,819750800901324841),(294,986391683158745236),(296,8855234388183684874281),(297,1035927981531652233),(298,911223011752752159998190362641),(299,9335137974920974426269),(300,4888615376302194322882468875739272),(302,8707894651364148551732),(306,66497856770734981546819697),(307,74357387384380797488382004),(308,37480722248663321169739820),(309,8560320698773867495464),(311,8892362092100640342056),(312,8892362092100639424552),(313,1040435979809374248),(314,1139514617627418641),(315,99137230411186905348096025),(316,79172891058205),(317,1806001728584532012),(320,7932969247040450379935),(322,10537312308),(323,10268680278),(325,102266259734690),(329,2150175607069490846926199471661060),(330,307041168638452088749129244700),(331,12101528030948404568089),(333,138552894521440),(334,9335137994714264248482),(337,62871669594184056575164548),(339,69219342092158518741409940),(343,123159664599136),(344,53330005188633),(348,25635987503),(349,8412152194057900466201),(350,13577348635934931648609),(351,196820165517399),(352,9335079406134445023319),(354,932349587141902486),(356,1697904892637011993),(358,1139543212379906212),(361,74357793388417197140459718),(365,549710363957796167558068674705),(367,15302066200),(369,15089945617330784911409),(373,74357830281905344559308935),(376,4169428079253095849992),(377,10920936392636995239961),(378,104465886683271),(382,69218124440399974285623348),(387,500916415587240220985275169935878724730926),(396,12282388532),(397,12550823988),(398,12013690932),(403,9335137995816192131278),(405,1012738318761397850972459417604),(406,124828343131201107447701574),(407,103914923008052),(408,103366039732276),(411,846774597487591476),(412,103365100077108),(415,106115154288692),(418,279793189258058012312113192982),(422,1135033558257049705),(423,104465886920854),(431,1139537163924217958),(432,1135039055815188585),(433,138546787385430),(437,1108009767241474203),(438,657605269384003624),(441,188022595969046),(443,210014103363639),(444,1031427681042202664),(448,307041168638452088749129302044),(451,5866771763054439981108),(452,103916399468596),(453,932341889620869256),(455,106115557072948),(456,9224241334397867106356),(457,139101174472756),(461,103915459944500),(462,42540427899124553931712959405897261206),(463,139100905775156),(465,1139536064412590180),(466,623988277804234892915739033653),(467,135800693096500),(470,9445602261083559796881),(471,1396151622303997977),(473,463918594066292758),(476,9335137989766461898914),(479,869299743725289634),(480,495449289015943193),(481,1040437629077045423),(486,8117414164280441520273),(487,8191250689517163757703),(492,7748727293939270622022410609287230),(493,9335178530957926088861),(494,1697919188905623599),(495,869298643609600052),(502,123709756571796),(503,13577312604388663361577),(504,1134990677303369793),(505,1153060609606516885),(506,4169432591648615227433),(507,950348591616016516),(508,963856087936147481),(510,74357461270451130555687062),(511,544992185599582233),(512,1459221259950268420),(515,106113879220276),(517,125358017388676),(522,125354929758238),(523,1135025313798914077),(525,103366039478324),(528,117661570228358),(529,126457663250566),(530,1080949680596918300),(532,986375740105851020),(535,626472017708702338842227335220),(536,594280437793124716511207915572),(537,8449613206687204286623),(538,4169256927623177904150),(539,15053020595190753755202),(547,111225344837124888237309997),(548,16979828788),(552,116009483796532),(553,507612242114533902785096851569),(556,129661279064764051601522700),(557,262473514794756239832709087236),(558,7748613360533734592657328120717320),(561,72237487154562445416579120),(563,11007057972),(568,106115556941876),(569,1031430429486719028),(570,8449455560355388366900),(571,6936818032266821402764),(573,1067479019526488117),(576,9076843046387410673871),(578,89464532510094128935411720),(586,851275997957562420),(587,100616321007668),(590,72846488539946319787450513),(608,968361341596360756),(611,1139534415145738326),(617,124807187562548),(632,923341288241266833),(633,1139543209829449890),(634,1139516820879081524),(637,990910128676118580),(643,801736402056486964),(644,81922609283100),(646,7932780077155946315804),(648,4464580493529835577361),(649,8117436673482283974708),(652,1139540462795194525),(656,1044931881580167208),(657,1139516819134095493),(663,140754468184116),(665,12618536782715201241110),(667,135802303840308),(669,1139511321576022068),(673,67706967008232606685118516),(684,7674561686727914750087),(702,495453140528119846),(705,8892344059559316570164),(709,1139500876215558196),(714,584376917884796147473044504628),(717,12617670708),(720,963856088674517017),(724,131956697137257),(725,125905154768936),(743,1585329197751713884),(745,227055661408278),(751,309519165997544756919495245870),(764,1135039063399170220),(775,131957436039342),(790,131957436039345),(803,1860034479222349849),(849,1751936540138848260),(855,1823994134176776196),(858,1878015339741216787),(859,23019110462),(860,31435871731111196889497625),(863,3547445),(864,227052842434582),(865,3514721),(866,3514641),(868,14352044320389790793794),(869,80273342496821),(878,74357461319989076585472166),(879,3547417),(881,990895282786115731),(888,188022998622230),(893,3350823),(897,3481897),(899,3547433),(903,14942340130748496445506),(904,1819512527466643500),(911,170437120548886),(916,1747451636101980164),(917,1396163716931985415),(919,3547447),(926,62129319977047),(935,3481929),(940,14610298737421724516418),(949,3449175),(951,123153355907097),(954,1153051809688305837),(978,3121521),(980,3481969),(981,508966136084504593),(987,119860593524856),(992,824242854582845560),(994,981885336094474395),(997,34156213156235533949059120),(1006,74357719601440902302130351),(1029,138554573168781),(1063,1153060605781213341),(1078,188022327271455),(1091,76473782543651417588211860),(1094,1585320401323090000),(1096,138003474841748),(1128,1491011),(1145,7010605008561659625614),(1153,262470492037476332793527459884),(1163,80273342496888),(1195,9076667379610442629270),(1199,188023401332823),(1203,108313439240333),(1205,3383639),(1206,227059285286982),(1207,3800452665381587591190),(1208,3383607),(1209,154485544902678),(1210,210013230915615),(1211,170427993677865),(1214,210014305050686),(1215,66498963570875804693971084),(1218,3383679),(1221,5838921759),(1223,1153060609405583580),(1224,869299742987010207),(1231,59847953106113079178043527),(1234,227055460081686),(1236,9445872508951536042172),(1237,1153060608666992819),(1240,262470492037476332793191841836),(1246,1107989974219931795),(1248,4543789646985258791548028705710216),(1258,3383655),(1262,67707742001203571594543246),(1263,9076816018191838306482),(1268,62129319952471),(1269,3449161),(1270,51681409032230),(1271,83572547723273),(1273,76171182117838041390874820),(1276,13614165527149926465544),(1277,3837346153530684653636),(1280,1139531116677685405),(1281,1139514621251829917),(1286,3514711),(1287,2810167),(1289,1153027620096893087),(1292,3514697),(1294,9445602257235269116061),(1295,549700692145365843257385468049),(1300,60479448473670),(1303,12101573072442370629657),(1305,12101573076292473503812),(1313,864776896872185881),(1314,105563586043929),(1315,9335097462319832473764),(1317,436879402975092761),(1318,257506036793989630105254789128),(1321,1044961022799282309),(1329,100615985537171),(1335,72543814246061062355009672),(1337,125359358943328),(1342,10920981424784978264089),(1343,79172890468361),(1348,8892267488468435869832),(1351,8117414164280441471121),(1352,968374535333118072),(1362,9445602261084499361949),(1366,79172891058207),(1369,4169428079251955064849),(1371,1139543209829392546),(1374,85769960824863),(1378,626464157218722869561510830228),(1380,9445872513900143747260),(1383,9076843046387410083975),(1387,12101573076290526978065),(1389,8892371100950437871782),(1395,13208364209916567281702),(1411,1139516821281816738),(1414,869295344537821337),(1424,12101573076292473487368),(1428,869296994543485073),(1430,13208364209916567019561),(1431,13208377720715449131049),(1433,1139540462862303411),(1434,8892262976071775912072),(1435,210013029621815),(1437,869296994543140880),(1440,10921089541962360733732),(1444,125356540370998),(1449,76473265944715673285705885),(1450,125358687854678),(1452,1004420928095117432),(1457,1153027620096835647),(1459,9445872508951535780027),(1460,74357498236005668643004591),(1461,15301845112),(1462,16913301624),(1463,968361341193584760),(1464,9298127387684947132540),(1477,120960709066900),(1478,12101532530699875459097),(1479,108312969494662),(1493,8892262985418564313228),(1495,59847953106111429574983815),(1499,9445602263833748308143),(1500,10921224649951181832200),(1504,227053312335894),(1509,9445818439365111021713),(1517,45944641940083268456448024),(1519,9335137996365679403184),(1520,9076798001593969721415),(1530,7674638264415529607308),(1533,6493970066010503446663),(1535,609139043400997663483308130470),(1539,936845489248256133),(1555,9335178527112722612397),(1556,9335178522162772713645),(1562,707149264204210309),(1580,139103053660280),(1581,1540278906014588953),(1583,9224480049372071608498),(1585,436896996973273110),(1592,25233924209),(1593,131956831363177),(1594,1139514613868953628),(1595,9445818456959444811921),(1596,9335137992517187502225),(1601,1477255999693307972),(1603,86871083253857),(1612,1139548160517439645),(1618,74357461301979076927676551),(1619,9335137996365948010660),(1622,74357129229057803783684231),(1632,1135039063399170237),(1635,8892253978219175354504),(1640,10330568524683177787400),(1647,188023401275414),(1649,15302656096),(1650,210013029638203),(1651,12101951383609444933640),(1661,124809335308436),(1662,8053768216),(1663,74355690216362675346112632),(1671,262470492037476332790507159556),(1672,1153060608667254963),(1673,1067474069576982676),(1677,74357498236005668642668679),(1680,14610330274165867102252),(1686,9076870068535266394247),(1691,1157564208629153856),(1694,89464975227449398050234376),(1701,1540282755446136851),(1706,227056064118871),(1711,10920940892388331913241),(1713,4464580496828169379881),(1714,126457663250599),(1717,1585329197751697495),(1722,210014103412795),(1723,12101532530699741241369),(1724,85769960824897),(1725,227056735281246),(1726,14647106646730057334788),(1727,1819512527936544812),(1729,8117454704923425013893),(1733,1085497268072390852),(1743,111225344837137533896237097),(1750,111225344864159681416372293),(1756,6494042131301458346120),(1758,626464157218677831915835392145),(1761,860288145685758111),(1764,5132011720999380514724000937722004),(1769,6287809447624055307756440889163798),(1783,463918594066292761),(1788,824246153117728888),(1795,716156463525953656),(1796,74357830281905344559308966),(1797,1013429776952729720),(1798,86869472452637),(1799,1013432525396369528),(1803,79172891058201),(1804,752181411314696312),(1805,508963938336628744),(1827,79172890796057),(1831,66497967581804913314947220),(1832,76171182140351089174880404),(1833,5645361291824506896504),(1837,1008872294812803159),(1848,117661570228367),(1850,28724551774),(1852,15033630807),(1856,6862963503626974257287),(1862,74357793388417197140197542),(1878,3800466176181140906025),(1879,67102135271651103913197710),(1895,10330568524684251570196),(1900,4103505915361204218941152709762555478542778412),(1903,77380587593326032367927453),(1908,508963386433019926),(1912,77379554481075717401731192),(1914,10201342039),(1915,3023159),(1918,66498188942740944655122576),(1928,15301804085),(1933,8523265057398753345686),(1940,123158188195865),(1942,25233924137),(1943,1459221261091119108),(1947,8191286718314182787217),(1950,62568921720526025079791752),(1951,1139536614974398628),(1953,1891562427138105370)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33ec10b80cf0b55 0x6d423780c50aea 0x10f421c84ad0bce 0xcc28d840309d6) (w 0x24c3fb409d8132 0x23dc275881d03c2 0x382c72340938066 0x2a4049846e8153)) (q (w 0x13ac40e803311ee 0x24e21e851b0806 0x287a067c4510999 0x43e47085310222) (w 0x337a0adc285034d 0x224c62d895f021e 0x82c5fa410f8822 0x7843fb86570012))) (q (q (w 0x202c4ae80bd0336 0x10f405480930bde 0x23dc275881d1126 0xcc28d809d0132) (w 0x31423d826a8013 0x462019c4390376 0x2fa02dc81d00b6 0x16a024c0c30092)) (q (w 0x24273892709d6 0x10f4201803280b7 0x2d400e40338ac2 0x7fc195409394c6) (w 0x8a44d884370a62 0xd6c70d83730382 0x2cec0258a7d1abe 0x29c2ac899105ba)))) (q (q (q (w 0x1c0c3fb885d0092 0x23dc0ea81c512d6 0x20f436c86db007e 0xa14767801d017a) (w 0x224c4a880dd01f2 0x207408f8073122a 0x156442e4099821a 0x2760ea81c50fee)) (q (w 0x11c42ac8e4711ed 0x27441e81a712fe 0x8742b3801d159e 0x1334067863d097a) (w 0x112c2f7880b0132 0x10f407e8959124e 0x384275881d0066 0x1c470856102b2))) (q (q (w 0x100c273800900b6 0x439440998a36 0x2b5c15a8e1b0d92 0x286414583730172) (w 0x1c141c8896b0d8a 0x7a447b885d0dfa 0x78417784a30396 0xa1404b88910fee)) (q (w 0x224c4a885630896 0x10f407e8959122a 0x564070803300e6 0x16c00388e1023e) (w 0x139c49384eb103a 0x242b0857303f6 0x146c04c846f0116 0x18b406040018806))))) (q (q (q (q (w 0x70402a804b0b22 0x316c26a840d0a62 0x7da02ac0a7023e 0x1ea4767808b831a) (w 0x1da43b6876b0dbe 0xfdc01f80550ee2 0x357a01fc63d097a 0xf8436d82dd0e06)) (q (w 0x133406e832f1d9e 0x21744c88e1b007e 0x20f404f88f7038a 0x254421c8001017a) (w 0x3f44ac89271126 0x3840198073087a 0x23840ac84eb103a 0x16c12e84e7000e))) (q (q (w 0x15cc0fd851b08de 0x100c00485610132 0x20f4238815a8003 0x1fdc0f081d511ee) (w 0x16c0008e0b08c2 0x13ac28d843d103a 0xeac32483d88003 0x2694088834f06aa)) (q (w 0x26144b5865d045a 0x8fc0a5834e8013 0xfe01488068067 0x6ec2b0821714a5) (w 0xef408b81ee80ab 0x5ac740801c80b7 0x2660de81c102d2 0x17f42d28ed907dd)))) (q (q (q (w 0x27e2d58496813b 0x2a649a84cf055d 0x2a05ac1c70489 0x1dc5fd400b8122) (w 0x2e60d7884e8123 0xe3c1ef82130201 0x55c2948b8a819f 0xcc432283f281c3)) (q (w 0x382207ec3930672 0x2cb2080c1c70432 0x7208bc7b113aa 0x4600880170036) (w 0x5e0da85ab0ae9 0x84404a813f0565 0x17c4108856e8037 0x1e403f86ca82b3))) (q (q (w 0xa94155852080f3 0x8fc0a5811a80ff 0x56e054891c8237 0x111a0bac2e3086d) (w 0x16ac2e141958522 0x201a0cec243048a 0x2b9a0dec1e50026 0x2b400841c3844e)) (q (w 0xfe01f881e838f 0xf8200dc5f10035 0x117c25a41cb8356 0x254061838b0566) (w 0x7a62d8881a8187 0x88403b8147175d 0x119466041ef883e 0x7fe18d89de83ef)))))) (q (q (q (q (q (w 0x52c0a1850908e9 0x94409414b8632 0x51c656420d91da 0x1dc03e81b08423) (w 0x1f628a801080ef 0x4400e80970121 0x6d40c741098212 0x50400e42318b56)) (q (w 0x3594027819c848b 0x7bc132419d8846 0x96e1108d1a849f 0x182085c0970215) (w 0x55c5c540618176 0x50c4de86ca8177 0xce1e280328287 0x30205cc6950171))) (q (q (w 0x76c0e3ccc7038e 0x3c104425d8102 0x71c25580108413 0x367a0e3c1db198e) (w 0x3c1ce4263893e 0xf843228c2884db 0x8042a68eae8513 0x3c0a484ab015a)) (q (w 0x180417081508523 0x128412e87f68533 0x6ec2b7425d8926 0xa2c18f8352853f) (w 0x10ca150c00f1b86 0x133c67e42ad8a9a 0x6e1d0801a855f 0x1dc00e80390185)))) (q (q (q (w 0x36f40d2809102d2 0x25409f83a104fa 0x18416d4091801e 0x18600784bf0a96) (w 0x36e2085c0810215 0x19c40e41a58416 0xade1e383e68567 0x422161c1cf10b9)) (q (w 0x1dc04889911e7a 0xe643718a010356 0x360c5c54091801e 0x309a084c0f7003a) (w 0xc7c109828b160e 0x524112834f0c8a 0x2e2a163c00f078a 0x2ccc03f802d0062))) (q (q (w 0x84c2e18b070542 0xcc1a78143045a 0x197c1e28149044a 0x3cdc3db402d801e) (w 0x28041e2814916b2 0x329402a801c8063 0xf32019c4b90cb6 0x196c652407f872a)) (q (w 0x31c01488e08287 0xefa109c1190053 0x8960078aa5027a 0x42150c153055d) (w 0x14645a9864116d2 0xabe007865b0d0a 0x3cf414580ab14dd 0x56400e899101a2))))) (q (q (q (q (w 0x6ac0dd856100aa 0xacc49a42cb801e 0xb0c163802c8567 0x24470b402d91c2) (w 0x21743718109028e 0x25644a485fd0782 0x24649a852b0732 0x78c42e824f0fed)) (q (w 0xe644ac8091039e 0x14ac01689350a56 0xb640e82b3126a 0x462048c14109c9) (w 0x3c55b402d805a 0xb0c104802c8213 0x42016c81d126a 0x462127c5290a2e))) (q (q (w 0x2eac3db402d805a 0xb4794881c858f 0x2ce059883c805b 0x2522168c1e70fed) (w 0x1fc0db814307ea 0x3c1f083ab1322 0x24c22f8b3280ff 0xc422980970502)) (q (w 0x29c037807f11c2 0x1fdc291826516de 0x14ac0e781e310ba 0x12e449a881d0732) (w 0x464007802d0b6a 0x79447b82b312b2 0xb0a016c81d126a 0xacc08c800f04ae)))) (q (q (q (w 0x23dc40e8935005a 0xb649a881d03ca 0xa2a018c0e10021 0x3c4c8406f801e) (w 0x24e0078a1c80ff 0x125204bc00f1405 0x3c1ef40e1801e 0xa060078b06836f)) (q (w 0x141a145c00f1651 0x3c5a942b3801e 0xb5e00783be8587 0x160a16dc00f1b85) (w 0x3c76f42e3801e 0xba60078ac485cb 0xee217bc00f143d 0x3c6de42f9801e))) (q (q (w 0x95e007825685f7 0xeb217fc00f1e35 0x3c0bd4301801e 0xa76007829c82f7) (w 0x7e2181c00f07b5 0x3c27941f9801e 0x65e0078196860b 0x4ba17ec00f05f9)) (q (w 0x3c133412f801e 0x266007809884cf 0x10c202bc00f00ad 0x3c0674309801e) (w 0xa84273802c801f 0x8bc4fc8150805b 0xa62067c5b50bfa 0x4aa0a8c9771dee))))))) (q (q (q (q (q (q (w 0x58412182810072 0x2040fa830507d6 0x1fc1f24039835e 0x4cc61a89168257) (w 0x25c23b806e8267 0x5b406141f5834a 0x6940fa8097027e 0x4f40954097811e)) (q (w 0xddc02840938126 0x8ac15c82608257 0x9041298520827f 0x18418682f682db) (w 0xf3c21040618a96 0xb4c01d860f05b2 0x24d201dc48100b2 0x70c19641f58426))) (q (q (w 0x70e20885fd13aa 0x162413e860d00ad 0x6ec32e822d1d1a 0x396c4a440578ac2) (w 0xb449380eb0052 0x84e4ac895d11ee 0xa34506810f0179 0x25f415f8d7f0f22)) (q (w 0x2074016892712a2 0x102410b803c8457 0x1dc0a28df901ee 0x6c17b403d94c6) (w 0x8ac3fb401b807a 0x17f46ba81751566 0x1c3c2a0885d0426 0x256440e89e90a7e)))) (q (q (q (w 0x249c4ae80eb1292 0xf648a8951005a 0x27ac13b801b0179 0x14c4208803d0f9e) (w 0x84c0d681ed11c2 0x20744f4854110ba 0x2574075894912b2 0x1bf200dc02d124e)) (q (w 0xa3424282f712da 0x1e9c04e83ef017a 0xbb417880470fee 0x14c4208891500e6) (w 0x6b40f688e10a7e 0x20744f4854110ba 0x249c4ae80eb1292 0x2564109801b005a))) (q (q (w 0x36b40bc401b927e 0x1e444ea8a190f46 0x17f400d857b0936 0x3ac4a481ad0822) (w 0xb4493895912ba 0x14f44f4401b8cb2 0x257407589490036 0x6e016892712b2)) (q (w 0x47c1dd82290689 0x195c00d403d85c2 0x11e2b0829e8037 0x2074014825700d9) (w 0x1b608c88f70036 0x27621c84a71de1 0x1b442e81cf1039 0x71a036c8f703ea))))) (q (q (q (q (w 0xb427640f786da 0x14c463c8e46828b 0x207400d81450a3a 0x1b20bac95d00da) (w 0x21c3db4179817a 0x2dc49f40879c1e 0x12b431981b50bf6 0x7cc04385eb17be)) (q (w 0x14740bc82e5013a 0x252400d81450d26 0xb4493895d01d6 0x2de036819b02ea) (w 0x344400080a5127d 0xf2c04385eb131e 0x66c349851d013a 0x37bc470817905ca))) (q (q (w 0x1a4c4a48175016e 0x249c4ae80eb0a3a 0x2074016806d0036 0x6c200dc657028a) (w 0x864110806f01a2 0x1542b08089148e 0x8ec0b0406d8376 0x15403680891c0e)) (q (w 0x39d403640878376 0xca437881fb141a 0x252478889a50e3a 0x249c20689590e7a) (w 0x9d477e406d805a 0x12f43fb84cd107a 0x1e404084ff031a 0x5643be81611ad6)))) (q (q (q (w 0x1542b089a51c0e 0x25244ae801b0376 0x37401689270e7a 0x14d4036809d9e22) (w 0x2564016892712ba 0x57c1fd8c8280db 0x24fc0dd85610ae2 0x274194865903f6)) (q (w 0x1afc3a78343044e 0x13643b8876d0e5e 0x252429a849f00da 0x256401689270e7a) (w 0x23841168b0c80db 0x1cf44a4801b00da 0x1b64ac802d124e 0x3ec04ec7c102c1))) (q (q (w 0x3fc1cc852b0102 0x744470883d0fee 0x1b442e898b0392 0xb4493895d0036) (w 0x3cc110801c80db 0x1540dd80870112 0x61c2778166810f 0x1c4437086af0d6a)) (q (w 0x122473840a584f6 0x1b447b40b793ba 0x352c59b812c80db 0x3464b589850d82) (w 0x1da435b83b70149 0x3443be8d6b0de2 0x54429a81fd0406 0xca44d2871c814b)))))) (q (q (q (q (q (w 0x34629a8413014a 0x1afc39580a50651 0x34426c87710e5e 0x92c4cf40a58a6a) (w 0x3ec13282fb1c0e 0x13fc0c6883d0732 0x1e8c12a8d6b0fee 0x16d437e87490efa)) (q (w 0x10342e980d181ba 0x2941d989490036 0xb4493895d0352 0x20f2075c91512a2) (w 0x1fdc0c68e070a46 0xeac12a8d6b016e 0x1d3c3d4877d01a2 0x1db44b586b70e0e))) (q (q (w 0x6c07584d90ee2 0x14d41d989490b6a 0x25742a981a9014a 0x24544a8802d124e) (w 0x1b447b89591e22 0x2cec181818480db 0xe5c32283e1054a 0xbfc124835304fe)) (q (w 0xd3c39e89490cba 0x1b44708135078a 0x257447b801b124e 0xbfa036c959005a) (w 0x25244c588e10f82 0x3ec0d3873d012a 0x1fdc07f83990a56 0x21740e481d1107a)))) (q (q (q (w 0x249c47b801b00da 0x1b64ac802d12ba 0x82442e80b91579 0x131417c40a591ee) (w 0x362c2dd862f0c12 0x2524788829d0bca 0x346016892712de 0x14d4068810911c1)) (q (w 0x14052802d124e 0x195c47b895d00da 0x6841ca896680db 0x5a425e86e3099a) (w 0xfa40b9828081a3 0x13dc06240eb87ca 0xb6430681c10372 0x3162b082810cf2))) (q (q (w 0x18b4247848b0381 0x21c07580c507c2 0x6ec0ac807f016e 0x6ac13c40878ac2) (w 0x1d40818160818b 0x21c78840758102 0x1cf44a4812710ba 0x4444ae892712b2)) (q (w 0x3ae016801b0aa6 0x30a079c07902c1 0x1e43fb883d0556 0x13fc0e881c90d0a) (w 0x173c42e86450642 0xf141aa8397027a 0x9cc32e82ff0efa 0x3ac4708009045a))))) (q (q (q (q (w 0x4444ac873d1292 0x6c4ae85350aa6 0x2ab2075c02d124e 0x82405c885d0072) (w 0x23dc4ae80eb000a 0x1600d806d0222 0x58403c808101a1 0x13fc282883d01fe)) (q (w 0x195c00240398036 0x175c79787aa800b 0x102435180430e7e 0x28200fc01f006a) (w 0x9a201ac5ef0be2 0xa343a58457046a 0xfec4b38b210f56 0x7c01a8c991122))) (q (q (w 0x1fdc0388659127e 0x16d40948123122a 0x58c0d3800502a2 0x249c03680ff0346) (w 0x14ac47b83990036 0xbea021c95d005a 0x1c0c22e40b99382 0xca438e8721130a)) (q (w 0x664035820301d2 0x14d428185010eb2 0x17fc2078a2881a3 0x10c371813281d3) (w 0x2574088839901fe 0x249c036812710ba 0x13fc00d88f7005a 0x16d407480d08087)))) (q (q (q (w 0x2454021883d0a6a 0xb4493806d12a2 0xcf45a04043800a 0xca406e868f02c2) (w 0x1afc4c28b3701ce 0x1e243be872f0e0e 0x14d40a880430b9e 0x142da811112a2)) (q (w 0xb4493806d0246 0x2a3a021c9590036 0x1fdc0e4883d01fe 0xd4c1e2885d03a2) (w 0x3461cb85f11666 0x19741e2828906a5 0x30a074c2ff072e 0x2c160883d0446))) (q (q (w 0x7443fb8b3b0392 0xb449385530036 0x3a442e839704fe 0xbfc32e801b01a2) (w 0xb4493873d1292 0xb12061c11112b2 0x38341e283530f8a 0x1454295883d01a3)) (q (w 0x252432e80c318b2 0x256449381110e7a 0x257402188e1005a 0x195c002806d11ee) (w 0x10e1048118800b 0xb4493812710ba 0x23dc084895c81d3 0x2384081c65701d7)))))))) (q (q (q (q (q (q (q (w 0x23dc036800501d2 0xedc0ca8380800b 0x13543b686b70f52 0x3ec00f87f680db) (w 0x7e49f84ff122a 0x326409c83fb1121 0x1fdc01a807105de 0x69c32c801e80e3)) (q (w 0x141b8801b01fe 0x1ac22e401f89fe 0x65438880e70d5e 0x1c1c4c287a9166e) (w 0x1e243be87830e5e 0x16d424f85351ad6 0x1ae094812302a2 0x221a04cc07f0131))) (q (q (w 0x69c02a80371122 0x1b8c70380f280ab 0x29ba073c01b01fe 0x1bc0bf82d50882) (w 0x72c04a816106ce 0x217455680810356 0x69c0d1805501ce 0x13fc0c8883d01fe)) (q (w 0x141b888f70036 0x256439e89490aa6 0x249a074c02d124e 0x3482079c02d0ba6) (w 0xeac02286910332 0x31403a83e10fee 0xdc44a88915107a 0x65449f8535166e)))) (q (q (q (w 0x3cc08880870b52 0x2614436885d0efe 0x1cf44a4877d12d6 0x127c00d855311ee) (w 0x35ac3c187a9000a 0xb4493895901d2 0x3fc02a80e6808b 0x21b442e80450a56)) (q (w 0x3a46b5877d12d6 0x252400283710036 0xb449389590e7a 0x393c01c40458232) (w 0x93412e888d09fe 0x1b0c1bf883d01fe 0xf841d5868f0fa6 0xdc447b81af0036))) (q (q (w 0x2944ae8535000a 0xe60168927008a 0x89c4a480810169 0x7441a385330fee) (w 0x1dac01c885d024e 0x1a3c3ea87cf0e5e 0x1140d783e10756 0x141b888f70036)) (q (w 0xe601689270a6a 0x221c02a864519fd 0x11632e822d01fe 0x11434d822507c9) (w 0x35ac27f8191107a 0x252402b80090efa 0x154c1b889590e7a 0x272004c9270a6a))))) (q (q (q (q (w 0x3fc3fb80810016 0xf1416b885d03a2 0x3ac1bf883d07c2 0xe44708009035e) (w 0x141b888f70036 0x14d40364009805a 0x6440a885b5093e 0x249c002800912a2)) (q (w 0x118c2c8400b805a 0x326414a863906ba 0x24fc2b0803500e2 0x13c02682ef0cb2) (w 0x58400f87f70106 0x44409181290266 0x3fc37181a70016 0x254427f8191107a))) (q (q (w 0x217429a800506e2 0x5442da801b1316 0x249c39e89490012 0x2c2005c95d005a) (w 0x24540058d6b00d6 0xb4493800512a2 0x10c4ac86570012 0x249c47b898b10ba)) (q (w 0x2ccc031400b805a 0x344c04d80950106 0x7e0d382ff02c2 0xf8432583c304a1) (w 0x26c01b82d7099a 0x69c00f87c101f6 0x13fc0c8883d01fe 0x141b888f70036)))) (q (q (q (w 0x252400588e10012 0x249c4ae89590e7a 0x1454068401f805a 0x269408880c318b2) (w 0xa640ca83810302 0x1e0c4c287a919ca 0x257400f8d6b0efa 0x14d400288f712a2)) (q (w 0x197400485b5093e 0x249c4ac873d1292 0x2600588e1005a 0x20f41808a13190d) (w 0x24335837f0d36 0x154c002837111ee 0x2384081800b11c2 0x3bc0d840058016))) (q (q (w 0x29bc23e847f175e 0x25c10582190182 0x2617d80ab0102 0x192468885650fb9) (w 0xb0426681b90c7e 0x17ec25e816901b6 0x16d43e5813302c2 0xbec055800905da)) (q (w 0x77c41e852b01fe 0x252442e81110fee 0x127c0e98c6303ce 0xec429a801b0e7a) (w 0x2564016892712ba 0x154c00283d30d42 0xca4010842a8013 0x10446aa871d0e92)))))) (q (q (q (q (q (w 0x1e4c2dc89fa8017 0x10344f682370df6 0x7ec00589490112 0x102c2b181b5031e) (w 0x124c25d84cd07f6 0x71c10382cf011e 0xa0c15a81a51512 0xbec08580810172)) (q (w 0x54c0f387f703b6 0x24309833b0a6a 0x318c09481230222 0x20f44ae80ff0a56) (w 0x154c4c5885d03be 0x141e9802d124e 0x71c168400b8036 0xdc4371824d00f2))) (q (q (w 0x3fc29580090016 0x21740ef883d12ba 0x1401689271316 0x87c166400b8036) (w 0xbec61a82c104fa 0xb4407f81610a56 0x20f40058ead1292 0x262c088885d03be)) (q (w 0x14493801b18c6 0x195c004802d12ba 0x13dc36e854e8013 0x2ac17b8dc90372) (w 0xba43fb80b70492 0x9b468981e705b6 0x19741e986a10a56 0x217409a873d1292)))) (q (q (q (w 0x154c493895903a6 0x20f432b895d01fe 0x2384002801b03be 0x12005c02d0012) (w 0x1ec729401f83be 0xd659a824e8043 0xe941868cc7058d 0xde00d80ff0852)) (q (w 0xbea01cc3cb04b1 0xd401b40438a56 0x23ca01ac00507a6 0x245c16d806f014e) (w 0x10c01a808f012a 0x3fc53180210072 0x79c42e87f7026a 0x24470801b03a6))) (q (q (w 0x140058553005a 0x6a002c01f107a 0x16002893509d6 0x23da004c4eb1269) (w 0x17e2005c95d0052 0x6e290856f027a 0xb2a00fc1d91055 0x50c3ec805d0282)) (q (w 0xab42888b210066 0x1584410857107f6 0x20dc21282b10376 0x8625c883b105a) (w 0x2c82002c6530009 0x252a016c069004e 0x5441f403386be 0x24a426388e8806b))))) (q (q (q (q (w 0x1d646be842c806f 0x50c00e403988b6 0xfc063881e808b 0x89c2068ada807f) (w 0x7ec1fd825f01ca 0x16dc2f282cd1b16 0x3cb43de870700e6 0x10602088e2809f)) (q (w 0x1f202ac125064d 0xdc48e40578a4e 0x18e2a68f36806f 0x8c15682110039) (w 0xda011c4b902ae 0x13c400840698006 0x45c330406b849a 0x16dc6b1406d8bfa))) (q (q (w 0x141cf8c9880e3 0x17c00180cc80eb 0x35e203cc00509d2 0x2400285ab0b16) (w 0x18246968b8e8013 0xe7c161802f0c72 0x35e400280750a56 0x15840a682cd1b16)) (q (w 0x17944a4885d0b76 0x140048ead1316 0x238429d8d788013 0x35e2004c0050012) (w 0x154c01286a10a5e 0x2649380050012 0x23dc00484eb02b5 0x9402f84e900f2)))) (q (q (q (w 0x140ff4009800a 0x9c40ab806f005f 0x15840a681250202 0xc202fc0050cb6) (w 0x524003829100c2 0x241f84031800a 0xd342db805e80c3 0x1841b1405f86c2)) (q (w 0xcdc1c4803480c3 0x18fc06e81d700de 0x2242c38cd10432 0x17ec62d840d084e) (w 0x198439681f1141a 0x53432387b10682 0x6d41ff80330ac2 0xec44b985ab099e))) (q (q (w 0x2440f8061023e 0x3c44ad4033800a 0x2440f80610066 0x1841648f2c8067) (w 0xce0198009103e 0x133c01980130081 0x20fa019c00500c2 0x24a42d58407082e)) (q (w 0x14004803311f2 0x25540f18112806b 0x261409f822f0e5e 0x34f4179828f0f62) (w 0x3cb43de870700e6 0x1aa030c6130536 0x20fc07687f9050a 0xac40ec81e310be))))))) (q (q (q (q (q (q (w 0x49414d8079800a 0x207c02f80611296 0x24494803311f2 0x16cc036405f806a) (w 0x2ffa036c95b00c3 0x7415b8c07048e 0x2b4260814303f2 0x217c41f80ed0a9a)) (q (w 0xac40ec80790d36 0x196c19d84b90aa6 0x9543fc829b000a 0x1ea4036894b0ac2) (w 0x1eec3dc87071432 0x256c2d986610f7a 0xcc47c881f00be 0xd601a80091252))) (q (q (w 0xc64133808d16e1 0x24a401a88e30cbe 0xd6002803311f2 0xcc47c84cf0019) (w 0x3f2006c005006a 0x85440480338d2a 0x6d4653864100ea 0x203c2d584e70bca)) (q (w 0x85201ac0050006 0x1440486a10a5e 0x17e001880f09ce 0xf741bb81dd00a1) (w 0x1ea43d889850bfa 0x96a028c49f0f72 0x1fec02888150376 0x1124269853702ca)))) (q (q (q (w 0xfc1c988110672 0x7a4638805f07a6 0x205c2d580351036 0x240068003101e) (w 0x59404f4035800a 0x203c01a88070236 0x1400680030012 0xfe2658336806b)) (q (w 0xc7406a867518bd 0x1401f868480a3 0x31d40ec88ea807f 0xe4c03a84e7042a) (w 0x329c3208649007e 0x16ac2f28017036a 0x14bc4194017800a 0x79427380050d42))) (q (q (w 0x14201fc3d303ae 0x96c0834051800a 0x196c2b0804700a2 0x12e42d5859318e6) (w 0x5c01f4051800a 0xfe01a800d0012 0x154c350852f1489 0x127c095406d800a)) (q (w 0x8441d85fd0466 0x19422481e303b2 0x1ef439785ab0aa6 0x1eec50c87b1130a) (w 0x14433087b90f52 0x5cc0374021800a 0x1394264819d00a6 0x214c07a81470422))))) (q (q (q (q (w 0x12e449685fd00b6 0x134c79f85371266 0x43400e83310636 0x16ac1c980d50672) (w 0x2b3c0af4051800a 0x7402881bb0442 0x134c29b8339021a 0x16ac475839301aa)) (q (w 0x5c01084e7000a 0xfc01a800d0012 0x23407c801c802f 0x1418c811b013e) (w 0xfe00281bc8043 0xfe01f84e711ad 0x139c46b8449003d 0xd400680170042))) (q (q (w 0x8f42764017800a 0x3400180170012 0x2bc060401f8676 0x99403b855d0416) (w 0xe7c29780430dc6 0x78400a87eb050a 0x14001892503ae 0x214408e891d0262)) (q (w 0x31c43de872f075e 0x168200ac003124a 0x7c00a80690892 0xd400680030012) (w 0x7aa00ac005002e 0x5402084f50026 0x1400685ab002e 0x196c2178054802b)))) (q (q (q (w 0x8a00bc0050bca 0xa1409d83370c7e 0x1406a8a010a56 0x3ba41498d7a803f) (w 0x112010c33b11a2 0x8e25c8409055a 0x153403181430489 0x1060868308806b)) (q (w 0x97c03f8bcb13dd 0x16543fe81fb0436 0x26ac3fd86410392 0xe4c29789a91592) (w 0x8bc03888090d2a 0x1c1c2f28017102a 0x142db86610f7a 0x27545978814802f))) (q (q (w 0x5c40d86610f62 0xab404840438b6e 0x10344ba87fd0046 0x196c25c83fb1466) (w 0x1461b5817c808b 0x1fc05681bf0282 0x106429887fd09ca 0x145402b85cf0392)) (q (w 0x1eec36184b909fe 0x1563fd865b0cc2 0x1460dc854b00a1 0x1fc05381470286) (w 0x3e40b281c90ffa 0x14c3fd80551716 0x196c2b080450276 0x17c12a87d70086)))))) (q (q (q (q (q (w 0x1c1c25c80171036 0x28643d889850f7a 0x19843dc87a90f76 0xf8a00bc0050b6e) (w 0x53c34a829d0726 0x2022021c005100e 0x5c40380430026 0x1045ed4043800a)) (q (w 0x10c40d82631012 0x5c4038007102a 0x3433087b90f52 0x1400480150b6e) (w 0x5c2738810802f 0x112452140178012 0x76441b4043800a 0x19042ca81fb05e6))) (q (q (w 0x14bc4d48ac91356 0x79402186950726 0x16dc33087bd0e0e 0x5a022c0050bca) (w 0xa14018405583ca 0x73c4258a45000a 0x11446781e30fca 0x12ac3f14031809e)) (q (w 0x1bc3058bb70c66 0x15c0f185950436 0x2b244d586870c82 0x1a5414e839316ce) (w 0xc202dc0050bca 0x13c022805b00aa 0xc60068015002e 0x7c1fd8b2110b5)))) (q (q (q (w 0x8200fc0050276 0x2c8401682bd08aa 0x7ec00f883b0bfa 0x1c1c3d8807305e6) (w 0x31d415887bb1432 0x1940ec87bd03ca 0x16dc33087b90f52 0xfec09d4021800a)) (q (w 0x144a388371642 0xaa42b582ae805b 0x69c00f84030ad2 0x1429582850276) (w 0x4441028336803f 0x15c01a8063043a 0xd600284b91716 0x1394022c0a700a1))) (q (q (w 0xd407c850d0a12 0x10341fd805300fe 0x20843ec8a2f1642 0x15840f1801f1076) (w 0x31d4010802d0cb6 0xac40ec81e50086 0x1ef439780730972 0x16dc33087bb1432)) (q (w 0x339c46f401f800a 0x86002833f0276 0x20ac0a5865f04cd 0xe4c01081d9000a) (w 0x2864039801f00da 0x142db86610f76 0x5400b800d0062 0x860028120803f))))) (q (q (q (q (w 0x26ac34386410b29 0x23ac69b83931592 0x1c1c17981fb0042 0x17942db86610f7a) (w 0x14009402d800a 0xe4c0bd83e28063 0xc44758d37053a 0x13c496802d11ae)) (q (w 0x5400b801f09ce 0x82016c005001a 0x14224402189ce 0x13e27388ea8087) (w 0x8c072814117c1 0x196c25c83fb055a 0x444022814280a3 0x3e4086815d003a))) (q (q (w 0x1432d84b901ba 0x2e2c20c8056808b 0x14c03f8045006a 0x184496856100a2) (w 0x9540e287ed10a6 0x31c1c989331066 0x340108043009e 0x1c1c36f872f00e6)) (q (w 0x1ea43dd8a190f7a 0x16dc00b86610f72 0x14016801f002a 0x14009803e802b) (w 0x1042a14017809e 0x5c273800511ae 0xb400f8009002a 0x154c00484ed002b)))) (q (q (q (w 0xdc22483f8802f 0xc00a880f002e 0x360028009001a 0x257200ac0050065) (w 0x3467e4017801a 0x1124033401f899e 0x1400f8017001a 0x7e2738934802f)) (q (w 0xff200bc00d002e 0x112405e40218cb6 0x3447b800912ba 0xa4276402d800a) (w 0x34004895d005a 0x193c47b4009802e 0x5e0128154801b 0x22014c64f0011))) (q (q (w 0x141c3402d850e 0x20f400281050266 0x21743fb811103be 0xec432781e702ee) (w 0x34004898b0a6a 0x13ac054400d8012 0x240aa802d001a 0x14238806a801b)) (q (w 0x2400b800c805b 0x7dc2b8400d800a 0x2433581bb008e 0x294a00bc0050b56) (w 0x101a019c005043a 0x5c7284035800a 0x243358561008e 0xde00282850b56))))))))) (q (q (q (q (q (q (q (w 0xa449a81e50019 0x29fc0ed8230807f 0x19a020c00500ba 0x24d401f88f7006a) (w 0x1401485ab001a 0xa449384e7007f 0x13e0028466808b 0x8e42908e190481)) (q (w 0x16ac02781b5035e 0x93407b4051800a 0x14e002828501aa 0xe6c1a08a0f021d) (w 0x54c0cd80bd00a6 0x1408f81e10fee 0x16ac1d8800d008a 0x10aa02ac0050052))) (q (q (w 0x1f0c3a4866d0192 0x104044840d1782 0x187c1b880e10432 0x1fdc28f8c7700a6) (w 0x21740f080bd03ae 0x262c298853f0a7a 0x9bc2eb83fb02ee 0x1544a48561008e)) (q (w 0x234400481b50762 0x25442d581530676 0x340148045023e 0x106002803f0aa6) (w 0x147c01b81ed1291 0x1140a98041017a 0xde01f800d0052 0x119429b8acf0035)))) (q (q (q (w 0x11c00b826b020e 0x2433585610376 0x5e00285ab009e 0x89c0d5836d0485) (w 0x10440ea86b90fee 0x256400b81ad1292 0xd4028804f107a 0xa4022803711ee)) (q (w 0x5e002800d0b56 0x5bc03782eb0039 0x93c05d81a3005e 0xcc0a6828508e2) (w 0x196c09285610b76 0x1834037401b800a 0x5ac20e80950922 0x69c2a484a9015a))) (q (q (w 0x147c016851304ca 0xbe002828508e2 0x3401484e70edd 0x301c5b78098806f) (w 0x2d6405684ab0402 0x1fdc18a84f1005a 0xa14525885d03c6 0x20f423884e7126a)) (q (w 0x2522016c005045e 0xdc47b802d0036 0xa4006883d002e 0xb745b1857c8037) (w 0x19ac06785fd0d36 0x8bc23885b500e6 0x24d400b8009000a 0x6c4ac800d09ce))))) (q (q (q (q (w 0xa441e803711ee 0x67c0d98774805b 0x2dbc06c880b0bf2 0x13ec12785290042) (w 0x1a6c42e84c10046 0xa1425c866b039e 0x24d400d8009001a 0xdc47b847109ce)) (q (w 0xb44a48561107a 0x3200dc0050052 0xa4493801b03b2 0x6e0148927003e) (w 0x214026841d0111 0x54c77a801a803f 0x15ac24e4021801a 0x18fc1d384cd0566))) (q (q (w 0x142dd82850c7a 0x162454482468047 0x7e02c8d2d003e 0x182430380e100d5) (w 0x1fdc2598023003e 0xcec0e6885d03c2 0xcc28f828502a6 0x24d426785610b76)) (q (w 0x6c6f789490042 0x140148017001a 0x13dc3038010803f 0xc542598c770c6a) (w 0x11c428981a70142 0xcc00f88f70d32 0x25242b0814d0b76 0x5c006801b1bde)))) (q (q (q (w 0x8449a80010a3e 0x7e00282850052 0x10d470583710499 0x1a740f08ef10fee) (w 0x147c142811f0cd6 0x25640e6885d07a6 0xdcc4814023800a 0x1774397896b0682)) (q (w 0x35dc3d587530e92 0x128c14682a707f6 0x217401787f70142 0xcec468898b1c36) (w 0x16d408f807312a2 0x69c40580d912b2 0x8c47b851f08e2 0x8449a82850002))) (q (q (w 0x1584004866b003e 0x3400d8def1292 0x7e0028029002e 0x21740ec81971269) (w 0x20f40eb88f71316 0xa4006801b003e 0x23446e94021800a 0x116405140238676)) (q (w 0x343a016c5dd0936 0x25c44b5872b06e6 0x35da017c33b11a2 0x1d243368d5f0c2a) (w 0xb401787c30dfa 0x38c0c4818d0316 0x1cc70d811f01be 0x126c011402d8b6a)))))) (q (q (q (q (q (w 0x25ac3a783731aee 0x1b6436d82e712e2 0x47c0168ecf149a 0x8e2da80731c36) (w 0x18fc48b803b0091 0x17e419b80d5054a 0x7ec2b7880b1982 0xfec0ea87f70046)) (q (w 0x2544335803313e6 0x37bc4a48561099e 0x71442e80011c1e 0x256400481d9126a) (w 0x6c00f883d0042 0x14014800d002e 0x240c146802a8047 0x245c1a0828b014e))) (q (q (w 0x15a419b80d50636 0x254419d88d10812 0xdcc4b880231c36 0x4bc24d86d912d6) (w 0x1cc0e2885d0926 0x1fdc08f81d711ee 0x1d3c2da87a904aa 0x24d400086db0e06)) (q (w 0x20f4010895903b2 0x3400b801b003e 0xaa016c0050052 0x22c0ae402b85ba) (w 0x1cbc36f87ad0e56 0x1d4c3a58a1913d6 0x16d40398e1b023e 0x19b43d28616805f)))) (q (q (q (w 0x1a8c39f84010bba 0x37c071818d0316 0xdcc1bb83068067 0x1b6c4b589850f52) (w 0x17ec0198ecf0db2 0x382c00880ad0922 0xfec206841307da 0xcec46880cb171a)) (q (w 0x1cc70d803d023e 0x7543fb8e0f0b6a 0xdcc3b58f428067 0x38c0c1818d0072) (w 0xac0c9403781be 0x140fd821b0ace 0x17e415280be8057 0x2b401585731016))) (q (q (w 0xb438183ed0022 0x126c01b8ecf0db6 0x1fdc01780330926 0x158c000802303aa) (w 0x254419d88d10cd6 0x386c6f789490ac2 0x76449a885d0b6a 0x844ac8073038a)) (q (w 0x7c41e80170012 0x34014801b023e 0x185c34484d48023 0x23441a083b70bbe) (w 0x1cc70d803d0676 0x8e08f83730b6a 0xa8c025871f0381 0x470780230926))))) (q (q (q (q (w 0x1ea412a87f7014e 0x25c44b587030e9e 0x3b3c48b86d90db6 0x4406e80f9021a) (w 0x71442e81d9126a 0x2401089590b6a 0x47c00f883d002e 0x14014800d0036)) (q (w 0xbd40b982428003 0xde42d5817b036e 0x23da004c005047e 0x2384012800d8026) (w 0x207400280290002 0x2400640118052 0x16ac027808d122e 0xa400088e10632))) (q (q (w 0x4c4704009800a 0x3600280290002 0x11cc4ab808d1521 0x249c32f800d11ee) (w 0x401488e10632 0x141714013800a 0x9c5dc82fc802f 0x2e346fc844d08b6)) (q (w 0x1bf43a4885d052e 0x386c0e1853d0a82 0x24d400b895913d2 0x24544a8856303b2) (w 0x4400485a500e6 0x1c4a480130822 0x23dc046833f107a 0xa44708319001a)))) (q (q (q (w 0x62000c0050002 0x1fc1f04007800a 0x3600283388013 0xe4a008c0050631) (w 0x140764013800a 0x6600282ba802f 0x166a00dc0050835 0x1409b401f800a)) (q (w 0x8e00285088043 0x92013c00508e1 0x141074025800a 0xae00281708053) (w 0x3a016c0050235 0x14106400f800a 0x23b432888f6800b 0x427482de805f))) (q (q (w 0x2daa019c00101a6 0xac45a440378c9e 0xca01cc4150002 0x338c000802f03ca) (w 0x6c00e402f8002 0x9c004401b803e 0x6bc34a83e28013 0xac03f40138026)) (q (w 0x32009c0150026 0x6a006c01d0052 0x4432f802d001e 0x163288004801f) (w 0xe2008c00107a6 0x2200ac001001e 0x24c015869b035e 0x2600b883f006a))))))) (q (q (q (q (w 0xf1c03f802b02d9 0x6ac0f783e10b86 0x6e00081e30fb2 0x4c00d80230019) (w 0x5c00f80090086 0x4400a81d9001e 0x4539864f005e 0xf4c00c80048013)) (q (w 0x29cc0008009005e 0x160008b550002 0x14004c00116d9 0x9408a400d8086) (w 0x3441e802f126a 0xc0034005800a 0x2ca003c001127e 0x8400280430006))) (q (q (w 0xe00280070caa 0x14267815309d9 0x9473c40038006 0x2502001c0050006) (w 0x1e000893f0746 0xe00180a90009 0x400184e7123d 0x142678006800b)) (q (w 0x1944000893f0c9e 0x249c2738002800b 0x35c4704007800a 0x1400384cf0006) (w 0x1e00280090002 0x1c00180310015 0x8037000a 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h16 h28 h36 h44 h58 h59 h63 h64 h92 h106 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2694931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3921,(R u1 Z3 1),(R u1 Z3 1)⟩,Z896,(R Z1737 u42 42),(R u63 Z2815 63)⟩,⟨⟨Z184,Z4002,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R Z3206 u122 122)⟩,⟨⟨Z499,Z4086,Z499,Z499⟩,Z1218,Z2333,Z3510⟩,⟨Z671,Z1524,(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3940,(R u1 Z37 1),(R u1 Z37 1)⟩,Z932,(R Z1813 u100 100),Z2888⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),(R u36 Z2029 36),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,(R u121 Z1277 121),Z2369,Z3568⟩,⟨(R Z719 u80 80),Z1546,(R u36 Z2655 36),Z3825⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3961,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨(R Z404 u80 80),Z4042,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1143 21),(R u121 Z2106 121),Z3341⟩,⟨⟨Z551,Z4146,Z551,Z551⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u63 Z2401 63),Z3633⟩,⟨(R Z775 u80 80),Z1582,Z2686,Z3868⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3981,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1014 u28 28),(R u101 Z1935 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z462,(R Z4062 u124 124),Z462,Z462⟩,Z1189,(R u108 Z2205 108),Z3446⟩,⟨(R (R Z612 u80 80) u92 92),(R u85 Z1475 85),(R u121 Z2516 121),Z3677⟩,⟨(R u16 Z794 16),(R (R Z1653 u80 80) u92 92),Z2769,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R u106 Z1758 106),Z2839⟩,⟨⟨(R Z193 u100 100),Z4007,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R u63 Z3231 63)⟩,⟨⟨(R u106 Z503 106),Z4090,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1222,(R Z2351 u42 42),Z3517⟩,⟨(R u16 Z682 16),Z1532,Z2642,Z3764⟩⟩,⟨⟨⟨Z61,Z3944,Z61,Z61⟩,Z941,(R (R u36 Z1839 36) u44 44),Z2901⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,(R u85 Z1108 85),Z2046,Z3321⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,(R (R Z1309 u25 25) u28 28),(R u106 Z2373 106),Z3575⟩,⟨Z724,Z1551,(R u36 Z2659 36),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3965,(R u65 Z115 65),(R u65 Z115 65)⟩,Z980,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z417 1),Z4046,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1157 85),(R u108 (R u106 Z2158 106) 108),Z3408⟩,⟨⟨Z557,(R Z4151 u124 124),Z557,Z557⟩,Z1384,Z2417,Z3652⟩,⟨(R u16 Z781 16),Z1591,(R (R Z2699 u100 100) u124 124),Z3878⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3985,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1021,(R u101 Z1939 101),(R Z3155 u127 127)⟩,⟨⟨Z476,Z4069,Z476,Z476⟩,Z1197,(R u108 (R u106 Z2253 106) 108),Z3470⟩,⟨Z645,(R u85 Z1488 85),Z2583,Z3718⟩,⟨(R u16 Z798 16),(R (R Z1657 u80 80) u92 92),Z2792,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3931,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u36 Z1773 36),(R Z2858 u127 127)⟩,⟨⟨Z285,(R Z4011 u124 124),Z285,Z285⟩,(R u21 Z1078 21),Z2009,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1226,Z2358,Z3524⟩,⟨(R u16 Z687 16),Z1538,Z2646,Z3791⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z946,(R (R u36 Z1844 36) u44 44),Z2908⟩,⟨⟨Z344,(R Z4031 u124 124),Z344,Z344⟩,(R u85 Z1112 85),Z2053,Z3327⟩,⟨⟨Z542,Z4136,Z542,Z542⟩,(R (R Z1336 u92 92) u122 122),Z2382,Z3591⟩,⟨Z761,(R u63 Z1560 63),(R u36 Z2664 36),Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R u65 Z126 65),(R u65 Z126 65)⟩,Z985,(R u37 Z1908 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1167 85),Z2188,Z3422⟩,⟨⟨Z564,(R Z4156 u124 124),Z564,Z564⟩,(R Z1389 u92 92),(R Z2434 u127 127),Z3658⟩,⟨(R u16 Z786 16),(R Z1605 u127 127),(R u101 (R u85 Z2742 85) 101),Z3884⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3990,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1037 u92 92),Z1958,Z3188⟩,⟨⟨Z488,Z4073,Z488,Z488⟩,Z1202,(R (R Z2299 u41 41) u61 61),Z3491⟩,⟨Z656,Z1500,(R Z2591 u122 122),Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),Z2797,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,Z1808,(R Z2881 u64 64)⟩,⟨⟨Z289,Z4017,Z289,Z289⟩,(R u21 Z1085 21),(R u36 Z2022 36),Z3310⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,(R u121 Z1265 121),Z2365,Z3545⟩,⟨Z705,Z1542,(R u36 Z2650 36),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3956,(R u65 Z69 65),(R u65 Z69 65)⟩,Z962,(R u101 Z1889 101),(R u121 Z2935 121)⟩,⟨⟨Z376,Z4036,Z376,Z376⟩,(R u21 Z1131 21),(R u121 (R u106 Z2093 106) 121),Z3335⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R (R Z1340 u92 92) u122 122),(R u63 Z2390 63),Z3616⟩,⟨(R Z771 u80 80),(R u63 Z1569 63),Z2669,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1001,Z1931,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u65 Z450 65),Z4057,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨⟨(R u16 Z570 16),(R Z4162 u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,Z1393,Z2469,Z3665⟩,⟨(R u16 Z790 16),(R u16 Z1620 16),Z2765,Z3896⟩⟩,⟨⟨⟨Z175,Z3998,Z175,Z175⟩,(R Z1041 u92 92),(R u37 Z1971 37),Z3199⟩,⟨⟨(R u106 Z495 106),Z4077,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1214,(R u101 Z2320 101),Z3505⟩,⟨(R Z665 u69 69),Z1512,Z2613,Z3747⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),Z2803,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3922,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R u106 Z1755 106),(R u63 Z2824 63)⟩,⟨⟨(R Z190 u100 100),Z4003,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1066 85),(R u101 Z1988 101),(R Z3207 u122 122)⟩,⟨⟨(R u106 Z500 106),Z4087,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1219,Z2344,Z3512⟩,⟨(R u16 Z672 16),Z1527,Z2630,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,Z933,(R Z1814 u100 100),Z2890⟩,⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1105 85),(R u36 Z2030 36),Z3317⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,(R u121 Z1280 121),Z2370,Z3569⟩,⟨(R Z720 u80 80),Z1547,Z2656,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,Z971,(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨(R Z405 u80 80),Z4043,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1144 21),(R u106 Z2152 106),Z3384⟩,⟨⟨Z554,Z4148,Z554,Z554⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2409,Z3635⟩,⟨Z776,Z1584,(R (R Z2694 u100 100) u124 124),Z3873⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3982,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1015 u28 28),(R u101 Z1936 101),(R u121 Z3137 121)⟩,⟨⟨Z470,Z4063,Z470,Z470⟩,Z1191,(R u108 Z2206 108),Z3447⟩,⟨Z618,(R u85 Z1481 85),Z2541,Z3680⟩,⟨(R u16 Z795 16),(R Z1654 u92 92),Z2778,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R Z1761 u100 100),Z2842⟩,⟨⟨Z247,Z4008,Z247,Z247⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4092,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1223,(R Z2354 u42 42),Z3519⟩,⟨(R u16 Z683 16),Z1533,Z2643,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,(R (R u36 Z1840 36) u44 44),Z2902⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,(R u85 Z1109 85),Z2047,Z3322⟩,⟨⟨Z533,Z4133,Z533,Z533⟩,Z1319,(R u106 Z2374 106),Z3577⟩,⟨(R u16 Z730 16),Z1553,(R u36 Z2661 36),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3966,(R u65 Z116 65),(R u65 Z116 65)⟩,Z981,Z1905,(R u121 Z2944 121)⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R Z4047 u124 124),(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1158 85),(R u106 Z2161 106),Z3412⟩,⟨⟨Z558,Z4152,Z558,Z558⟩,Z1385,Z2421,Z3653⟩,⟨(R u16 Z782 16),Z1596,(R u37 (R u21 Z2710 21) 37),Z3880⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3986,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1028,(R u101 Z1940 101),Z3158⟩,⟨⟨(R Z481 u42 42),Z4070,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1199,(R u108 (R u106 Z2262 106) 108),Z3471⟩,⟨Z647,(R u85 Z1490 85),Z2586,Z3719⟩,⟨(R u16 Z799 16),(R (R Z1658 u80 80) u92 92),Z2793,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R u36 Z1774 36),Z2859⟩,⟨⟨Z286,(R Z4012 u124 124),Z286,Z286⟩,(R u21 Z1080 21),Z2011,Z3304⟩,⟨⟨Z515,Z4096,Z515,Z515⟩,Z1227,Z2359,Z3525⟩,⟨Z696,Z1539,Z2647,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R u37 Z1875 37),Z2909⟩,⟨⟨Z346,Z4032,Z346,Z346⟩,Z1128,Z2057,Z3328⟩,⟨⟨Z543,Z4137,Z543,Z543⟩,(R (R Z1337 u92 92) u122 122),(R u63 Z2385 63),Z3602⟩,⟨Z762,(R u63 Z1562 63),Z2665,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3972,(R u65 Z127 65),(R u65 Z127 65)⟩,Z988,(R u37 Z1910 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3424⟩,⟨⟨Z565,(R Z4157 u124 124),Z565,Z565⟩,(R Z1390 u92 92),Z2435,Z3660⟩,⟨(R u16 Z787 16),Z1606,(R u101 (R u85 Z2745 85) 101),Z3885⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3991,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1038,(R u37 Z1959 37),Z3192⟩,⟨⟨(R u106 Z489 106),Z4074,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1203,(R u101 Z2310 101),Z3498⟩,⟨Z657,Z1501,(R Z2592 u122 122),Z3737⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2798,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,Z1809,(R Z2884 u64 64)⟩,⟨⟨Z290,Z4018,Z290,Z290⟩,(R u21 Z1086 21),(R u36 Z2023 36),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,(R u121 Z1268 121),(R u106 Z2366 106),Z3546⟩,⟨Z706,Z1543,Z2652,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,(R u101 Z1890 101),(R u121 Z2936 121)⟩,⟨⟨(R Z400 u80 80),Z4037,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1133 21),(R u121 (R u106 Z2096 106) 121),Z3337⟩,⟨⟨Z547,Z4143,Z547,Z547⟩,Z1341,(R u63 Z2392 63),Z3619⟩,⟨(R Z772 u80 80),(R u63 Z1571 63),Z2674,Z3863⟩⟩,⟨⟨⟨Z139,Z3977,Z139,Z139⟩,(R Z1010 u28 28),(R u101 Z1932 101),(R u121 Z3039 121)⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,Z1180,(R (R Z2196 u41 41) u59 59),Z3436⟩,⟨⟨(R u16 Z576 16),Z4163,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1447,Z2475,Z3666⟩,⟨(R u16 Z791 16),(R (R Z1628 u28 28) u64 64),Z2766,Z3897⟩⟩,⟨⟨⟨Z178,Z3999,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),Z1983,Z3200⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,Z1215,(R u101 Z2322 101),Z3506⟩,⟨(R Z668 u69 69),Z1514,(R (R Z2615 u49 49) u59 59),Z3756⟩,⟨Z883,Z1712,Z2806,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3923,(R u1 Z7 1),(R u1 Z7 1)⟩,Z898,(R u106 Z1756 106),Z2829⟩,⟨⟨(R Z191 u100 100),Z4004,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1068 85),(R u101 Z1995 101),(R Z3209 u122 122)⟩,⟨⟨(R u106 Z501 106),Z4088,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1220,Z2345,Z3514⟩,⟨(R u16 Z674 16),Z1529,Z2639,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,(R u36 Z1825 36),Z2893⟩,⟨⟨(R Z326 u5 5),Z4025,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1106 85),Z2035,Z3318⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,Z1288,Z2371,Z3570⟩,⟨(R Z721 u80 80),Z1548,(R u36 Z2657 36),Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3963,(R u1 Z103 1),(R u1 Z103 1)⟩,Z972,(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,Z1154,(R u108 (R u106 Z2154 106) 108),Z3397⟩,⟨⟨Z555,Z4149,Z555,Z555⟩,(R (R Z1366 u28 28) u59 59),Z2412,Z3641⟩,⟨(R u16 Z778 16),Z1585,(R (R Z2697 u100 100) u124 124),Z3874⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3983,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1016,(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨⟨Z471,Z4065,Z471,Z471⟩,Z1193,Z2222,Z3458⟩,⟨(R Z639 u5 5),(R u85 Z1482 85),Z2579,Z3690⟩,⟨(R u16 Z796 16),(R (R Z1655 u80 80) u92 92),Z2790,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z920,Z1765,Z2851⟩,⟨⟨Z258,Z4009,Z258,Z258⟩,Z1076,(R u101 Z1999 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4093,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1224,(R Z2355 u42 42),Z3521⟩,⟨(R u16 Z684 16),Z1536,Z2644,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,(R (R u36 Z1842 36) u44 44),Z2906⟩,⟨⟨Z335,Z4029,Z335,Z335⟩,(R u85 Z1110 85),Z2051,Z3323⟩,⟨⟨Z539,Z4134,Z539,Z539⟩,Z1320,Z2375,Z3578⟩,⟨(R u16 Z731 16),(R u63 Z1557 63),Z2662,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,Z982,(R u37 Z1906 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1159 85),(R (R u106 Z2168 106) u122 122),Z3417⟩,⟨⟨Z560,Z4154,Z560,Z560⟩,Z1387,Z2426,Z3654⟩,⟨(R u16 Z783 16),(R Z1601 u127 127),(R u37 (R u21 Z2716 21) 37),Z3881⟩⟩,⟨⟨⟨Z158,Z3987,Z158,Z158⟩,Z1031,(R u101 Z1941 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z484 u42 42),Z4071,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1200,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3475⟩,⟨Z648,(R u85 Z1493 85),(R Z2588 u122 122),Z3721⟩,⟨Z830,Z1659,Z2794,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,Z1785,Z2875⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u21 Z1081 21),(R u36 Z2016 36),Z3305⟩,⟨⟨Z516,(R Z4097 u124 124),Z516,Z516⟩,Z1228,(R u106 Z2361 106),Z3528⟩,⟨Z702,Z1540,Z2648,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R u37 Z1879 37),Z2910⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,(R Z2058 u100 100),Z3330⟩,⟨⟨Z544,(R Z4138 u124 124),Z544,Z544⟩,(R (R Z1338 u92 92) u122 122),(R u63 Z2388 63),Z3613⟩,⟨Z763,(R u63 Z1563 63),(R u36 Z2666 36),Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3973,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,(R u37 Z1911 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u65 Z447 65),Z4055,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1169 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3427⟩,⟨⟨(R u16 Z566 16),Z4158,(R u16 Z566 16),(R u16 Z566 16)⟩,(R Z1391 u92 92),(R (R Z2456 u44 44) u64 64),Z3661⟩,⟨(R u16 Z788 16),(R u16 Z1609 16),(R u101 (R u85 Z2746 85) 101),Z3886⟩⟩,⟨⟨⟨Z172,Z3992,Z172,Z172⟩,(R Z1039 u92 92),(R u37 Z1961 37),Z3193⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,Z1206,(R u101 Z2311 101),Z3500⟩,⟨Z660,Z1503,(R Z2593 u122 122),Z3742⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2799,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3937 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,Z1810,(R Z2885 u64 64)⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,Z1102,Z2025,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,(R u121 Z1271 121),(R u106 Z2367 106),Z3563⟩,⟨Z714,Z1544,(R u36 Z2653 36),Z3823⟩⟩,⟨⟨⟨Z87,(R Z3958 u124 124),Z87,Z87⟩,Z968,(R u101 Z1891 101),(R u121 Z2937 121)⟩,⟨⟨(R Z401 u80 80),Z4040,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1141 21),(R u121 (R u106 Z2100 106) 121),Z3338⟩,⟨⟨Z548,Z4144,Z548,Z548⟩,Z1358,(R u63 Z2394 63),Z3620⟩,⟨(R Z773 u80 80),(R u63 Z1572 63),Z2677,Z3864⟩⟩,⟨⟨⟨Z141,(R Z3978 u124 124),Z141,Z141⟩,(R Z1011 u28 28),(R u101 Z1933 101),(R u121 Z3040 121)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,Z1182,(R u108 Z2201 108),Z3437⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4165 u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1449 21),(R u108 Z2478 108),Z3668⟩,⟨(R u16 Z792 16),Z1636,Z2767,Z3899⟩⟩,⟨⟨⟨Z179,Z4000,Z179,Z179⟩,(R u85 Z1060 85),(R u101 Z1985 101),Z3204⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,Z1216,Z2325,Z3508⟩,⟨(R Z669 u69 69),Z1516,(R (R Z2616 u49 49) u59 59),Z3758⟩,⟨Z894,(R u36 Z1724 36),(R u63 Z2811 63),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3924,(R u1 Z9 1),(R u1 Z9 1)⟩,Z899,Z1757,Z2838⟩,⟨⟨(R Z192 u100 100),Z4006,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R Z3210 u122 122)⟩,⟨⟨Z502,Z4089,Z502,Z502⟩,Z1221,(R Z2350 u42 42),Z3515⟩,⟨(R u16 Z675 16),Z1530,Z2641,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,(R u36 Z1828 36),Z2897⟩,⟨⟨Z331,Z4026,Z331,Z331⟩,(R u85 Z1107 85),Z2045,Z3319⟩,⟨⟨Z531,(R Z4130 u124 124),Z531,Z531⟩,Z1305,(R u106 Z2372 106),Z3572⟩,⟨(R Z723 u80 80),Z1550,Z2658,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,Z979,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z408 1),Z4045,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u108 (R u106 Z2156 106) 108),Z3403⟩,⟨⟨Z556,Z4150,Z556,Z556⟩,(R (R Z1367 u25 25) u59 59),Z2415,Z3645⟩,⟨(R u16 Z780 16),Z1587,(R (R Z2698 u100 100) u124 124),Z3875⟩⟩,⟨⟨⟨Z155,Z3984,Z155,Z155⟩,Z1018,(R u101 Z1938 101),(R u121 Z3150 121)⟩,⟨⟨Z473,Z4066,Z473,Z473⟩,Z1195,(R u108 (R u106 Z2250 106) 108),Z3469⟩,⟨(R Z642 u5 5),(R u85 Z1487 85),Z2580,Z3716⟩,⟨(R u16 Z797 16),(R Z1656 u80 80),Z2791,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,(R u36 Z1770 36),(R Z2856 u127 127)⟩,⟨⟨Z284,Z4010,Z284,Z284⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,Z1225,(R u106 Z2356 106),Z3522⟩,⟨(R u16 Z685 16),Z1537,Z2645,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3948,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,(R (R u36 Z1843 36) u44 44),Z2907⟩,⟨⟨Z343,Z4030,Z343,Z343⟩,(R u85 Z1111 85),Z2052,Z3325⟩,⟨⟨Z541,Z4135,Z541,Z541⟩,Z1331,Z2379,Z3579⟩,⟨(R u16 Z734 16),Z1559,(R u36 Z2663 36),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3968,(R u65 Z118 65),(R u65 Z118 65)⟩,Z983,(R u37 Z1907 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z437 65),Z4050,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1166 85),Z2170,Z3420⟩,⟨⟨Z562,Z4155,Z562,Z562⟩,(R Z1388 u92 92),(R Z2429 u127 127),Z3656⟩,⟨(R u16 Z784 16),(R Z1603 u127 127),(R u101 (R u85 Z2736 85) 101),Z3883⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3988,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1036 u92 92),Z1957,Z3186⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,Z1201,(R u37 Z2285 37),Z3488⟩,⟨Z651,Z1496,(R Z2589 u122 122),Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2796,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1791,(R Z2880 u64 64)⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u21 Z1083 21),(R u36 Z2017 36),Z3306⟩,⟨⟨Z518,(R Z4098 u124 124),Z518,Z518⟩,Z1231,(R u106 Z2362 106),Z3540⟩,⟨Z703,Z1541,Z2649,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z959,(R u37 (R Z1888 u5 5) 37),Z2911⟩,⟨⟨(R Z352 u69 69),Z4035,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1130 21),(R Z2060 u100 100),Z3333⟩,⟨⟨Z545,Z4139,Z545,Z545⟩,(R Z1339 u122 122),Z2389,Z3614⟩,⟨Z766,(R u63 Z1566 63),(R u36 Z2667 36),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3974,(R u65 Z129 65),(R u65 Z129 65)⟩,Z995,(R u37 Z1913 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u65 Z449 65),Z4056,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1170 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3430⟩,⟨⟨Z567,Z4159,Z567,Z567⟩,(R Z1392 u92 92),(R u108 Z2467 108),Z3663⟩,⟨(R u16 Z789 16),(R u16 Z1614 16),Z2753,Z3895⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R Z1040 u92 92),(R u37 Z1970 37),Z3198⟩,⟨⟨(R u106 Z492 106),(R Z4076 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1213,(R u101 Z2317 101),Z3501⟩,⟨Z663,Z1511,Z2594,Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),Z2802,(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z930,Z1811,Z2887⟩,⟨⟨(R Z294 u69 69),Z4020,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1103 85),(R u36 Z2028 36),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,(R u121 Z1274 121),(R u106 Z2368 106),Z3564⟩,⟨(R Z718 u80 80),Z1545,Z2654,Z3824⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z969,(R u101 Z1894 101),(R u121 Z2938 121)⟩,⟨⟨(R Z403 u80 80),Z4041,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3339⟩,⟨⟨Z550,(R Z4145 u124 124),Z550,Z550⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u63 Z2399 63),Z3632⟩,⟨(R Z774 u80 80),Z1580,Z2680,Z3866⟩⟩,⟨⟨⟨Z149,Z3979,Z149,Z149⟩,(R Z1013 u28 28),(R u101 Z1934 101),(R u121 Z3041 121)⟩,⟨⟨Z460,Z4061,Z460,Z460⟩,Z1187,(R u108 Z2204 108),Z3439⟩,⟨(R u108 Z600 108),(R (R Z1470 u25 25) u61 61),(R Z2485 u80 80),Z3670⟩,⟨(R u16 Z793 16),Z1647,Z2768,Z3900⟩⟩,⟨⟨⟨Z181,Z4001,Z181,Z181⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z498 106),Z4085,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1217,Z2329,Z3509⟩,⟨(R Z670 u69 69),Z1519,(R (R Z2618 u49 49) u59 59),Z3759⟩,⟨Z895,(R u36 Z1728 36),(R u63 Z2814 63),Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
