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
private def s2652399 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 170427993604118) (lf 9445818464107210014896) (lf 12885688384)) (node (lf 10134659219) (lf 140750441906352) (lf 3490073) (lf 10134659219)) (node (lf 1946361873) (lf 7583965201) (lf 3441023) (lf 1946361873)) (node (lf 1433763) (lf 9076870067985174806694) (lf 126454441230366) (lf 1433763))) (node (node (lf 4630814725) (lf 9224227824150620029082) (lf 827445) (lf 16107724912)) (node (lf 10537312389) (lf 6912925767) (lf 3424567) (lf 10537312389)) (node (lf 1351717) (lf 1540282755446259734) (lf 126453501706256) (lf 1351717)) (node (lf 11879702695) (lf 15638257833) (lf 786467) (lf 11879702695))) (node (node (lf 13355835527) (lf 103915996946589) (lf 1153060609606910140) (lf 15772450916)) (node (lf 100065692762246) (lf 1794255) (lf 3293515) (lf 100065692762246)) (node (lf 1368103) (lf 6510338135) (lf 15301640216) (lf 1368103)) (node (lf 132503030849705) (lf 110016824868412175078228012) (lf 11274993704) (lf 132503030849705))) (node (node (lf 86321394720901) (lf 106115691372703) (lf 3219847) (lf 86321394720901)) (node (lf 990895282651873428) (lf 1695823) (lf 3424615) (lf 990895282651873428)) (node (lf 1384489) (lf 1044961022799544484) (lf 125354795368476) (lf 1384489)) (node (lf 12148170899) (lf 110620845065368920025317422) (lf 15772057652) (lf 12148170899)))) (node (node (node (lf 1597573) (lf 1107989974220161174) (lf 2056439) (lf 15772155968)) (node (lf 12013756563) (lf 1630403) (lf 3375401) (lf 12013756563)) (node (lf 6510092317) (lf 114912791199888) (lf 9663873040) (lf 6510092317)) (node (lf 1053944579064430754) (lf 57731273498665) (lf 11274616867) (lf 1053944579064430754))) (node (node (lf 13221568645) (lf 106115557187765) (lf 2105591) (lf 15301640278)) (node (lf 47830433718291) (lf 126457193447558) (lf 3309887) (lf 47830433718291)) (node (lf 88255274378863047984037892) (lf 9224371956933029675162) (lf 10469212184) (lf 88255274378863047984037892)) (node (lf 11745419407) (lf 16175145129) (lf 15435874339) (lf 11745419407))) (node (node (lf 1122313) (lf 9298023808194401632412) (lf 25636487262) (lf 131956831289446)) (node (lf 1261021641035644936) (lf 1053962173398220994) (lf 3424599) (lf 1261021641035644936)) (node (lf 88859811084653856798556166) (lf 6376087639) (lf 16107044888) (lf 88859811084653856798556166)) (node (lf 106114751766697) (lf 139104396091597) (lf 15771959336) (lf 106114751766697))) (node (node (lf 918828892453707908) (lf 864796144299327662) (lf 3326211) (lf 918828892453707908)) (node (lf 855771350710796430) (lf 14966989007) (lf 3211631) (lf 855771350710796430)) (node (lf 10920940892388331913224) (lf 61029808136231) (lf 131951865233436) (lf 10920940892388331913224)) (node (lf 6863008549520194945170) (lf 131407143362735) (lf 12214362166) (lf 6863008549520194945170)))) (node (node (node (lf 1335443) (lf 1531963) (lf 2056403) (lf 1597526)) (node (lf 29139004497941) (lf 6778626117) (lf 3506473) (lf 29139004497941)) (node (lf 6510092305) (lf 1810629) (lf 92368640737296) (lf 6510092305)) (node (lf 15906250925) (lf 7584161893) (lf 12214255651) (lf 15906250925))) (node (node (lf 13221798021) (lf 139100906021045) (lf 16980598971) (lf 16912449622)) (node (lf 47832447000599) (lf 1477237857751449608) (lf 3375433) (lf 47832447000599)) (node (lf 99517145063557) (lf 68725987057693) (lf 11274616856) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 1958123) (lf 16107462768) (lf 8781505959783715618958))) (node (node (lf 22541666230281) (lf 4362592287) (lf 17249050865) (lf 138554572243056)) (node (lf 120407194837147) (lf 7315497029) (lf 3440987) (lf 120407194837147)) (node (lf 127005338443943) (lf 1585320401457348688) (lf 10940022812) (lf 127005338443943)) (node (lf 132504104607917) (lf 8855504637150434525356) (lf 105565196386356) (lf 132504104607917))) (node (node (lf 96217938911367) (lf 1441187619047702576) (lf 3514795) (lf 96217938911367)) (node (lf 999903581552427150) (lf 13893165199) (lf 3482023) (lf 999903581552427150)) (node (lf 8560081976655523119240) (lf 128108608413863) (lf 92369580261406) (lf 8560081976655523119240)) (node (lf 103366241173668) (lf 62129856913457) (lf 125356540198966) (lf 103366241173668)))) (node (node (node (lf 1409359877) (lf 12819325083) (lf 1728691) (lf 15302418532)) (node (lf 99516339626131) (lf 15369543813) (lf 3375413) (lf 99516339626131)) (node (lf 1351843) (lf 52232641372183) (lf 13087408144) (lf 1351843)) (node (lf 15906349229) (lf 15638257893) (lf 1597475) (lf 15906349229))) (node (node (lf 11208302727) (lf 139101174472885) (lf 141304224653533) (lf 1925216)) (node (lf 84022336846697872777953286) (lf 1679555) (lf 3539273) (lf 84022336846697872777953286)) (node (lf 125906229436549) (lf 16980353181) (lf 548888) (lf 125906229436549)) (node (lf 62126769446953) (lf 68727060930661) (lf 100066832859176) (lf 62126769446953))) (node (node (lf 92918464454791) (lf 96111964126363120197550110) (lf 141304157569216) (lf 92918464454791)) (node (lf 1286173) (lf 13758931085) (lf 3473761) (lf 1286173)) (node (lf 127005875364007) (lf 125909316706469) (lf 105563585773596) (lf 127005875364007)) (node (lf 132504104607889) (lf 7584211047) (lf 12080382004) (lf 132504104607889))) (node (node (lf 936845489248256140) (lf 1153027620231151792) (lf 3211543) (lf 936845489248256140)) (node (lf 4362330137) (lf 7583965263) (lf 3219847) (lf 4362330137)) (node (lf 10994736881380318609442) (lf 9076870068535266394278) (lf 13087522846) (lf 10994736881380318609442)) (node (lf 103366241058964) (lf 13577312605488242360368) (lf 138550679928886) (lf 103366241058964))))) (node (node (node (node (lf 1106053) (lf 1396149973036613654) (lf 8892402629997261095088) (lf 125357211287616)) (node (lf 14161191059) (lf 565315) (lf 3178789) (lf 14161191059)) (node (lf 4362313753) (lf 132505178595473) (lf 3473791) (lf 4362313753)) (node (lf 1532079) (lf 1908841) (lf 15771877406) (lf 1532079))) (node (node (lf 9463472261) (lf 1548349) (lf 2023655) (lf 16912449603)) (node (lf 12147990677) (lf 5839052807) (lf 3473719) (lf 12147990677)) (node (lf 29140078370853) (lf 1540282755446259734) (lf 15771762704) (lf 29140078370853)) (node (lf 12819243183) (lf 16175145189) (lf 1335392) (lf 12819243183))) (node (node (lf 11208417415) (lf 139100905971885) (lf 1153060609606779068) (lf 131956697071716)) (node (lf 1677910037) (lf 1925327) (lf 3342667) (lf 1677910037)) (node (lf 30239724216359) (lf 53332690001951) (lf 15435874328) (lf 30239724216359)) (node (lf 106114751783057) (lf 139104396091621) (lf 11275075624) (lf 106114751783057))) (node (node (lf 95118293082253) (lf 106115691307167) (lf 3227907) (lf 95118293082253)) (node (lf 8117414155484147122316) (lf 5302181903) (lf 3457383) (lf 8117414155484147122316)) (node (lf 10920940892388331929636) (lf 1062975421309026468) (lf 126454307012636) (lf 10920940892388331929636)) (node (lf 12550856883) (lf 132507192058063) (lf 131953475846196) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 1107986125593821334) (lf 2023651) (lf 131954281152576)) (node (lf 7748434236364146507923) (lf 1728707) (lf 3408169) (lf 7748434236364146507923)) (node (lf 4362280977) (lf 1794259) (lf 85771570872336) (lf 4362280977)) (node (lf 1417261) (lf 7584161895) (lf 11275624488) (lf 1417261))) (node (node (lf 11074117765) (lf 106115557187741) (lf 2105577) (lf 15435874390)) (node (lf 30238650343447) (lf 1477237857751449668) (lf 3375425) (lf 30238650343447)) (node (lf 99517413531813) (lf 1810525) (lf 10603446296) (lf 99517413531813)) (node (lf 16040452263) (lf 1080992019110461608) (lf 15436374118) (lf 16040452263))) (node (node (lf 2751537159) (lf 1564735) (lf 25636487230) (lf 138553901154406)) (node (lf 1269787) (lf 5436448837) (lf 3473751) (lf 1269787)) (node (lf 88859811120685952352403462) (lf 6376054863) (lf 16912449560) (lf 88859811120685952352403462)) (node (lf 97318390276241) (lf 139104396091565) (lf 131952670539816) (lf 97318390276241))) (node (node (lf 87420906365063) (lf 864796144299262110) (lf 3350935) (lf 87420906365063)) (node (lf 999886538786652302) (lf 16040730831) (lf 3375473) (lf 999886538786652302)) (node (lf 97318121824421) (lf 1612349146718330950) (lf 138548935098396) (lf 97318121824421)) (node (lf 1482805) (lf 1080995317913600174) (lf 13087719478) (lf 1482805)))) (node (node (node (lf 1597587) (lf 12819341499) (lf 2056371) (lf 786499)) (node (lf 29138736029701) (lf 6778560517) (lf 3522857) (lf 29138736029701)) (node (lf 1335331) (lf 1810581) (lf 98965710602256) (lf 1335331)) (node (lf 12684992677) (lf 7047258153) (lf 12215148598) (lf 12684992677))) (node (node (lf 1105927) (lf 139100906021021) (lf 1135045110511911098) (lf 15301640288)) (node (lf 47832446984211) (lf 1477237857751433224) (lf 3424585) (lf 47832446984211)) (node (lf 125906229469349) (lf 16980353243) (lf 12080021528) (lf 125906229469349)) (node (lf 1450033) (lf 1925347) (lf 16912449571) (lf 1450033))) (node (node (lf 1677860873) (lf 4228341815) (lf 17249050817) (lf 1677860873)) (node (lf 102814874558611) (lf 14027432133) (lf 3318163) (lf 102814874558611)) (node (lf 100616656707719) (lf 15504023779) (lf 92369446043676) (lf 100616656707719)) (node (lf 106114751733905) (lf 9298240007368015970476) (lf 12080144436) (lf 106114751733905))) (node (node (lf 113811198828687) (lf 106115691421873) (lf 3547567) (lf 113811198828687)) (node (lf 8191210140077751713934) (lf 16040845519) (lf 3539313) (lf 8191210140077751713934)) (node (lf 1044928033423917192) (lf 127008828350631) (lf 98966650126366) (lf 1044928033423917192)) (node (lf 103366241173652) (lf 62129856716849) (lf 126456051843126) (lf 103366241173652)))) (node (node (node (lf 4630585349) (lf 16845889723) (lf 1126035161941164210) (lf 15435874371)) (node (lf 10537312403) (lf 1026932878448541828) (lf 3391797) (lf 10537312403)) (node (lf 1368227) (lf 188022797295686) (lf 9664380944) (lf 1368227)) (node (lf 15906218125) (lf 128108608659625) (lf 1597603) (lf 15906218125))) (node (node (lf 13355786375) (lf 106115557073053) (lf 141304224653501) (lf 16107044960)) (node (lf 100615985488019) (lf 1794253) (lf 3162443) (lf 100615985488019)) (node (lf 6641602578041397330052) (lf 1135028616763637916) (lf 1597464) (lf 6641602578041397330052)) (node (lf 62125695639569) (lf 68727060930637) (lf 105564391079976) (lf 62125695639569))) (node (node (lf 92918464454789) (lf 106115691405495) (lf 3162371) (lf 92918464454789)) (node (lf 6241361941) (lf 15906611405) (lf 3490145) (lf 6241361941)) (node (lf 127005875298439) (lf 130307497435301) (lf 13087506460) (lf 127005875298439)) (node (lf 8855301943827497320616) (lf 7584211023) (lf 125356405981236) (lf 8855301943827497320616))) (node (node (lf 936845489248256136) (lf 140750441922748) (lf 3375385) (lf 936845489248256136)) (node (lf 6509813785) (lf 6510223437) (lf 3416479) (lf 6509813785)) (node (lf 1433773) (lf 8781695141208057757862) (lf 10603905054) (lf 1433773)) (node (lf 1499191) (lf 13577312604388730732592) (lf 12885450816) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 855784546461073558) (lf 9445818464106941382832) (lf 126456722931776)) (node (lf 10403111059) (lf 581699) (lf 3211559) (lf 10403111059)) (node (lf 6509797401) (lf 132505178579089) (lf 3506559) (lf 6509797401)) (node (lf 1925295) (lf 62129454243941) (lf 131951999451166) (lf 1925295))) (node (node (lf 10000343173) (lf 35738222026805) (lf 2023607) (lf 16913031292)) (node (lf 12147925125) (lf 127007486173319) (lf 3506487) (lf 12147925125)) (node (lf 29139809902597) (lf 1558297154291458074) (lf 131951059927056) (lf 29139809902597)) (node (lf 16040468655) (lf 132506789388457) (lf 15301640227) (lf 16040468655))) (node (node (lf 13355901063) (lf 139100905971869) (lf 1139548160517701820) (lf 138553766936676)) (node (lf 1677910025) (lf 1794243) (lf 3359055) (lf 1677910025)) (node (lf 30239321546759) (lf 6510338127) (lf 876568) (lf 30239321546759)) (node (lf 132504104607919) (lf 132507057823949) (lf 125355600674856) (lf 132504104607919))) (node (node (lf 112710479126669) (lf 105015911309471) (lf 3252619) (lf 112710479126669)) (node (lf 990895282651824268) (lf 100949364644900102929432590) (lf 3506535) (lf 990895282651824268)) (node (lf 10920940888539839889416) (lf 1062977070777794724) (lf 10469859356) (lf 10920940888539839889416)) (node (lf 12282388627) (lf 132507192058031) (lf 138550545711156) (lf 12282388627)))) (node (node (node (lf 1335431) (lf 1107989974220062870) (lf 2023603) (lf 138551351017536)) (node (lf 1220629) (lf 1859779) (lf 3424553) (lf 1220629)) (node (lf 6509764625) (lf 1728659) (lf 86871082516496) (lf 6509764625)) (node (lf 11879686309) (lf 62129454243881) (lf 12080021539) (lf 11879686309))) (node (node (lf 13221601413) (lf 139101174472891) (lf 17181884648) (lf 1925206)) (node (lf 47830836387863) (lf 1477224662940811272) (lf 3178821) (lf 47830836387863)) (node (lf 95119098552453) (lf 68725987057755) (lf 286744) (lf 95119098552453)) (node (lf 16040583343) (lf 893035) (lf 1925155) (lf 16040583343))) (node (node (lf 1677795333) (lf 4362592311) (lf 25636356158) (lf 16108052592)) (node (lf 87421711769747) (lf 7315529805) (lf 3490135) (lf 87421711769747)) (node (lf 100617059377319) (lf 6376054815) (lf 86871887822876) (lf 100617059377319)) (node (lf 132503030833321) (lf 139104127590605) (lf 138549740404776) (lf 132503030833321))) (node (node (lf 96217938927759) (lf 1581121) (lf 3449251) (lf 96217938927759)) (node (lf 999903581552459926) (lf 14966972615) (lf 3441009) (lf 999903581552459926)) (node (lf 792726454291169416) (lf 1612349146718330918) (lf 10603487262) (lf 792726454291169416)) (node (lf 1387141674136010772) (lf 1076488969238724782) (lf 12214517814) (lf 1387141674136010772)))) (node (node (node (lf 873787397950718084) (lf 12685107379) (lf 1859795) (lf 1597536)) (node (lf 29139004465157) (lf 11953940561512599404548) (lf 3244331) (lf 29139004465157)) (node (lf 303139) (lf 1613973) (lf 100065222246416) (lf 303139)) (node (lf 11611185293) (lf 7584161833) (lf 12885426211) (lf 11611185293))) (node (node (lf 2617434119) (lf 106115557138605) (lf 2072701) (lf 15435874400)) (node (lf 47832447049751) (lf 12175328519692063703106) (lf 3457353) (lf 47832447049751)) (node (lf 125905424130181) (lf 14832853149) (lf 12214255640) (lf 125905424130181)) (node (lf 62125695688745) (lf 2056427) (lf 16912769148) (lf 62125695688745))) (node (node (lf 2751602697) (lf 4228309039) (lf 141304224686273) (lf 2751602697)) (node (lf 102815008776339) (lf 15906513101) (lf 3375457) (lf 102815008776339)) (node (lf 127005875314855) (lf 8634112179769926238370) (lf 98966515908636) (lf 127005875314855)) (node (lf 132504104607913) (lf 9298226494919463764140) (lf 13087703092) (lf 132504104607913))) (node (node (lf 792713258540826760) (lf 141300197744817) (lf 3383707) (lf 792713258540826760)) (node (lf 2080612377) (lf 16040714383) (lf 3252619) (lf 2080612377)) (node (lf 1044931881915957384) (lf 131407143297191) (lf 100066161770526) (lf 1044931881915957384)) (node (lf 99517749035156) (lf 13577312605488510992464) (lf 15772074038) (lf 99517749035156)))) (node (node (node (lf 2483200005) (lf 12550824091) (lf 1024101) (lf 15436636262)) (node (lf 12147925139) (lf 1630279) (lf 3522869) (lf 12147925139)) (node (lf 1466531) (lf 188022797295638) (lf 9664462864) (lf 1466531)) (node (lf 1433647) (lf 16175145191) (lf 704547) (lf 1433647))) (node (node (lf 10134610055) (lf 139101174472877) (lf 141304224522429) (lf 16912449632)) (node (lf 100615985488007) (lf 1925325) (lf 3195211) (lf 100615985488007)) (node (lf 8412490009117514285188) (lf 1826911) (lf 704536) (lf 8412490009117514285188)) (node (lf 106114751783081) (lf 68727060930605) (lf 11274838056) (lf 106114751783081))) (node (node (lf 79174032212100) (lf 106115691405471) (lf 3187075) (lf 79174032212100)) (node (lf 846763051944411276) (lf 14832738445) (lf 3514795) (lf 846763051944411276)) (node (lf 6715398561535624495238) (lf 1062977070778040516) (lf 10469687324) (lf 6715398561535624495238)) (node (lf 12282405043) (lf 7584210991) (lf 126455917625396) (lf 12282405043))) (node (node (lf 936845489248239752) (lf 1153027620231151792) (lf 3408153) (lf 936845489248239752)) (node (lf 6509813777) (lf 7583965261) (lf 3359103) (lf 6509813777)) (node (lf 1417379) (lf 9076843046387410583718) (lf 10603986974) (lf 1417379)) (node (lf 170428463505446) (lf 141303419363565) (lf 13087801408) (lf 170428463505446))))) (node (node (node (node (lf 1335429) (lf 1107989974220161190) (lf 9445818463007429755056) (lf 12885778496)) (node (lf 14161207443) (lf 1614019) (lf 3309863) (lf 14161207443)) (node (lf 6509797393) (lf 131955422773452) (lf 3539327) (lf 6509797393)) (node (lf 1532067) (lf 7047274597) (lf 138549069316126) (lf 1532067))) (node (node (lf 11074084997) (lf 35738221977645) (lf 16577781943) (lf 786518)) (node (lf 1237015) (lf 113263053914246) (lf 3522871) (lf 1237015)) (node (lf 55528894308389) (lf 14967070875) (lf 138548129792016) (lf 55528894308389)) (node (lf 12819226791) (lf 15638241449) (lf 15302156388) (lf 12819226791))) (node (node (lf 13356032135) (lf 139100905906333) (lf 1153060608667254972) (lf 15772467302)) (node (lf 1677893641) (lf 1925339) (lf 3359063) (lf 1677893641)) (node (lf 56628540153895) (lf 6510338079) (lf 1925144) (lf 56628540153895)) (node (lf 132503030849681) (lf 132507057823917) (lf 126455112319016) (lf 132503030849681))) (node (node (lf 918828891648401540) (lf 105015642808479) (lf 3293443) (lf 918828891648401540)) (node (lf 105014032031895) (lf 14027448519) (lf 3309933) (lf 105014032031895)) (node (lf 10920940892388331929608) (lf 1892455) (lf 15771861020) (lf 10920940892388331929608)) (node (lf 12550824083) (lf 132507191861423) (lf 105565330604086) (lf 12550824083)))) (node (node (node (lf 1597575) (lf 9076653868811560468630) (lf 2056419) (lf 704579)) (node (lf 29138736029715) (lf 1613893) (lf 3457321) (lf 29138736029715)) (node (lf 6510092313) (lf 1728709) (lf 10939924496) (lf 6510092313)) (node (lf 12685025453) (lf 7047274537) (lf 12080930868) (lf 12685025453))) (node (node (lf 11074183301) (lf 103916399665309) (lf 16980599003) (lf 16107044950)) (node (lf 47830433718279) (lf 1477237857080344584) (lf 3227973) (lf 47830433718279)) (node (lf 125905692598437) (lf 68725987057741) (lf 1335320) (lf 125905692598437)) (node (lf 16040452239) (lf 1941739) (lf 1925283) (lf 16040452239))) (node (node (lf 2751537157) (lf 4362592303) (lf 210014103650366) (lf 16913358972)) (node (lf 102815008792731) (lf 6241755205) (lf 3539287) (lf 102815008792731)) (node (lf 96218610196615) (lf 14967062734) (lf 10469269532) (lf 96218610196615)) (node (lf 106114751766673) (lf 139104127590573) (lf 100067638165556) (lf 106114751766673))) (node (node (lf 113810124972175) (lf 4362592317) (lf 3482023) (lf 113810124972175)) (node (lf 999903581552459918) (lf 16040714439) (lf 3457393) (lf 999903581552459918)) (node (lf 1044931881915957412) (lf 1612345848116068390) (lf 10940039198) (lf 1044931881915957412)) (node (lf 103915996995749) (lf 1974385) (lf 12214599734) (lf 103915996995749)))) (node (node (node (lf 1089541) (lf 16845873339) (lf 1859763) (lf 15301640259)) (node (lf 10182728842672787832836) (lf 15369609413) (lf 3309867) (lf 10182728842672787832836)) (node (lf 319523) (lf 120960373522580) (lf 105562780467216) (lf 319523)) (node (lf 15906218149) (lf 132506789404901) (lf 12886237248) (lf 15906218149))) (node (node (lf 10134560903) (lf 106115557138589) (lf 141304224768237) (lf 876640)) (node (lf 47832446984199) (lf 1695949) (lf 3490121) (lf 47832446984199)) (node (lf 125906229502117) (lf 16980353229) (lf 12885426200) (lf 125906229502117)) (node (lf 62125695672361) (lf 1941613) (lf 98967321215016) (lf 62125695672361))) (node (node (lf 2751668233) (lf 4228309023) (lf 17248952513) (lf 2751668233)) (node (lf 981886983818403986) (lf 15906480325) (lf 3440993) (lf 981886983818403986)) (node (lf 127004935774343) (lf 1876069) (lf 100066027552796) (lf 127004935774343)) (node (lf 132503030800529) (lf 1957999) (lf 12080300084) (lf 132503030800529))) (node (node (lf 7674638247921714299016) (lf 106115624304816) (lf 3178773) (lf 7674638247921714299016)) (node (lf 6509813789) (lf 8781650092566125265038) (lf 3449251) (lf 6509813789)) (node (lf 1044931881915941000) (lf 9076870068535266394310) (lf 105563719991326) (lf 1044931881915941000)) (node (lf 846776247694688404) (lf 13577312605488510992432) (lf 131953610063926) (lf 846776247694688404)))) (node (node (node (lf 4630683653) (lf 16845856923) (lf 1024053) (lf 16107044931)) (node (lf 99516339626117) (lf 5839118407) (lf 3359031) (lf 99516339626117)) (node (lf 1859747) (lf 188022327394326) (lf 125353990062096) (lf 1859747)) (node (lf 3288719399) (lf 132506789404841) (lf 1335382) (lf 3288719399))) (node (node (lf 11208351879) (lf 139101174472861) (lf 1153060609606910172) (lf 126459138850916)) (node (lf 86871553228934) (lf 1695939) (lf 3244363) (lf 86871553228934)) (node (lf 8412526040113556504708) (lf 6510338139) (lf 786456) (lf 8412526040113556504708)) (node (lf 97318524493969) (lf 62129722466349) (lf 13087604776) (lf 97318524493969))) (node (node (lf 92368171745412) (lf 106115691372719) (lf 3195139) (lf 92368171745412)) (node (lf 990878240020267148) (lf 15906480269) (lf 3359079) (lf 990878240020267148)) (node (lf 8486285992611741450374) (lf 1062977070778040484) (lf 10469769244) (lf 8486285992611741450374)) (node (lf 12550840499) (lf 7449927759) (lf 12080472116) (lf 12550840499))) (node (node (lf 1543675923) (lf 140750441922736) (lf 3473689) (lf 1543675923)) (node (lf 6510092319) (lf 7584096337) (lf 3383707) (lf 6510092319)) (node (lf 1532077) (lf 9076870068535266164902) (lf 125354929586206) (lf 1532077)) (node (lf 170428463505430) (lf 9445818464107210014928) (lf 12885606464) (lf 170428463505430))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x832329c2a10635 0x822102c205081a 0x4c40fc420d83ba 0x95c2264655813e) (w 0x196616c80668caf 0x131a1a1c3430641 0x138c1b7465b89fe 0x127a237c4cb08de)) (q (w 0x7fc23d865d89fe 0x19861a386568cbf 0x5e412a814303f9 0x119424184950252) (w 0x422d846308ba 0x103420b83788253 0x120e32d847a8287 0x132423685010899))) (q (q (w 0x199605a81fe8cc7 0xc72333c4ff09f9 0x2d41a686698cc6 0xd0e05683428cd7) (w 0x18f4336c4530c01 0x19c6204843e8cdf 0x97612e82630311 0x19ce27e84ff09a9)) (q (w 0x19d623a84fd0899 0x19de27184f10995 0x113226dc4dd09b5 0x11e405c4679849a) (w 0x11e609581888173 0x62233dc40d03e5 0x127c0fe467d8392 0x1a0627f84ea8cff)))) (q (q (q (w 0x1302341c3c3088d 0x5e415a849709a6 0x1a1e0f081f28d0b 0x27400a4689813a) (w 0xb8e171831a8d17 0x110a346c2390885 0x10c40c4468f848a 0x1a4e0c681888d23)) (q (w 0xdfa24dc4fb0935 0x7ca27dc155084e 0x150234ac1dd048a 0x46c0b946978772) (w 0x13fc26f46998232 0x125e24b81788d37 0x5d2340c68109f9 0x4ac0bb469d82ae))) (q (q (w 0x131c18e469f8392 0x15e400a46a188ea 0x8fc140456f8ade 0x1a2e052868a8af3) (w 0x1502351c3d50805 0x107c2a546a5883a 0x19fe23a867e8d4f 0x9da354c24d03f9)) (q (w 0xd3a355c1a70342 0x3a41768327864e 0x11cc26746ad81e2 0xc6a357c4a70646) (w 0x1ace26386b18682 0x14aa35ac4210a81 0x133418d46b781fe 0xd040fe84a508e2))))) (q (q (q (q (w 0x1ec2844471849a 0x55423885348d73 0x1af627b84c88d77 0x1b0618d86bf8a02) (w 0x1b0e23a84c70635 0x1282362c4f70965 0x7f4250c50109ee 0x15435c46c7889a)) (q (w 0x1ae625882b10092 0x198405380f10a55 0x11d426384fd0642 0x14c429a83950d72) (w 0x69c0d0815102b2 0x1422364c2ff0682 0xac40e7805580aa 0x1b0c365c4b10d72))) (q (q (w 0xa7410481e30312 0x1a5a366c3410a8e 0xf4c14783fb06ba 0x1ae436582ab0366) (w 0xfbc2a384b109d6 0x1a5e1ca854b05fe 0x1134053824b0d99 0x11d426384fd0642)) (q (w 0x5841ca815d0d2e 0xd04023811b053a 0x107414a469785fe 0xad425d845d095a) (w 0xd4400d832f065a 0x12c426a82b10556 0x14e42a286b308ea 0xf4a00dc2ff0682)))) (q (q (q (w 0x12ee1ae8361032e 0xf4c0c8819702ed 0x8ac06980e28d67 0x4bc03d81890cb2) (w 0x124359835f02d6 0xcac1988529055a 0x46c25884d506a2 0x12ec147854b05fe)) (q (w 0x106a069c54707de 0x3cc04480d50866 0x1984053824b0a56 0x131c27e8321089a) (w 0xa6400a80d308ea 0x150425d8315061e 0x55429a801b0722 0x152c36486970a62))) (q (q (w 0x151c08d853708a6 0x10b417082c1056e 0xa9c17882e705da 0xa7402383730512) (w 0x14f41a083710846 0x90c0c4401b87de 0x106421e83168113 0x1aea069c1f503f2)) (q (w 0x4ea06ac141053a 0xd741b083cf005e 0x1a2c29984210a82 0x13dc24640e38512) (w 0x58c21ec4ed02d7 0xd841db812107f6 0x1b0c244448d86ba 0x34c29944fd8682)))))) (q (q (q (q (q (w 0x58c2a08121024e 0x8c404440d3891a 0x34a0b1c1f30113 0x46c14e80e309fa) (w 0xdcc1b880470282 0x6e41f7826d08b2 0x1b0c25840d38a62 0xe54069828f0556)) (q (w 0xbfc00d80d50a62 0xdc4211829d085a 0x3ba00dc53d0682 0xad419683250196) (w 0x14ac2748461097a 0x92c128824f07c2 0x1344280844d0892 0x32e1a085390a8a))) (q (q (w 0x34e23684c90635 0xd4206ac2fb0196 0xd0426b80cb065e 0x152c1a0829d01a6) (w 0xbc4170829d01aa 0x11c14482a705da 0x14dc2a5853d0682 0x6c2a4845708a2)) (q (w 0xdc4211842d06ce 0x32e23c81f48037 0x7d2069c2990975 0x12403d40d583ba) (w 0x8c602d817681c7 0xd7a127c1df0311 0x91c0c442e1879a 0x42429b42338466)))) (q (q (q (w 0xf86339844c864b 0x3c4075821904d1 0x866235846881d7 0x7cc13281930311) (w 0x9a60ee820d03ea 0x106a230c0990029 0x136c1a8446983c6 0x11ae33083470a0a)) (q (w 0x129423cc4dd0999 0x21604280c0891b 0x62225dc0990d0d 0x27c34a44bd83c6) (w 0x1346211842c899b 0x95c36344d786e2 0x96c13d44e9868e 0x16141a1862e89fb))) (q (q (w 0x2c435685748ce7 0x131c1a18321014e 0xe5415884b108ea 0x1a1e14e82ff00ae) (w 0xc84246c48d0401 0xd0434346978162 0x1ace1a086968d0f 0x1ae62fb84710c15)) (q (w 0x124425bc4dd096d 0xbfc0b382b10d77 0x179a361c1b9072a 0x8ec12e46c98d2e) (w 0x2365c28104fe 0x9e2231c46508c6 0xffa232c1a70342 0xb541ea43098612))))) (q (q (q (q (w 0x1b0a1ffc401080a 0x33c076440580ae 0x56425e820881db 0x7740f844bd8236) (w 0x124e23984928d9b 0x52253c473094d 0x7cc32a86cf83c2 0x1b460a881888cab)) (q (w 0x17441dc84570bc5 0xe5415846d38bb6 0x1b5e02b86d585fe 0x1b32239c4730939) (w 0xbfc155449d826e 0x5e624a81788db3 0x1b5415783930c85 0x12fc15a449580ae))) (q (q (w 0x1b6e1148188897f 0x1b76120822f0311 0x4c436746558caa 0x32a367c1f903e6) (w 0x32e1da8413042e 0xca2277c4f109dd 0x124c0b2432981a2 0x15c1ca86d50972)) (q (w 0x7ca25cc5bb0c16 0x64c0f946df805e 0x1b8e228842c8dc3 0x12d2372c4530859) (w 0x4142ac46e789e2 0xd7a375c10f0dd3 0x2ac10146ed879e 0x117422d80008ddf)))) (q (q (q (w 0x1176082856a88b7 0x10b2377c2570ddd 0x98413b46f188b2 0x1bd6246831e8de7) (w 0x1b340f9802f08c1 0x123a230c1dd0dba 0xa74358448f89e2 0x1ace35985f88def)) (q (w 0x118608d815908c1 0x195608d865502b9 0x180a37cc0b10401 0x1bee090812706c2) (w 0x1b262ff83410d91 0x174430181270971 0x43c2ff46fd8b76 0x18bc20285c08dff))) (q (q (w 0x10dc23447018bfe 0x1bb41af830f0312 0x1bf425c81210df6 0x114422985bb0ba2) (w 0xa2415382c3021e 0x50408d8423053a 0x135c1b98371008e 0x11a60ac81550036)) (q (w 0x17d430484710c59 0x1bee21086028973 0xa74234810f0d91 0x135c229801b0282) (w 0x54404486ce88d3 0xa2415346c98236 0x56434386b88dfb 0x1ae60a0829d034e))))))) (q (q (q (q (q (q (w 0x46c0ae81dd02c5 0x1bf417887010d72 0x11442298141053a 0xa2408d80470d16) (w 0x58400d84d708d2 0x1824202864c82c7 0x6c0a0829d02c6 0x58e26b845108a6)) (q (w 0x1b22202c10f0b75 0x58c20281550972 0x135c22984690d16 0x50408d829d0512) (w 0x520b1c01b008e 0x10640f083170052 0x4ac0c781f502ee 0x52014c68b0d9e))) (q (q (w 0x7d420d8131061a 0xcec014824f0d16 0xadc16082c30caa 0x54436780cb054e) (w 0xdcc1b8842302aa 0xa2408d80470d16 0x118408285528053 0x11c08d828902ba)) (q (w 0x10742e240cb8b92 0x106c18680150272 0x1a2c0fa84330512 0x93e2e485cd0512) (w 0x140433080f10ae1 0xd0419084c908da 0xa7412781e10182 0xa9c17682f10582)))) (q (q (q (w 0x17042dc80b10512 0x32c0c181a702b2 0x11c00d83730846 0x3060b180290236) (w 0x15ea065c29906c1 0x131c33984e90d0e 0xa7424a84b108ea 0x18c43438650849f)) (q (w 0xc5c147824e880b 0x8dc19d80d701de 0x32c1ea840308b2 0x7d420c81e1002a) (w 0xb9c16082b70d16 0x10b414482a705da 0x198c12b8584849f 0xa741a086870d62))) (q (q (w 0xbfc198846a88d3 0x11a4317855d0af6 0x8dc06b80ef080a 0x4e41ea840308b2) (w 0xadc20d830d002a 0xa9c17682e70582 0x93c0f7842d0512 0x6a40d381a102b2)) (q (w 0x3040bd8183030a 0xdd41b9801b02c6 0x46c0a0804706e2 0x60c0b184330846) (w 0x61414482a70582 0x1a1c2f640d7808e 0x93e08785e683df 0x135c0f785f708ae))))) (q (q (q (q (w 0x6a4060801b01ae 0x1a8a060c159034e 0x78400a84590272 0x108c21681f303f2) (w 0x46c345837506e2 0x3040d0817b02c6 0xa2415382e7056e 0x30413b8047030a)) (q (w 0x1baa060c1a70342 0xb0c23081890452 0x3540f98193054e 0xa4060815d03ba) (w 0x11c08d82890d16 0x6a014c1630036 0xe4c0b240c1821e 0x127c10040d7824e))) (q (q (w 0x107c2fc41ef88ea 0x1016359863086e7 0x1012230c0cd01c1 0x6c0a0829d083e) (w 0x18c03c440582c6 0x29c13080f088d3 0x131c1a183210b0e 0xbb436b84b108ea)) (q (w 0x18c4153834105e2 0x18342e684570ca2 0x11c14e8289083e 0x10140aa81630036) (w 0xa9e210864482c7 0x106a235c3410b81 0x22a236c30d03ca 0x794045c09b019a)))) (q (q (q (w 0x3c42b94475861a 0xc841a1824b014e 0x13c428084cb089a 0x1b5c25984b509ee) (w 0x16dc22b85e30682 0x3040b185d70ba2 0xbb4014801b053a 0x21407840c185e2)) (q (w 0x3ec125857301de 0x2c41a083210cc6 0x55420285d70b9e 0x6c023829d0182) (w 0x10b417882ed0052 0x11c37e83710846 0xa627f84888037 0x95c3354085893e))) (q (q (w 0x58e06880e08183 0x87610f821d0835 0xfda10fc2350db5 0xf740da84490d02) (w 0xd0e16b835e85db 0x11321b8c43d02cd 0x59a128c34d04a2 0x2fa202c39500ae)) (q (w 0xc8221ec011001a 0x87a24ac2a1069a 0x127e13f827b0386 0x1104209818d03e1) (w 0x1b403d44b58322 0x131e1ec84488973 0x1124264c68107f1 0x13a627b850089af)))))) (q (q (q (q (q (w 0x19560bd817f04d5 0x108c1cc835306f9 0x1400180be8cd7 0x1a1e10982488ce7) (w 0x1a2e0ee86df0d99 0x1a8e11c864f043d 0x1ace115823b0311 0x5fc0ef813d03e1)) (q (w 0x114023820a8d73 0x1b3e17783ea8d93 0x13b236dc35306f1 0x13841fb84f789ee) (w 0x1c0627583f88dbf 0xf641dc86df06d9 0x195e1a686568dbf 0x1aca381c3d906d5))) (q (q (w 0x1c1613f828104be 0x7140c486b309f9 0xfda27ec70503a2 0x13a427043f787b2) (w 0xa040e8825c89c3 0x13c427144e984f6 0xa601484de89c7 0x9fa259c4f70965)) (q (w 0x8d410f825d0342 0xa040e7825c89bf 0x1b40d844f184f6 0x137c12e81c309ef) (w 0x8d62788235043e 0x62226fc41303e5 0xa0412d825f03a2 0x564103470784f6)))) (q (q (q (w 0x1c2e12d81888e13 0xc72110c0cf0441 0xf0c220470d8d7e 0x1a4e0d186928e1f) (w 0x195e1a6870d0cad 0x1a4a388c03b06f9 0xa040f981f903be 0x1c5620b81f08e27)) (q (w 0x238bc41703e9 0x71410f42198432 0x1c6e0ad820a8e33 0xa0413f825f043d) (w 0x1c7e03680f08e3b 0x9aa390c06b00f5 0x4e40fa426b8426 0x1c960d582068e47))) (q (q (w 0x77410681a70415 0xfe425982b08e4f 0x1c22180c30107b2 0x109c1064729884e) (w 0x834393826a8e57 0x1b8637081f484d7 0x99c10281a901e1 0x1cbe150836e8e5b)) (q (w 0x9aa0edc18d03b5 0x7740f9872704d2 0x14240dd854884d3 0xe401f807484d7) (w 0x1cc6041841a807f 0x622399c043040d 0xdda39ac23d045a 0x1c64383473786a6))))) (q (q (q (q (w 0xebc22047198e3a 0x9ec0f987130826 0x65409e47138472 0xb432c471d8056) (w 0x196608c871c805b 0x10ca0f4c11d03d1 0xec41f64433876a 0xd56146835487db)) (q (w 0x57214dc2870535 0x46c0af415d8236 0xaa614482a882bf 0xf421f5c3b107d5) (w 0xebc1e943d1875e 0xf561d783d487a7 0x4ea09ec1190279 0x46409f413b8232))) (q (q (w 0x1c76212820c827f 0x1a4a39cc4250859 0xec436746938232 0xf061d683c08d9f) (w 0x5220a5c1170295 0xa0c14a4149822e 0xe1e1c3872e852b 0x12d224ac0ad0929)) (q (w 0x109c25e44b58486 0x1ae60c386b8897b 0xb8a36fc3850dbd 0xe2c18042e38696) (w 0x4a608a81288603 0x2233c4670001 0x130415a400188be 0xad626182b488bf)))) (q (q (q (w 0xb9627f84c505c9 0x2240c4dd0901 0x13d4257400189f2 0x119e2698466895f) (w 0x5222fc4d308bd 0xa2c00a42bf857e 0xa1e14380148517 0x52260c5990029)) (q (w 0xa3400a42898512 0xae615c8014851b 0x52162c2c50029 0x186400a44c38b7e) (w 0x134e2fe8014898b 0x5226ec6250029 0x184400a44f58c42 0x13fe2f5801489f3))) (q (q (w 0x522ccc61d0029 0x185400a453b8a76 0x17562ea80148b7f 0x5228cc5190029) (w 0x4c16440158ab6 0x156e2cd82c88027 0xb22004c0090591 0x16bc2ad400f801e)) (q (w 0xd5608f83548593 0xa32260c1130981 0x162c261428d823e 0x13162d384c48987) (w 0x1372269c59709a5 0x16c427a44dd8b6a 0x13e62cf84f889eb 0x166227fc59309fd)))))))) (q (q (q (q (q (q (q (w 0x14bc29d455b8b56 0x16662d185be8a77 0x14622cdc58f0ba9 0x154400a450f8a1e) (w 0x12f625e8204802b 0x55428cc42706f9 0x16be25381fe8aa3 0x95c33245bf8a0e)) (q (w 0x17ae0f081f48bab 0x111a2fec2a10bb9 0x73c38546118672 0x1856140827b0386) (w 0x7c230cc25f04fd 0x187635c81df005e 0x9ec25a81a30312 0x39225ac7130502))) (q (q (w 0xaca310c1f90cb2 0x65c1e8462585fe 0x110c0f882db0ccb 0xb6e204840d0882) (w 0x111c22181910d21 0x12d611c84b48d23 0x7cc01781970279 0x111c221841303e2)) (q (w 0x77c30e81f2805f 0x73c0e181888c3b 0xfce1f9844a839f 0xf0622f84e70781) (w 0x1e20edc1a503b5 0x63409e44e780de 0xdbe0a3836e8d73 0x1c2e035806300e9)))) (q (q (q (w 0x2ae055825703fd 0x13da389c1dd03e5 0x8dc2b544f784ce 0x8e4389473b8472) (w 0x1cfe02b81648e7b 0xa1a3a0c2390d99 0x3c26247438062 0x13723a2c0090026)) (q (w 0x16d43514747814a 0x4643a146a38472 0x1d2630e81888e87 0x1d2e1f2815906f1) (w 0x4c004800f09f1 0x5040b2474d8c5a 0x1d2604487488e9f 0x12ae255865d03fd))) (q (q (w 0x1c4a149c293055d 0x11223a8c2370146 0x1284330475387ae 0x10c422046ef8dde) (w 0x1b34345813c8eab 0x1d661f2837e8eaf 0x17e23adc28f055d 0x9340ff475d883a)) (q (w 0x19fe33f84888ebf 0x8d424f81ad043d 0x7140c4423589e2 0x4640f841d183a2) (w 0x29400a449f823a 0x8dc0fc47618146 0x1d8604e87608ec7 0x5723b2c41d09b9))))) (q (q (q (q (w 0x1d9e1be83770356 0xd523b4c41d0c9d 0x107432843558766 0x1c2613387088ed7) (w 0x1db605186dd03e5 0x18c23b7c41d0c51 0x1d23b8c629083a 0x8d428d406b80d6)) (q (w 0x21604281648a37 0x3ec086851b0af5 0x1dce17583ea8a37 0x114c2cf862d0a35) (w 0x146e37f876f0c62 0xaaa37fc2d70535 0x10ca3b7c2850506 0x8c03447758436))) (q (q (w 0x10fa034c07900f6 0x74430c47778786 0x1866383822d0e6a 0xc02383c4270e35) (w 0xe438843018542 0x186622a86188e23 0x1c6e0fa86e10279 0x1de61e3813706bd)) (q (w 0x1dee211839d0859 0x1df61bb801b06f1 0xd723bfc3a30859 0xedc3c0c39906a6) (w 0x1b40d080748f07 0x1c960d687248343 0x1c723c2c15b0cd5 0x1cce0ee84250e66)))) (q (q (q (w 0x1b2a3c3c4510efd 0x1df23c4c22b039e 0x1e2e211839906a6 0x10b23c6c0b10639) (w 0x8623c7c4230732 0xad418e80a9015e 0xa7c17182e4815f 0xdaa171c65b07b6)) (q (w 0x1e1a172c3210cee 0xfd2338c3c30ce2 0x1e2427846818d02 0x1e460e782768f13) (w 0x1a4a3c9c65b063d 0xac23cac6cd04b6 0x138422547978962 0x906120849c89c3))) (q (q (w 0x106a3ccc0b1063d 0x7843a1479b86a6 0x1e7618b81f903e6 0x198a30bc41d0c2d) (w 0x17ec3cfc341049a 0x1e86142879908a6 0xea430d836f0b79 0xaac17f861f073a)) (q (w 0x1b9c14182850706 0x1ac4265842d09c6 0xf5c3c547a3850a 0x1e9e14287988f4b) (w 0x1a322d7c5af099d 0x1ac4307468d88a6 0x1eae0cb813a8f53 0xdba3d6c23f088d)))))) (q (q (q (q (q (w 0x8fc22147af850a 0x1ebe1c787ae8f63 0xc8a30bc6170c45 0xa1436c46238162) (w 0xf0c1af42838506 0x108c3d186128db3 0xe2c38147a38c1e 0x11c60a384708e07)) (q (w 0x17ec33cc3410cf1 0xa1435886bf08ae 0x1ece1a084c68d7f 0xc8a3aac3c30ea9) (w 0xd4c1b04323816a 0x2d435785d48f6b 0x1abe058875e8bab 0x186a3dbc19907a5))) (q (q (w 0x1c0e14284230e06 0x1b9c1c182830c25 0x132c14287a88507 0x10b2141c6130506) (w 0x1c0e141869b0e06 0x1dbc1c584d10c35 0x184c17f87030962 0x6e41fc42838506)) (q (w 0xf5c3c586168e07 0x14143d984490c36 0xd04142831b08f2 0xa1614184530c26) (w 0x184c22c87a10a71 0xa142f4828307de 0x93422542838c1e 0x185e18a81f4850b)))) (q (q (q (w 0x1e7c2fd81d504fd 0x133c25381ff0496 0xa0c30f86bf0f4e 0x14e42f480b10c26) (w 0xc14032807c8f43 0x1ebc3d1861a80fb 0x132c27187a10b7a 0x187c2f486bf0f4e)) (q (w 0x183c30985390506 0xd843d5835c8507 0x5ce0aa81728b7b 0x1b8a2f4c1550415) (w 0xc541b0460f873a 0x187e0d283ea8c37 0x5d233ec1bd0cf9 0x81a35fc1510382))) (q (q (w 0x95434247a1884e 0xc409d47a384a6 0xd7c1ae81930f4f 0x1a0c21f840f0f53) (w 0x15423d5c4510786 0x31415847af86a6 0x77405181f4818b 0x1ee608786b68f67)) (q (w 0x2400780130a75 0x2c40ff47bb8a8e 0x24419c856883ff 0x4b40e581708f7b) (w 0xe6c3d747bf80b6 0x1f061a0831c8f5f 0x16323e1c4a508f2 0x19dc19047c5883e))))) (q (q (q (q (w 0x130233bc2a1070e 0x1f1e34581f30102 0x1f262b680ff0b41 0x1f2e12f82670b2a) (w 0x20426080bd0f91 0x22434581dd03e6 0x1f3608985ad0f96 0x165422987950501)) (q (w 0x16b43e580890f9a 0x86c39847958226 0x5540c484c106aa 0x16b4089812b02a6) (w 0xa021aac42503ba 0x43c2d0473188a6 0x1cc42ca852d0f9b 0x82c1aa8749031a))) (q (q (w 0x1a2c0f884250f2a 0x16b43e5808903e6 0x1f221aac1dd0226 0x62412d859504ca) (w 0x1f2c04481f1026e 0xd540ee81130b5a 0x153c081859486ab 0x1a2c26682390e63)) (q (w 0x14b439980810982 0x1cc21aac3550e3a 0x14b41aa873d0d2a 0x133620e85a486ab) (w 0x16ca34ac0a50981 0x15b23a4c355099a 0x4e426080bb01ea 0x8dc2a780430e92)))) (q (q (q (w 0x130606a87cd0b2a 0x10c26080810d29 0x13060ee80430f8e 0x7c4266c1370999) (w 0x97c12d821f0312 0x16b408984c1040e 0xd542d9842503ba 0x1cc2260c7cd0b2a)) (q (w 0x16b4089821f0dba 0x153e26084250e4e 0x165412d84cd0311 0x1c9c089871d0f9a) (w 0x7c42d684250982 0xd542d981dd0a9e 0xd5608b872e8227 0x1cfa089c1130a59))) (q (q (w 0x1b6a08ac115022e 0xd0422444c182b2 0x1236246831c899b 0x1be2250c4a10895) (w 0x14b405887c3022e 0x44c2c8859d0b42 0x153e0a887588227 0x1bf22b6c1130f89)) (q (w 0x1a561bc85ad85de 0x81a36dc3d707e9 0x66c1e846f983c6 0xd041a8472f85be) (w 0xd0415086968e63 0x108c2c885a90a5a 0x168408b842d084a 0x45e2b685b308a6))))))) (q (q (q (q (q (q (w 0x16922b6c3110f01 0x43c2ca45918842 0x45e29685a1022e 0x44c2c683a70b21) (w 0xe642c84595822e 0x122434d83550b52 0x16342ca8589022a 0x14b408b83830226)) (q (w 0x45621384c08227 0x1e0208bc1e30441 0x44c2ce4221851e 0xd56211877c8227) (w 0x1e6a260c4270e11 0x1144338452d8846 0x16361cf86be8b13 0xf021cfc39f0a9d))) (q (q (w 0xd2c17143c1875a 0xdec205837e85c7 0xdfe1d187aa86f7 0x1d02171c2f905c5) (w 0x137c347454f8256 0x137e19c80a3048a 0x39202ac05700a9 0x1b8a2c8c4470e5e)) (q (w 0x114426f45958752 0x167437586008b3b 0x120c3cc459d8a6e 0xc7a241c2a10192) (w 0x1ce2054c2a10152 0xe9c0b745a18752 0xdae150836a8b4b 0x1d122d4c0b10191)))) (q (q (q (w 0xa8418f45b38c82 0x2d41a6831c863f 0x1a3e1eb81b08ce3 0x1afe28681070a99) (w 0x1afc07b80fd0a15 0x24009850e8d7f 0x9c2291c523001e 0x113a138c24d0956)) (q (w 0xd2422444ab8992 0x105620a83168993 0x222dc11308b5 0x44c10c40018226) (w 0x118e08984628433 0x125a233c11308cd 0x44c0bc44978226 0x1a16089868482f3))) (q (q (w 0x1e8a057c113015d 0x108c2f941138226 0x168622885a08e13 0x52623384870291) (w 0x14d42a584250dc5 0x1cbe0a1820a890f 0xd4c0aa839b06f1 0xfb61f684028e7f)) (q (w 0x16623a0c2ff07f1 0x18e40098009001e 0x1d2610c82b48e8b 0x1d660ba802702dd) (w 0x66e0cd819901c9 0xdec368c11b0da1 0x2e600080b88efb 0x1da22f4c4270bd1))))) (q (q (q (q (w 0x1e561d783b50882 0xaf4163878f0b66 0x1e8e13982750586 0xed61d783b50881) (w 0x1bf23d5c4270e7d 0x49c0b4403b8076 0xde402383768f87 0x1f1e1d983b10f8b)) (q (w 0xc223e4c3010c59 0xb0c15e83b103b2 0x9cc3ca47cb875e 0x12840ff427384ea) (w 0x19342fa862d07b2 0x92c0ea83a70e72 0xaf416182c70f76 0x190413a87a30c8e))) (q (q (w 0x19fc20241ff84e6 0x1d32250c24b028e 0x112c28086bd092a 0x17d4130858307b2) (w 0xb1c16182bd0942 0xe8c18444a18496 0x1724250864d03b2 0x1eec139864103fe)) (q (w 0x6cc13a87a30c8e 0xb1c16182bd0762 0xe8c3e541ff875e 0xbfc26b427388ae) (w 0xc260d9862d0682 0xc22250c3bd0d09 0x19341ec85c9071a 0x9ce31c864104e6)))) (q (q (q (w 0x1782184c15f040d 0x1b7c32745838842 0x178622b84530c9a 0xaf416182c70e99) (w 0x1ccc0ee83088cff 0x1a8c1da4309884a 0x1222327c1850c9e 0x2c4028816703de)) (q (w 0x148c2a381470712 0x193c36f864d03b2 0xc242fa81470bc2 0xb0c15e81850366) (w 0x17241b381ff058e 0x9cc2c1867f04e6 0x1eec02987c880a3 0xb0c0e985230366))) (q (q (w 0x75432682bd058e 0xa84155405180a2 0x10743278582830b 0xaf41cc85b30856) (w 0x14432382c70586 0xddc3e386fc83ff 0xecc16183b103fe 0x14602886470846)) (q (w 0x7fe1af87a706b9 0xc82139c0b30639 0x194a155c3410f3e 0x43c2a342bd8cb6) (w 0x14430486390587 0xb0e161860880a3 0x18e2163c05702d1 0x1c342664309821e)))))) (q (q (q (q (q (w 0x18b41ec83410162 0x19341d983550c8e 0xebc1d880510802 0x17d2028c6390a8e) (w 0xc82028c0510e72 0xbfc150838b018a 0x133428086bd0d8a 0x191c2a3834107b2)) (q (w 0x19341d983b106aa 0x18b4028863908ae 0x9342df844e80a3 0x1822062c3410162) (w 0x1462a380510612 0xd0415583690d8d 0x316058824d018a 0x159a155c12103d9))) (q (q (w 0x8fc2a38639020a 0xc263b48453076a 0x140436286d70a8d 0x172415083d9099a) (w 0x19341cc8647074e 0x14418486410746 0x194a028c6390c5a 0xd0426685010d7a)) (q (w 0xda617f87308613 0x14631c80510585 0xb0e15086c1098d 0xc6a1c4c3410c45) (w 0x22a1d7c2a10692 0x22e18681e50176 0x5e20f2c0570565 0x196c3c643b187ba)))) (q (q (q (w 0xed6130827e8767 0x1f021eec2ff06a1 0x67c0a545238cb6 0x6220a5c16502d2) (w 0x82c12d825f0236 0x5a20cfc0510412 0x4a200ec019003a 0x5e2091c1270246)) (q (w 0x81a094c1b7036a 0x4ea0bcc11d0236 0x1440c441b5879e 0x976028825c8313) (w 0x12f2069c05101a5 0x14436544bd80a2 0xffe02883fe8a8f 0x1b72119c0510465))) (q (q (w 0x14410f456780a2 0x160e02886b2843f 0x13a22d9c0510e09 0x14438c44e980a2) (w 0x178602886928b93 0x1cd2278c05109e1 0x14404445f580a2 0x9a602882688113)) (q (w 0x12d2004c0510011 0x14430a44b580a2 0x185602886908c13 0x3a0e7c051039d) (w 0x144009400f80a2 0x188e028876c8027 0x74211ac0510469 0x14430c41d180a2))))) (q (q (q (q (w 0x13f602884fc8c33 0x1e22316c0510f21 0x14433e463980a2 0x191e028877c8c83) (w 0x2e2028c0510da1 0x12d205cc53900fe 0x156a25ac239093e 0x19360048013001e)) (q (w 0x193e08e811903e9 0x194e12e864104ed 0x19f600480130985 0x1ed2168c2d107e9) (w 0x89c24b467f8736 0x4cc33f4225844a 0x46c21e820a844f 0x18c0678188887b))) (q (q (w 0x125e11980e501c2 0x62233fc1330d99 0x52342c26704ca 0x1a460048013001e) (w 0x14ea0c9c193088d 0x1a4e2948099013e 0x62233ec00f0cf9 0x5543d0425b84b6)) (q (w 0x33e06786528d47 0x5542a88417040d 0x382329c261084e 0x74c03340e1819e) (w 0x38406e827705ba 0x18f2033c0cf04ba 0x96a067c5ef0e7a 0x2f42cc40e184be)))) (q (q (q (w 0x1b3c39f425b8176 0x62216ec4270f5e 0x16aa076c68501da 0x145a2d5c11d0bd2) (w 0x74413e46b38202 0x1a5634a837c8d83 0x1b3c1bc46cb8742 0x1b7612586628da3)) (q (w 0x774370819f04d1 0x1b7e01d8174833f 0x1b3c1778189039a 0xe840a18551035a) (w 0x82c0f18417040a 0xe8426841cd884a 0x11243d285dc8e0b 0x4bc37644c7898e))) (q (q (w 0x1c661f28378825f 0xc72237c46f0f31 0x2c439ac3410f3e 0x1c2e02c870a8e7b) (w 0x1cfe171829f0f2d 0x161a3b4c3cf0311 0x5ba3b6c527046a 0xc220dfc151037e)) (q (w 0x4ac0c4477d87b2 0x1e260f981f903be 0xcc233478d8ace 0x72c38544678b32) (w 0x1a34204842c8e17 0xeec250468d88a6 0x128638886ca8777 0x3ae17982f501d5))))))))) (q (q (q (q (q (q (q (q (w 0x1e4605885af0639 0x1c660c480510e31 0x1d2218fc5af063d 0x55436545af8546) (w 0xdb6270836c8e93 0x1e5a270c6c90511 0x1e0a364c2a10f26 0x1e2a3c1c3f5051e)) (q (w 0x9d437c47958ea6 0x10943a442758c82 0x1d261d3842c8df3 0xe02365c4230d95) (w 0x1b3c3c547978dfa 0x1e8e3a983548f3f 0x1852091c1250245 0x1e9613d81258346))) (q (q (w 0x1e9e31a878f0c65 0xddc0a0829d0de9 0xfa407547af86f2 0x6bc356866a81d7) (w 0xfac0d581ad0f6b 0x16ce3d285b28f8f 0x10b426884250be5 0x178c3be85dc8f4b)) (q (w 0x1f1e07587c68f93 0x19aa3e5c5ad0ecd 0x1f361f586fd0356 0x147c2bf86390ac1) (w 0x204105451f8b4e 0xa740a0866a8f9f 0x9fc11681ce8fa3 0x3b23e9c2610c12)))) (q (q (q (w 0x5643da47d585e6 0x1e60ca80788f6b 0x1a143da87d507d5 0x1ed611e813e832b) (w 0xd823eac59d0ba1 0xdf20dac35d036a 0x19040ba40438086 0x1b441be46418d32)) (q (w 0x19a61a086688d33 0x19a21e8c3d10889 0x153c07046698162 0x1b0612e86c08a9f) (w 0x7420bcc26102f1 0x29c07946d18eaa 0xf261e4840681e7 0x12e23aac3cb0311))) (q (q (w 0x109c39744b9838e 0x45e08b81888e5f 0x102420587a90e1d 0x1c3e1d184510786) (w 0xd7a3d4c1030abd 0x11c23ebc1ff031a 0x5041bd44718542 0x113c14e86a907ae)) (q (w 0x1f6632d86670d62 0x12f23d1c40f0f45 0x10c43b447db8d0a 0xf3c34281168ed3) (w 0x1e2c2a14117888a 0x7fa3eec3d707b2 0x1e2a21fc43f081e 0xb341e047c78f8e))))) (q (q (q (q (w 0x110c3b48446859b 0x56c37e43c18466 0x1da61f5837906ee 0x64e1e781930dd9) (w 0xbe417183db0e01 0x6d614781b48e03 0x7435dc6bb0c49 0x6bc3cb401d8032)) (q (w 0x1d2a038c07300e2 0x47421e4073884e 0x1d2e327878c887b 0xeea3c4c49f0f11) (w 0x6a403843ad875a 0x6a6327826880e3 0x12ea134c2f90e7d 0xc37f42f9848a))) (q (q (w 0x106418b835b0f3a 0xce40f98413088a 0x91612280a303f2 0x183a08bc233022d) (w 0x15c2d4435b8846 0x106612d87da8777 0xeea2d4c1a50311 0x183e12680b10cbe)) (q (w 0x152232fc1090ac1 0xb341fc46ff8efa 0xe541c78648859b 0x111c21887548c93) (w 0x14d2119c2330886 0x1c7c076473f8e72 0x43c29440ed8d0a 0x1aec0b4471f8212)))) (q (q (q (w 0x19d633a84888d77 0x1bf23aac0890f11 0x92c227478d87d2 0xdec20b83d7041e) (w 0xc7414e80a706fa 0x109c32d86670d62 0xec323437b8682 0x16360c183e50b1a)) (q (w 0x3c00980090519 0xb760d682dc8c8f 0x14ca358c4210c65 0x43c35847978d6a) (w 0x1e5e3cb810f0bb2 0xdfe1e1856d06fd 0x6522b6c29d0eb5 0x50409083790dda))) (q (q (w 0x3242028169014e 0x108c1a9847d0916 0x11f61ca80570732 0x3b415783cf0441) (w 0x29c33a833d0632 0x124424084b70192 0x1062110c05702d2 0xc6609086ed0196)) (q (w 0xe641a9826f0442 0x147407c857d0b46 0x886081855f0216 0x126c110831903d9) (w 0x168c2be855f08fa 0xe541cc83530bde 0x18ec0dc80f90206 0x8863cb810f06fe)))))) (q (q (q (q (q (w 0x9be19983370cf9 0x886110810f0b85 0x88418cc10f0bb1 0x45c0bd81948443) (w 0xd0418e87a3014e 0xe6429f878b0a5e 0x14ac08485290672 0x13ac32d866701fe)) (q (w 0xe5417f83d707f2 0x14fc2a4878b0372 0x884298853506fe 0x114c26842218f2e) (w 0x114c210851e8667 0x3ec08681050df6 0x15cc3e985128833 0x174422980fb021a))) (q (q (w 0x88420c858f0b9e 0x10d433784d08833 0x14743e9857c88fb 0x3d62d1810101ea) (w 0x157c19c823f0b65 0x1bec2f785a301ea 0x10642ec84350cde 0x1f5c27340f58442)) (q (w 0xf3c03187690ee6 0x1f3220cc35302f6 0x10dc05e811707d2 0xce420c81ff032a) (w 0x145c07d86eb0aee 0x165c2f3878f021a 0x11f43c5842306a6 0xe641bf86e50732)))) (q (q (q (w 0x3d6211822101ea 0x142411f81070a51 0x14bc13087d304f6 0x65611f8608822f) (w 0x3dc07e85290a12 0x3de29781170a56 0x1ad207ec3390f59 0x14dc229842d0732)) (q (w 0x88421180f50a66 0x45e07084bc81eb 0x70e13e81c30c29 0x3920ffc1590311) (w 0x1ea110c0610142 0x9f603780f105d2 0x49613d81250501 0x5541b385ab0399))) (q (q (w 0x1be4022855085d3 0x65c09f44198742 0x15da21bc16f0eb2 0x64434287b901f6) (w 0xd4c2228207086e 0x10642078417023e 0x55421383a105d2 0x64419c86ea8323)) (q (w 0x68c0c4419181ea 0x47c3d082130347 0x5bc20c818f082e 0x4840aa83a105d2) (w 0x3d40c8822303da 0x5541d0837a8323 0x64607a81910932 0x168c12d87bf0d09))))) (q (q (q (q (w 0x7b407c857c83db 0x105c103810b0a3a 0x18041d081cd0832 0x55421381910b46) (w 0xc642e8419181ea 0x134a0c8c191039b 0x2f405d86850f7e 0x3ec08685770a2e)) (q (w 0xba420c8417040e 0x55421385970742 0x111612785ee83db 0x114c38241918322) (w 0x64607a819108fb 0x12061a981350195 0x122e14682890aa1 0x122c342812d02e5))) (q (q (w 0x1eaa0b9c0bd0176 0x5e421e42dd85ba 0x142402d853a82f3 0x4440b980bd0176) (w 0x105c07f82070a56 0xba429f84190a6e 0x109c0aa83a108fa 0x3d40c885350a5e)) (q (w 0x64604d846081eb 0x18cc1eb83530f5d 0x108c1d084210896 0x43c12684a70a0e) (w 0x1ab221ec0b10ebe 0x92c36580450082 0x198c0a083530cd6 0x108418e848d0c06)))) (q (q (q (w 0x18041a080fb0aee 0x10607a80b1087a 0x11ec1d9c3410765 0x10623e8040887b) (w 0x106020847d0399 0x3d4087860f0b85 0x19ac37d41cd8082 0x80436b8141053a)) (q (w 0x11ec23f865d0dce 0x180430580b10776 0x3d41ad81cd0b76 0x92c3c841cd8082) (w 0x154c11f83390386 0x32402981050a22 0x10f41a0858b0162 0x6d221ec5c308a6))) (q (q (w 0x1bf41ca82af0006 0x18ec1bc829d05de 0xd4c1cc837f0cd6 0x1f040dac4230c66) (w 0x1b9c21082010282 0x11ec23f865d0cb6 0x2c421e83bb00ae 0x7360e680f50082)) (q (w 0xeec23d83b30bb1 0x3d402081cd0b6e 0x73637b866a8083 0x140435e84210a82) (w 0x141c25386a90282 0x14cc29f85370cf2 0x150207ac0f50082 0x14fc1a084210f2a))))))) (q (q (q (q (q (q (w 0x10fa21ec0410a66 0xfd419583b70326 0x152417f839506d2 0xe643c5837f07ae) (w 0x136c210854106a6 0x10f4281850509de 0x3d423e84530a62 0x106020853f0a66)) (q (w 0xb240078013050d 0xdea07ac299052e 0xa3c20a419382aa 0xac414885ae8593) (w 0x11410242918566 0x2f43c6837c86f7 0x130439684170286 0x52a21ec42702b2))) (q (q (w 0xc2c194414b824e 0x1f02194c339085e 0xd4c358443f8162 0x11862f782e90832) (w 0x93c23e810f03d9 0x1ac20f6c47d08c2 0x10f424b424f8732 0xce42d1810b0a3a)) (q (w 0xcf404680910abe 0x9442be831d049e 0x6d2127c6670cb6 0x10140b48141024e) (w 0x102093c5c3072a 0x31c09341b58186 0x6d412784890962 0x18ec30085c30372)))) (q (q (q (w 0x6d60f680410bde 0x7b40da837f0d61 0x93e0618522836b 0x12b4242814b0529) (w 0xa8c167845b0002 0xe5436b862506d2 0x1354258848900ae 0x17ec30585bb0003)) (q (w 0x23c0498367021e 0x6d40f68041049e 0xce4092414b86b6 0x157c2d181b5847e) (w 0x30c291824f88a6 0x42a940c38122 0x4941c1823f0ede 0x108c1b3817909a2))) (q (q (w 0xcac17f84b108a6 0x16e2128c4d506d2 0xd9c12882830002 0x15a40ca85248003) (w 0x43400085f70b62 0x24412780c308a6 0x52c1ad808f0126 0x19aa000c1ed0082)) (q (w 0xa441588633053a 0xfc422540c38c6e 0x52c1f980c28297 0x119a061c34b0692) (w 0x88c11282210322 0x31c061414b8c6e 0x6740a8814b04e2 0x234085851d092e))))) (q (q (q (q (w 0x7ec141808f0126 0x2442af83390b46 0x19c42be84a30dce 0x11e42538507063a) (w 0x1804126875f094a 0x49a061c0b108fa 0x6e4251848f0dce 0x49e2e180570ebe)) (q (w 0x66c12e81c30059 0x8fc2d1857d01ca 0x104418b86570abe 0x19bc11f80fd0886) (w 0x23421a81270c02 0x2442af83390162 0x18ec02080010186 0x1b2c16482ac805b))) (q (q (w 0x8040a480330546 0x54421f84cf094e 0x145c2bb8497033a 0x1bac08780fb0b2e) (w 0xbfc1b4832b018e 0x7ec14180b1011a 0x135408684b108fa 0x30e1b381610766)) (q (w 0x24c06187350c15 0x30e23e80b1011e 0x94c091812902d1 0x118c2678663094e) (w 0x39636b82a3063a 0x12242588057072a 0x181c30585230b76 0x7ec141808f0126)))) (q (q (q (w 0x30c05887350682 0x122425880e48247 0xd040fd82830162 0x2c43508057072a) (w 0x3962a985650682 0xe541f4858b0781 0x1644312878b01ea 0xa3c1d984b1018e)) (q (w 0x110c208842f062e 0x2340728339047e 0x30c04780930122 0x1612047c12308a6) (w 0x3ec0e1819b04ba 0x8fc07e810d0a4a 0x23c2d885690f7a 0x244046812308a6))) (q (q (w 0xd6c0008041005a 0xb61ca81e48003 0x8fc24b82630385 0x17442b9851308a6) (w 0xce408780fb021a 0x2342ec858f0aaa 0x402085d9020a 0x23e26084968003)) (q (w 0x14e422d8477012d 0xfe41df83b0812f 0x12fc09482fd07f6 0x14a4195808e8187) (w 0x4241b4852b0a12 0x135407f84170222 0xba40c985370832 0x14fc29783a108fa)))))) (q (q (q (q (q (w 0xc8401a86c2811f 0xc7201ac2a30096 0x7c00e404b8172 0xd4025401d872a) (w 0x7407f83410cb6 0x1f7435a40358372 0xbfc01a84eb0e06 0x3da01ac549072a)) (q (w 0x14c401a853708a6 0x1524046853f011e 0x4020853303f6 0xd0432e87d8806b) (w 0xe442a0404b849a 0x7c00c87c70566 0x12c2588109012e 0x2dc05a807f0a56))) (q (q (w 0x11f429b8735014e 0x152429f82ff0742 0x42404b40198a6a 0x1cd400e80b700fe) (w 0xe643d1401d8372 0xce411f84430b22 0x94c061401f88a6 0x15043ee84c9089e)) (q (w 0xda426c84ef0842 0xd042a2853901b6 0x25429c8463072a 0x2dc0a281ee8097) (w 0x9cc00f85290096 0xd0432d866705c6 0x14fc2a4801d0a6e 0x1f741fa401f811a)))) (q (q (q (w 0x8fc07e8591076e 0xda419580db0a52 0x114c00f84d509d6 0x14c41ca801d0a6e) (w 0x23429f82ff0032 0x10401a85350a92 0x661ad80010a66 0x111c21883cb0d81)) (q (w 0x75413c401d8886 0xd619c801c803f 0x9f4074832701e1 0xc441ae404180da) (w 0x1fe21085a68097 0x1ad421080fb0afd 0x2563878786811f 0x108431f408f811e))) (q (q (w 0x2d60828560812f 0x7205cc6b50842 0x2e419c823f00fe 0x1fe0828530803b) (w 0x23a05cc4250e11 0x35a00ec095003a 0x1102014c3870052 0x10dc0b787590f6a)) (q (w 0x25619c87b0811f 0x12e1e1804b0b11 0xc4407a842f0eed 0xf0c3c5878107c6) (w 0x31e33284408187 0x1e1c06bc40b0095 0x12d4072c3a301b7 0x104c06340f18b3a))))) (q (q (q (q (w 0xcdc18981f303f2 0xe1a063c239005e 0x8e40f840f7828e 0x175207ec119023a) (w 0xaa417b4123869a 0x4a60a3846e824f 0x5160a382a108dd 0x19242e5838b0b8d)) (q (w 0x1654204808e8293 0x512047c3a903aa 0x7142fa414b871e 0xd611f803482d3) (w 0x64e2b181050a85 0xd40cac1050aa9 0x163a0cdc58f0a66 0x28c310419d893e))) (q (q (w 0x7960ef862c8387 0x5b2020c1c70081 0x5c2cd416d83a6 0x153c22a801e802f) (w 0xb4c1ae401f8472 0x7be18381ed85aa 0x1a6c112c3d906d5 0x94607e858e849f)) (q (w 0x9da131c04d0525 0x6940b8427183a6 0x1814161860a834b 0x19b422982738682) (w 0xb0c2e5427988a2 0x9f62e185c708d6 0x9f2148c01d0df5 0x9e42e185bb003a)))) (q (q (q (w 0xb0c00e85488527 0x51429f85370682 0x9e41498097071e 0x14cc0a585b6812f) (w 0x17da04bc0970bba 0xeac39c81458efa 0x1ac404b82790522 0x741d587a48523)) (q (w 0x9e414886350c0a 0x66c1d5401d812e 0x3ec2128573085a 0x14cc2ec85d10b9e) (w 0x7613c8097003a 0x74358810f0d69 0x66e22886fe812f 0x25c148c3190a65))) (q (q (w 0x424294401d803a 0x137c078853f012f 0x43c3d44293803a 0x74078829309be) (w 0xa8e19285288527 0x7406384df0a7e 0x9f409484448553 0xeac06387390552)) (q (w 0xa8400e82930292 0x66e0cd853e8293 0x43c13ec2450f51 0x740a482790336) (w 0x7426f81928293 0x150a00ec1490c6a 0x7413c819b821e 0x142a00ec1490c6a)))))))) (q (q (q (q (q (q (q (w 0x620a4c1090222 0x9f429f427989be 0x1c7a149c01d0032 0x7400c82a9848a) (w 0x91437542938526 0x7422980190a6e 0x41429b42ad8526 0xa4c00c80c70ab2)) (q (w 0x9e600e82ad04f2 0x3c622880f10031 0x19b430080c70031 0x7414980f104f2) (w 0x31e0528722803b 0x30a078c3e30e6d 0xe543a040c388a2 0xddc023815c84f3))) (q (q (w 0x1084314404786f2 0x1d6402e817482bb 0xab623282068527 0xd4c1c0811b03fd) (w 0x6161c5818483ff 0x108c1a9839906ed 0xb3e11e825c8593 0xb5609c87170195)) (q (w 0x1312171c32d0569 0xe641b042f78842 0xc9622b84fc8633 0x19da193c081017d) (w 0xb4c1f643378282 0x87c3c442d3856e 0xdfe1ea840286d7 0x13121c1c3a30b79)))) (q (q (q (w 0x1e7c3354387883a 0x1a521d8c1810236 0xefe08f811b001a 0x47c08c83c306c5) (w 0xf06087852e86c7 0x5e21e5c77d0ab5 0x1c00884ff084a 0xf561e08597001a)) (q (w 0x46c21186db0701 0xe061c882ff023e 0xb9c36a82f101c5 0xe04287829d0dfa) (w 0xee41fd81b30376 0x1b2c261801d0b6a 0x46c00680070022 0x1b9c1ab82ff023e))) (q (q (w 0x38e1c884cb09de 0x162c287804902d9 0xa8407b810d0562 0x44071855b0a5e) (w 0x46c08c800d000e 0x1b9c1e0859705fe 0xf541c884cb09c6 0x74c2d240e3863a)) (q (w 0x434094850f0b16 0x156c1c5852f0542 0x1c00883ef0762 0x165c08d8119001a) (w 0x38c2d383d50782 0x38c058852e81c7 0x4400384f907aa 0xd0427c40e3801a))))) (q (q (q (q (w 0x38c00680070022 0x3de129844a81c7 0x168a08dc0c509fd 0x28c12440e381c6) (w 0x4740be819d03ea 0x4662c781870232 0xdf41bb81ab07d5 0x47e086850e823b)) (q (w 0x1132094c0fb0add 0x1784140416d8b7e 0x107c26e417d84f6 0x108c1d0811c830f) (w 0xafc144828d07de 0x1df43a2419d81c6 0xafc3a6819d0ab6 0x67607182c50572))) (q (q (w 0xe64262801d0ec9 0x674144828d0ece 0xb1415c82bf0e9a 0x4f2124c42301c6) (w 0x1b840c1872503fe 0x1a443b087b30c46 0x92408281dd0846 0x1d1429d819d0512)) (q (w 0x38c16282b9057e 0xafc3a687450796 0x4f607182c50572 0x108c08e839905ed) (w 0xa341f7877d0ab6 0x1d3409e859b0512 0xb1415c82bf0e8a 0x16434e413d81c6)))) (q (q (q (w 0x2160428200833b 0x10940ffc4570efd 0xbde1e2835c8493 0xa8437a43818746) (w 0x160c1384391828e 0x4b403a825d00da 0xae0e980270056 0xa52021c0430ecd)) (q (w 0xd4c18c412d8596 0xa5620e85da84e3 0x642ee80c50a65 0x642ee42cb8bca) (w 0x1e1c18cc5e30efa 0x168418c43b18bca 0x179421283b1003a 0x176c19b808e8633))) (q (q (w 0x14cc20580b10096 0x1df42f185950752 0x114c1a080190bba 0xc642e782cb0ba2) (w 0x1c3c3e4404b8bca 0x12c00e83b10032 0xf22025c5d70bca 0x12c2ec408f860a)) (q (w 0xb2e39c85ce8097 0x175c35e85fd0645 0xb2c38286610a02 0x74c1184305868e) (w 0xc663be85d68463 0x199c20e84c70bb5 0x12c1b4832389aa 0xa6c1ac86ca866f)))))) (q (q (q (q (q (w 0x160c0328051037e 0xc5c06f823b0456 0xc3404d80cd0322 0x15cc0e9819d027a) (w 0x155408680fb0a26 0x14cc19b832b0662 0x163c18c85dd0bae 0x7641da40658096)) (q (w 0x160c0ac84f68137 0x96410881cf0c5a 0x9b4266844d07ae 0x1b4c176870d04c2) (w 0x17741ca826d0b1e 0xcdc19885550efa 0x173c02584570bc6 0xc8c02540cd8ae6))) (q (q (w 0x6fe1d1829481bf 0x14cc2b985470329 0x163c0ea83a9060a 0x6fc165419588ae) (w 0x12c3bd85dd0296 0x14cc0ca85b708ae 0x34407741958bae 0x13a40e2858281df)) (q (w 0x6dc1fd41bf8a8e 0xac11841b7872a 0x13ac0db85b700ca 0x144c31c842b0766) (w 0xcc408681130aaa 0x14cc1a08337065e 0x15cc2c785df0bae 0x9542e983ad04ae)))) (q (q (q (w 0x178c17f82530096 0x37c1ee402b832a 0x196025832d067e 0x175c299829f0711) (w 0xd1422485010d7a 0x19401540df87b6 0xae0ca85e301be 0xac2eb86690a65)) (q (w 0x2bc0ad80168057 0x29c14f820508ea 0x177c2e9831d0636 0x3ec35e857304c2) (w 0xcb42ee85010aaa 0x1df4226832f0662 0x12c2eb8341066e 0x6542f1802b0b9e))) (q (q (w 0x2f42d640178a66 0x6c10382050286 0xadc08e401b884a 0x3342cd835301a6) (w 0x10d405380bd0176 0x9a422f84a9084a 0x194c2db839500ae 0x173c00b824b0036)) (q (w 0x10ac3be85dd0056 0x155407d85730c72 0x14cc08685130662 0x174c19685df0b1e) (w 0x6542f18337065e 0x6e02585d70682 0x45c0f1823b0c59 0x434289801b0412))))) (q (q (q (q (w 0xcc42ee85550a66 0x175c1a083370efa 0x6542f1804b0b1e 0x92c01585cf084a) (w 0x1b4200bc5d9002e 0x6e22a81c50bea 0x4ba015c1ad07d5 0x68a025c3530736)) (q (w 0xdfa032c213031e 0xe7c2c682b705ce 0xd5420b86230382 0x83a057c4230752) (w 0x109c0ac8115035a 0x37e1098712819b 0x20c06f80870e55 0x1c4c040872a8107))) (q (q (w 0x20c20d82170436 0x20e0ee8353084e 0xd7c0cc809d03ed 0xd4c0ac8189026e) (w 0x21e041801103ba 0x109c04381dd0f9d 0xd7c0cc81f681bf 0x1c940c44115826e)) (q (w 0x21c1bc80df022a 0xd4c21380110106 0xbdc007408383ba 0x86c20d830b01ea) (w 0xdd437e8045041e 0x1cc3bc818903ba 0xf8c21383bf06a6 0xd84065828680e7)))) (q (q (q (w 0xd741fe8738810f 0xdf40ad80870e86 0xefc041835300e6 0x4e40434073884e) (w 0xde41bb815b0512 0x109c1df808306a6 0x45609e84f481bf 0x1b3a043c0870272)) (q (w 0x56c28c8045019a 0x20c0ee8353010e 0x1cc06f8427077e 0x38c2d8407381be) (w 0x1ce1cc80728107 0x21e21982c107d5 0x1272066c18307d5 0xd7206fc0e1043e))) (q (q (w 0x107c31840e381ea 0xb7c16c8780822f 0x1b542598278825f 0x1562a4805504d6) (w 0x14c402a81db00ed 0xaec1a7405587ae 0xd8c0414077856e 0x6561cd8480831f)) (q (w 0xb5200fc0fd003d 0xe5c07840fd814a 0x37e12f80de81e3 0x89201ac4550069) (w 0x193c0cf41998716 0x68e1c5824e833f 0x1b220e2c2d705a5 0x38435141d98716))))))) (q (q (q (q (q (q (w 0x7de22b842c83b7 0x18d2070c0e1040d 0x9c431382058296 0x3c209cc1390532) (w 0xd4c1c0800f054a 0x10742f840f18846 0xac409682ae8413 0x83e126831e825b)) (q (w 0x3aa108c3930f85 0xe341fb40438086 0x5d434f805081d7 0x1904177803a8437) (w 0x105c0f181430aa2 0x7fc322403b82aa 0x78e1ca83930ca2 0x6b437e80450d59))) (q (q (w 0x1c636782ef00e2 0x192a112c6fd0ecd 0x15b4138422b8efa 0xb1c0a081210cd6) (w 0x15c362816b02ce 0x1e2c1eb870309da 0x59e1ca81b905fe 0x5e00b82910ba1)) (q (w 0x7420b5c3bd036d 0x75411c801b0c3a 0xbe341802e836f 0x5a0dbc1b70501) (w 0x8e400b41d1843e 0x8ee21080168463 0x18f2127c09d0e8d 0x1d442b5854b020a)))) (q (q (q (w 0xe5c3bc42538bf2 0x1e0c159425786a6 0xecc17f84b109d6 0x1e2c0ff83d70ca2) (w 0xda20ffc4230c7a 0x18b4195824b07c2 0x1cec2b5861d0386 0xd040868527020a)) (q (w 0x18f42da84570ca2 0x192c21181e303fe 0x94c2e680570296 0x3043b641c38a96) (w 0x70c2a585b5021a 0x70e31882530c7a 0x78e38a861b03f1 0x58a0ffc41f0c89))) (q (q (w 0xb743d04163866a 0x1074321425382aa 0x6de11c81b684b3 0x28c11b81e503e5) (w 0x9861eb83fe83cb 0x5a148c41f002d 0x1d4400b42958b92 0x7c11c802e853f)) (q (w 0x4cc148401f88aa 0x9c211cc5f9005f 0x6411c82a5862a 0x8e62f682a50266) (w 0xf4a152c45707d5 0xd4c138835f052e 0xdcc00b42b18732 0xac609d82b08567))))) (q (q (q (q (w 0x1dcc1f582f508d1 0x43c29a42bb82f6 0xb1c37285e6858f 0xb2e2f783990846) (w 0x19c36581ab0b05 0x155c0e9819d0576 0x3ec08285150aea 0x1d2422b8239021a)) (q (w 0x17bc1aa85930846 0x14d40ca839906a6 0xff4017835e80cf 0xd5416585f908b2) (w 0x19c1cc83530bde 0xbe1cc8423085a 0x179a033c2cb0565 0x6762f78195858e))) (q (q (w 0x133428284db06d1 0x67421684570bee 0xd541eb84230bda 0x6761cc83530bde) (w 0xbfc1ca87830c49 0xe641a9835507ae 0x6240ef81f283a7 0x17dc1f287790ace)) (q (w 0x140c36284ef03a6 0x17b402b84cd0a02 0xcc42ab80a30a6a 0xb2c2fc8593033a) (w 0xd4c2f7835507ae 0x19c01785b90732 0x19e087854a805f 0x56e0ad837b0f09)))) (q (q (q (w 0x19c0cec0730521 0x8e60b385c080cf 0x11b2148c41905d1 0x5ec1a98423010e) (w 0x21e03982b102fe 0xa420bfc2eb060d 0x14f4317823906a6 0xbc03980670032)) (q (w 0x19e01780670186 0x30c11cc41f0c19 0x9240338073002e 0x13bc0e942b3805e) (w 0x140428186c50577 0x5c00c8238858f 0x19c01785ff00e6 0x34c04382be80cf))) (q (q (w 0xa9436782b70f0a 0x114c041839906a6 0x56c37e40878f1e 0x5641f481ad0cd6) (w 0xe641a98355010e 0x21e033802f0566 0x21c1cc803b04a5 0xee01782b300ce)) (q (w 0x189c033c01908b1 0xec0ce863c810f 0x6431340d3805e 0xbc01d807301a6) (w 0xee20f863c805f 0x108c10384170521 0x43c29e407382aa 0x21c00c80d38bfe)))))) (q (q (q (q (q (w 0x6341e8415988b2 0x5643aa81f10626 0x9d4032808308b2 0x105c21181550106) (w 0xadc3678551081e 0x1ce403981ad0056 0x1e220acc3a1005e 0x1e40c4813f0426)) (q (w 0xdc02e848b0102 0x5643ac816f02ea 0xbd43b981550106 0x154420b85e90056) (w 0xbc03981ad0d9e 0x1ee4043405d8742 0xe8439c808304ea 0x17fa0acc42302aa))) (q (q (w 0x204389815900ce 0xe8439c8275017e 0x20c032842302aa 0x1acc2ac406780e6) (w 0x52404340818a6e 0x8c37080dd0102 0x1a14270802500b6 0x19c05d80e702e6)) (q (w 0x554041827500ca 0xe8403980450e72 0xbe422c40238846 0x1e40ed813f00d2) (w 0x1d640b782930512 0x1ce40aa80830046 0x1bf417882e7056e 0x1cbc0a180450742)))) (q (q (q (w 0xbc0aa805d09f6 0xbc10440238742 0x11601185f9004b 0x16e11081910279) (w 0x65202ec4230de1 0x17bc022802308fa 0x743ae40238046 0x1a0426640458be2)) (q (w 0x8c02285ec80cf 0x10743014045805e 0x1954343875680d3 0x7743998707017a) (w 0x1e620e856080e7 0x12ec08a80bd0e0d 0x20c26085670d16 0x97c394408183ba))) (q (q (w 0x152428d863a810f 0x37400e876a81bb 0xbc321823b0c86 0x642a540dd8046) (w 0x21c10f4019883e 0x7fa073c1dd0d16 0xbc2108629003a 0x1d435f413f8046)) (q (w 0x1c1c01b803d0de6 0x1b3409e8659031a 0x1c6c10f809d0eae 0x77407380870ea2) (w 0x274039813c806f 0xf60ee871b0146 0x2fc04086eb0545 0x1400180a50352))))) (q (w 0x108c00e8037007a 0x146c29e40058106 0xbc09f8017000a 0x1606e80450046) (w 0x18f201bc41d0c65 0x8c3138037003a 0x2c005005e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398051865),(2,16108019766),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1474612),(12,1040430475807989784),(13,9335137994714264248482),(14,139103523110999),(15,9335137989766461972661),(18,127005807845430),(20,31133566489221897969254408),(21,131957436039359),(22,12101573063096387575833),(23,15504023606),(26,9335137974920974426269),(27,15301845088),(29,16912220213),(31,792725353370058887),(32,72844791182746773437423752),(33,334877564442668547066947651082907165196447),(35,609138438975003871658447847592),(37,1139537714687090857),(40,1040433780048076967),(42,2676414768330273723204797624515661064871395352),(45,66497856770734981546819697),(46,1135039063063847104),(50,105016045478050),(51,34156213174255431157735504),(52,125357211492416),(53,6493970066010503446663),(56,74357793419942394531995807),(59,1827021),(60,125354795573276),(62,8892253978219175354504),(63,92365486620701),(65,1966243),(66,31434100636496944452255752),(68,1139514621721690274),(69,100615985537171),(71,77380587593332631518183569),(74,1153060609606557853),(75,85768417058840),(77,9445818439364641022097),(84,1540287703248216083),(85,170427993546777),(87,343044673677464474644450452165963833122913),(90,1026906483659120665),(92,16576725046),(96,5838921759),(97,1139543212379906145),(98,3800466176181140906009),(99,125906229543045),(101,1044961022799282309),(102,131957436039355),(103,7121258445356623724598),(105,12885696598),(106,100617461989524),(107,1139546511585902821),(109,139104396050661),(111,8449478085502700003490),(112,74356059173768746019111074),(113,8707908163813708087502),(114,16980517093),(117,13577312604388663361577),(118,549700692145365843257385468049),(119,8191340761509711290510),(120,8892371100950639181959),(121,8191210140077751648279),(122,125908712800453),(123,210014103363639),(126,127558718234757),(137,262470492037476332793527459884),(138,131951194325124),(139,16912138293),(140,138551351337012),(141,3691760066859960709648300724723737),(142,74357793388417197140459718),(143,5387097861545668648985),(145,47833453879327),(146,9445872497404247769250),(147,71939572769257822666997894),(148,5829828726513952628761),(150,99143871166988697640960004),(151,127008962617485),(156,69217681493323733799346201),(157,810742502202318980),(162,8855256867144125308982),(165,463918594066292761),(174,15301525557),(175,1035923583082487942),(177,986391683158745236),(179,69823915200490682383147033),(180,9335137974922786513058),(181,13577366650331427348521),(182,51681207705622),(188,135252883726499),(190,1153027620096917669),(191,131957436063948),(194,12101573075742046683204),(195,1134987379439861813),(196,102266259734690),(199,139103590449315),(201,126454307012705),(204,196820165517399),(205,126450683093057),(207,1107986125795016852),(208,6457112614357020278920),(209,227056735281239),(210,72241877799447149084442760),(212,9076662876011016405140),(218,1153060605781098653),(219,9445872508949119803554),(223,9445818439363231735965),(225,1135013221117526140),(226,72846340956972236466946222),(230,12618613403836478136407),(231,869296994543485073),(232,869298643609600052),(233,911223009354675430415478890504),(236,4169428079254102523912),(241,1044961020249284772),(242,7121298995897762554001),(244,837769598330101906),(246,1044961022799651021),(247,8855482116403384426702),(251,135256105353409),(258,8485934667303068442649),(262,1107989974220185750),(263,463918594737496086),(264,10920927384338698674184),(268,1842008532686258180),(269,574474000815780173888225616008),(270,1108009767241474203),(271,869298644079460514),(274,609136625549358432574013505670),(275,1040457421158785193),(277,9298194909241214246999),(280,139101174472756),(281,77380587593326032367927453),(282,9445602259984048185489),(284,138551350526005),(288,1031424932129906845),(290,16980025501),(292,132506520658103),(295,1135006621899997308),(296,139101174259764),(299,1085494519158710445),(300,131956697178224),(301,824246153117728864),(302,869299742987010207),(304,633901471333126026384050061423),(305,12101532542244747419653),(308,508963938336628744),(309,1080943078694789144),(311,1139532215585407016),(312,127008962543780),(313,8855473088854506528832),(316,13577312605487772336169),(318,1139510217970032665),(321,1491011),(322,210014103412791),(323,887298196832829572),(325,950348591616016516),(326,124804368744580),(330,9445818439364641046580),(333,125358017388676),(335,106115154288692),(339,138553766936629),(340,139100368412737),(341,1387199398966370324),(342,633899656173320000190058741935),(344,623994323872435721635712270468),(346,15053020595190753755202),(348,923326993851793540),(349,1052348173833208781753979052040),(350,227056064118871),(351,932334193106534532),(353,62129319952471),(354,986377388634980484),(355,115763170655249240875671560),(356,130857387729094),(358,4103505915361204218941152709762555478542778412),(359,9334921801041160978591),(360,111225344864159681416372293),(365,77380587620358628872519861),(368,9335097462319832735908),(369,1010196854899879905402200621122),(370,33249297426092078395867158),(384,4169428079251954999304),(388,60480052535383),(402,1085473625350619293),(403,86871553253510),(404,1139532766213562525),(409,139103792062657),(417,8560320698774472663204),(429,16980517095),(436,1585329197751697495),(437,7121258459653295325332),(438,495453140528119846),(439,13208337187766832390185),(440,13614165527149926465544),(449,72846230258488446756913284),(451,1026900988382969981),(452,12618009843414642122777),(456,463918594066292758),(470,309519165997544756919495245870),(471,188023401308247),(473,1860039978256883737),(477,10330568524684251570196),(479,135255501365411),(501,131957436039342),(511,633901471333153050184327233708),(522,124809335308436),(537,138555311210682),(543,1540284404713578521),(558,1134992876326625305),(568,3800466176181140906025),(569,3547445),(572,3514711),(574,139103724642473),(577,31133049836257251587948552),(579,1085495061867053080),(585,3547433),(586,1540287703248265241),(587,626464157218677831915835392145),(592,74357498236005665555660937),(595,3547447),(597,34156213156235533949059120),(599,3252549),(603,3514697),(604,8892267488468435869832),(605,103366241001619),(607,14610298737421724516418),(608,1040432131183337631),(610,1026900988382969956),(617,864771401797632064),(619,4169459613798282952752),(622,1134987379439861884),(623,140754468380829),(625,3481959),(628,9445818439364976591007),(632,9445602263832338882705),(635,71937838568131166416920721),(636,80273342496854),(639,819735405523927094),(653,1026920227353051161),(662,1126026915805282482),(669,80273342496792),(675,9445602257235269116061),(685,1035908187637710950),(691,851279847053607069),(700,1153060605781213341),(705,869298643609600157),(708,139104396026076),(714,139104731668649),(716,80273342496864),(720,139104395649193),(724,1076462577402609826),(752,105015844151461),(757,99516809379987),(762,1139516821281816738),(776,1153060608666992797),(779,108314043498660),(780,1139543209829392546),(782,1026924081684324520),(783,131957436039345),(785,815249400767201437),(790,7121298999747663904913),(803,124809201172684),(806,1035947774888738918),(807,12148039828),(815,1026906483659120705),(816,210013230915615),(817,23019110462),(820,436896996771946521),(821,127008962560166),(822,141304223498304),(823,141295566454848),(825,10604437637),(827,3800484194429417340950),(828,1720428389808480311),(829,135802303979668),(831,1031427681043259561),(833,9445872508951536042172),(834,860288145685758111),(836,12617949331),(838,1139538263839088821),(839,7010555477762455486575),(841,815233455163146264),(843,3468379737511575207961),(844,74357793388417197140197542),(845,3383655),(850,15301845016),(851,16911867928),(853,106115489980583),(855,1396163717603188761),(856,15301607477),(858,15301255192),(859,86867928686616),(860,1026918033095172228),(861,279805884528780543951089467400),(862,3449175),(867,51681207705638),(870,103366375415972),(876,9335137996365948010660),(878,23019905118),(879,8560217101137689780390),(880,99517749108884),(881,139104731668712),(883,3481929),(884,864776896872185881),(885,105563586043929),(886,9335097462319832473764),(887,436879402975092761),(893,125357210992693),(895,1080920541928022040),(896,508963938336628784),(898,17181761705),(901,6383334645262242160775),(904,9076843046387410083975),(906,124807187701924),(907,124806717800596),(908,4990069519723467428909853051265186),(909,8412530547011919970436),(910,104465887043734),(911,10469777473),(912,7674638255618496987271),(915,1107986125795221654),(920,1585320401323090000),(921,104465887043719),(922,436896996973273110),(924,17181769911),(926,436896996973273113),(927,140753058054168),(929,108312969494662),(933,815247201408360596),(934,119860593524822),(935,10921224649951181832200),(937,25637544030),(945,869294244891959444),(952,16913301590),(954,138555311210687),(955,9445872513900143747292),(957,17181843687),(958,62129319977047),(959,140753999110373),(960,129757876101316),(965,130857387728993),(967,17181761765),(969,227054990180374),(972,1540278906014588953),(973,9224480049372071608498),(979,140744334278752),(980,85768349949977),(985,100617461989533),(987,1135039063399170237),(988,10603995201),(989,119860593524760),(994,9076870068535266394247),(997,609138741206458775315741474950),(1000,127008961519655),(1001,77380587377132908483698833),(1002,1139543209761308724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2652399,get4 s2652399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2652399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18cc1ad841d0c79 0x2ba011c005005e 0xd6c002403d87ca 0x12012c0250bf2) (w 0x130433940458ef6 0x28c31181a90e36 0xbc034407383ba 0x11422b84510c1a)) (q (w 0x43c0114075800a 0x114228854b00ea 0xf2040c41f000a 0x1cc3d986230256) (w 0x115c2288023005e 0x940ee83bf008a 0x1c7c002839d0846 0x1d40118081002e))) (q (q (w 0x108c1ce81f6800b 0x5440de816e8047 0xbe0518762804b 0x9c414b87b703c5) (w 0x4cc022c35306be 0x10d41f7805c80e7 0x4cc0f1405d8742 0x20620e854a80eb)) (q (w 0xaa42a5408788fa 0x21c29b853f00ba 0x1524371808080bb 0x1761d0842300ba) (w 0xd7c1fe843b0f6d 0x89c0998075052e 0x1742a083530f16 0x17629f87050742)))) (q (q (q (w 0x14f402e8019002d 0x10c40f3852c8033 0x6240d2837880bb 0x10743d3408780a2) (w 0x2be1f7845906ce 0x1c8205fc3990039 0x30414b852b02fe 0xedc0d9826b0f02)) (q (w 0xf5c1a0806709ae 0x7ec3c587cb0e22 0x108c1cc8353000a 0x14c41ca82ff07de) (w 0x1522033c53f0032 0x108c1cc806703ee 0x7404040678a6e 0x14f400c80670a82))) (q (q (w 0x1b1c0a081cc80cf 0x19e41a085010d7a 0x14f420e8541049a 0x376033853f000a) (w 0x5a073c34304e1 0x12402a413d83e6 0xa7414783950d76 0x1e040f78121035e)) (q (w 0xb8409783eb023a 0x9b421182b7079a 0x14fc3c5839906a6 0x1e3c22885490372) (w 0x14c403380dd0a96 0xbbc02140558032 0x1c7c19e80ee8087 0x6e417f83950956))))) (q (q (q (q (w 0xb041f5802b035e 0x152407f852b049a 0x64033853108a2 0x14fc3c583d7000a) (w 0xae06e854b0f1e 0x15401580430f75 0xe643c580ff0a56 0x7ec211854106a6)) (q (w 0x1400c826d0a7e 0x7429e402b80ce 0x152c00c802b06ae 0x41403c401981ba) (w 0xf8c07a80f08057 0x15601580188087 0x1e62033c0370385 0x129c35e82030fa2))) (q (q (w 0x93414285070a02 0x1e600280190162 0x3761cc835301cd 0x12e203cc079006d) (w 0x11c112805f05ce 0xd4c09c82c90f8a 0x1e41eb841d0c66 0x3042be810b0a3a)) (q (w 0x5c0fd84230b86 0x1400c86270c02 0x185a02fc63b073a 0x89c0998719042a) (w 0x1d61a9825700ea 0x5c2d1839d006e 0x17e31d805f0846 0x18ec02f835b0c79)))) (q (q (q (w 0x180413e801680bf 0x2bc31e40798032 0x11a02fc05f00f2 0x212023c3790d56) (w 0x2fc03340798282 0x5c02f83a10732 0x484022803680cf 0x10b4136866f0666)) (q (w 0x17c011842300ce 0x1c41bc4085802e 0x2c403c807186fa 0xda03cc39500ae) (w 0x18ec042807906a6 0x9b433780190046 0x108c21680c10afa 0xde002805f00ce))) (q (q (w 0x108c216841d0cdd 0x1e602f806704da 0x170c03c80730c65 0xccc00b8023006e) (w 0x1ca01bc05f00ce 0x45202fc0170046 0x1a64052809d02ae 0x87c38a808306d6)) (q (w 0x189a012c083004a 0x1d3c0384037806e 0xeb41fa84f30926 0x9542bd8345067e) (w 0x112c33080f70892 0x48416382ff072a 0xf5c0e180450c5e 0xe643c7878b08a6)))))) (q (q (q (q (q (w 0x58428d805706a6 0x140fd82830846 0x5c01180370032 0x1c4410d40458b82) (w 0x4540c181bd082e 0x28c25d836b03e6 0x940988083046e 0x9621180230742)) (q (w 0xe8423e805f0ee1 0xac22e4045808a 0xe8423e805f004a 0x9601b8019002e) (w 0xae2a981e50a21 0x105c0ef85a9008d 0xbc13b81f3031a 0x140fd8423046e))) (q (q (w 0x152023c0230106 0x234023856903a6 0x41401580570776 0x12c4275824b021a) (w 0xd041d9816d08f6 0x8c04183330386 0xdc02280b1002e 0xae0028019004a)) (q (w 0x153411a810d0a15 0x10ac011808301f6 0x5c01b80190056 0x11601b8019020a) (w 0x8dc017861d02f9 0xac1cc842b008a 0x44a012c017004a 0xda40b5832f065a)))) (q (q (q (w 0x9a40b684d509d6 0x7ec14183410766 0x15c30380050162 0x43c2dd839505fe) (w 0x182c0128019006e 0xdc00c8025021e 0x10c2b381628057 0xd4c3c587cb07ca)) (q (w 0xac1ce841d0c06 0x28c00281fb0846 0x183407d85770b2e 0xdc0878017048a) (w 0xf2015c0250032 0xefc0bd845900ea 0x108c1d0842d0e96 0xdc12280a3004a))) (q (q (w 0x5a015c02b002e 0x942ff402f848a 0xac00c8037021e 0xf60b380188057) (w 0x64012802b0dd5 0x92c0794025806e 0x2ac0fe82010af6 0x7ac000815c8057)) (q (w 0x1e3a01bc0250032 0xdc18887810872 0xc2c217879a8087 0x4740d586de808b) (w 0x172023c3eb0c3e 0x6240ab82bf061a 0x11c17783e90cd6 0x59c2e0804b026a))))) (q (q (q (q (w 0x108c3c784530bfe 0x1e2c1cc83530b3e 0xdc31380c30c5e 0x6401281eb0002) (w 0x1b9c01685c08097 0xac14384a302ae 0x6240a0821d00ba 0xbbc17a83e90cd6)) (q (w 0x167c002842305e6 0x30c31782ff0f16 0x940f580010c4e 0xe6437680cb0032) (w 0x9c4187828f06a6 0x110a015c0370096 0x17fc0f48453045a 0x1704112803d0016))) (q (q (w 0x400281fb0846 0xd4c00c802503d6 0x1284043400b8732 0x11400580cd00a2) (w 0x1bb4015874d085e 0x18bc021804b01ba 0xe64313878b0186 0x108c2cf803706a6)) (q (w 0x6401281eb0002 0x2e20f80248003 0x6fa015c0010c62 0x5ec34c402d88ae) (w 0x7ac00080030562 0xd4c1cc87cb004a 0xe00281fb0846 0x80425186e70575)))) (q (q (q (w 0x58402b80030282 0x641f780050162 0x2c31e878b0056 0x160c02d40038002) (w 0x149c19583e902ae 0x1cc402380710ad6 0x1354082810d0b0e 0x1cd41d9860d0182)) (q (w 0xe643c580030b9a 0x14058842306a6 0x6401583ef0106 0x4005863d05fe) (w 0x94000800b054e 0x1cd4011860c8007 0x2c4000863d0ca2 0xc00280190056))) (q (q (w 0x2742f540018016 0x1611b80168007 0x170a005c2170865 0x170200cc55300fe) (w 0x8e1ab85cd003a 0x101c20082eb04dd 0xe8c2c483c30036 0x162c2e680230b8a)) (q (w 0xb42b8401b88ae 0x9242dc85c10182 0x107400c858b0b8a 0x1df42e040198036) (w 0x172c2e180010b8e 0x24c06440198032 0x5a413d401b809a 0x28c00b402384fe))))))) (q (q (q (q (q (q (w 0xae38e8016804b 0x14c201bc1e1002d 0x6600c85bb021e 0x5a01ec12b002d) (w 0x83400b404383ea 0x11e1148016808b 0x5a025c1f9002d 0x26400b404d813e)) (q (w 0x156052801680a3 0x5a02dc131002d 0x77c00b405d83ba 0x19e117801680bf) (w 0x5a038c133002d 0x7ac09d4073826e 0x1e6121801680eb 0x5a03fc6cd002d))) (q (q (w 0x35400b40838ace 0x21e3708016810b 0x5a044c089002d 0x1c9c00b40938352) (w 0x27638b80168133 0x5a04fc2db002d 0x8d400b40a38c46 0x2ae3998016814b)) (q (w 0x5a057c241002d 0x137c00b40bf8cf6 0x3260cf80168187 0x5a066c0cf002d) (w 0x19fc00b40cf8d26 0x376327801681ab 0x5a073c68d002d 0x7ac1c140ef81fa)))) (q (q (q (w 0x3ce344801681e3 0x5a06fc0df002d 0x6dc00b40c7818e 0x3de0f1801681eb) (w 0x5a07ec24f002d 0xc00b401f803e 0x5e082855c8007 0x4f207fc09d06c1)) (q (w 0xb3c27441138462 0x38a011c4550046 0x38e19d86470786 0x4761e3807306c9) (w 0x1fa00cc0190b85 0x264044818900e6 0x486000864c80e7 0x62095c0b1041d))) (q (q (w 0x43c31340d581aa 0x114c2cf81b4825f 0x4ce082853c8263 0x189a09bc1cf04fd) (w 0x34c098855d0266 0x2ec19340d38c4e 0x4c6055802b022a 0x62099c1770031)) (q (w 0xdc021407180e2 0x3d622a80f4806f 0x18d428e81bb0601 0x3e429f41398c76) (w 0x14fa09dc7b90afa 0x32209fc71f0f52 0x43c28e4143884a 0x44429f41498a12))))) (q (q (q (q (w 0x178401f41518216 0x20c031859900fe 0x1a14132804d00a2 0xac0a1820b0132) (w 0x14602e85a3084a 0x1c2c01f86b900fd 0x33c04180af00c6 0x82c04c8685009a)) (q (w 0x14bc212802b0286 0x36402e8051021e 0xfe0a881490276 0x20c01381a1040d) (w 0x4f402180610d0a 0x14ec2128027810e 0x36402e852f019e 0x109402680268087))) (q (q (w 0x10c08785a304b6 0x52401f80bd0176 0x4fc02e813b02a2 0xfe2978286804f) (w 0x109421081790231 0x42ad814b0b26 0xfc27c84c5050e 0x10e27c8161003a)) (q (w 0xa6c0e281d7023d 0x4541d4803f0302 0xa1c00080430032 0x1b640c3403f8b32) (w 0x1d0c14681150746 0xc5406e403f807e 0x13e201fc03f050e 0x137401f818f003a)))) (q (q (q (w 0x13fc06285988087 0x42d0855b009b 0x14bc2cb804309f2 0x942021c4dd022a) (w 0xfc0c784c50842 0x4a2021c4dd0086 0x16640218115006a 0x41400a405189ba)) (q (w 0xafc3dd859900a2 0x5602182b9058a 0x14608a85a10235 0x742c483a301c5) (w 0x54269859900a2 0x114406181210a76 0x10c15c82bf058a 0x72028c4dd022a))) (q (q (w 0x1684026401d81e2 0x4540908051003a 0xb1415f803f051a 0x134c26e80430572) (w 0x5627c853b002a 0x52200ec5950031 0x174070404382a2 0x1461d48018809b)) (q (w 0x62030c1c90031 0xf400c40bd8396 0x33e0de8018807b 0x6206cc1d50031) (w 0xe9400c40dd874e 0x38e0eb801881c3 0x62078c1c10031 0x16c00c405980b2)))))) (q (q (q (q (q (w 0x46e0a6801880b7 0x6208fc14f0031 0x54c00c4121826a 0x4d60b780188253) (w 0x57a00cc1710031 0x58403a413b82c2 0x50e0b083aa80eb 0xd820a4c0df0089)) (q (w 0x107c00a414d80e2 0x540388386829f 0x5320a8c015083e 0x144216414d81c2) (w 0x65c09a415388ae 0xf5c0a0840107fe 0x36422b83090cee 0x1314062834109a6))) (q (q (w 0xfc08a8051029a 0x53c00a8435051a 0x14ec05880010ab6 0x42ad853b0296) (w 0x1dfc1c3403f8b32 0xfc27f8425002a 0x4ec0a8414d822a 0x2c103818300fe)) (q (w 0xb1420d87750866 0x53422b81190516 0xfc27f805d084a 0x5421a828d022a) (w 0x2e27c814f0002 0x1a0a00ac0010a85 0xb34075403f88a2 0x212075c3d9071e)))) (q (q (q (w 0x1a14022411580e2 0x168c02d803d04b6 0x1fc04c8088808b 0x10942d1804504b6) (w 0x26402a80848133 0xb0c1a6857d008a 0x7431d80010c6a 0x28409f4045884a)) (q (w 0xd9421c8414810b 0x3740658299085a 0x21421086330242 0x1aa022c045084a) (w 0x2c05e806300b2 0x147409f808b01da 0xd342be810b04b6 0x18ec02282c3067a))) (q (q (w 0x109429f85a3003a 0x4d2022c0010c6a 0x4ca031c20700ca 0x47c01c8189007a) (w 0x3c009800a80cb 0xc403a40098012 0x192c0a585f8801f 0xc603281348027)) (q (w 0xf603c803d00fd 0x19608780270a69 0x2a035c06f0011 0x1e0088007001a) (w 0x3603880e10031 0x4603e806b00f5 0x22011c0070045 0x38c03e80110606))))) (q (q (q (q (w 0xf9c0f680088023 0x1ae2038401081e 0x103c36c800f06b9 0x11441d183c30eee) (w 0x1ddc1e1806a801f 0x1be12f82ac80d7 0x62203ac1430859 0x104c21883cf00de)) (q (w 0x1c2298443088e 0x1ae217806a80df 0x97203cc0070c31 0x1c2a3407b800e) (w 0x1fe003808280fb 0x160a041c00703a1 0x1c14a4085800e 0x28600384f08133))) (q (q (w 0x22205ec0070be9 0x1c0514089800e 0x32e003862c8147 0x1f4a08cc0070d09) (w 0x1c1194121800e 0x3b600380ec8277 0x4920a6c007092d 0x1c01a4125800e)) (q (w 0x37e00380de806b 0x1320a7c0070649 0x1c07a404d800e 0xb6003802c81eb) (w 0x1ca052c0070149 0x1c0a44073800e 0x4de00381368293 0x18a018c0070061)))) (q (q (q (w 0xdc413c4007800e 0x18e1ca83d9028e 0x1f4030807b04f5 0x400e864a80c3) (w 0x13ac168818482a3 0xbf4272869b096e 0x184067808482ab 0x33c05e406180fa)) (q (w 0x10203ec27b04fe 0xce40a6404184ce 0x18c41158650810b 0x53620f80bd8002) (w 0x55e2b4877d0ac5 0x64a0acc12b0bdd 0x34c0ab81050dfe 0x8f403d415b8002))) (q (q (w 0x17ba03ec07d0142 0x147403e814b0242 0x40c08086010cda 0x157c161834d0afa) (w 0x56c29f863b0c6a 0x534080c00101a6 0x45a080c1010076 0x34c318411781a6)) (q (w 0x18407d858081a7 0x192c00a860508a6 0x492030c0010c6a 0x18f4337823f0672) (w 0x18603080d30efa 0x184090c2730c01 0x18608080d30002 0x8fc19c84530249)))))))) (q (q (q (q (q (q (q (w 0x404000864b024b 0x52c3be85ee829b 0x56c037807482b7 0xce422980950812) (w 0x18f2037c001047e 0x40403780758efa 0x1860a6806101a6 0x534030877d0a7d)) (q (w 0x34c000812101a6 0x182c092865080c3 0x18d2030c10100c2 0x562037c0010336) (w 0x184037877d008a 0x34c037807501a6 0x1df4037404580c2 0x184022853f01a6))) (q (q (w 0x1be0878060808b 0x6c10884af0259 0x11ec24484b1097e 0x7643c9834905fa) (w 0xa841c682c30e02 0x18d431b861300ae 0x6e06981b90002 0x1224275821101d5)) (q (w 0xd24076818b0346 0xb0c3808139067a 0x18d41c686130372 0x17bc2be800100ae) (w 0x6c05380b1015a 0x114069810100de 0x1df400a401b80c2 0x6e00d853f01a6)))) (q (q (q (w 0x6c030810f0c75 0x6e20f801b0a92 0x1162bd802d0ab9 0x114408280950ac5) (w 0x18d432586050812 0x18600d800102a2 0x1432037c0b10905 0x6c29385170046)) (q (w 0x11cc15580188047 0xe2434b84cf0282 0x1f42be40198682 0x38c00c863d0c02) (w 0x1bc02480530046 0xa8400d80510246 0x155a00cc11700c2 0x742048095020a))) (q (q (w 0x6c2fc85ef0bce 0x4342af40198032 0x43428b40238a16 0x2542c340538c02) (w 0x14c0a9802d0812 0x48c048801b0046 0x15aa011c1170542 0x6c2029c02d00fa)) (q (w 0x504282824b0ea6 0x1a5c23c866300da 0x15641a08389010a 0xa8402986010c1a) (w 0x14e00d80e3022e 0x161c2a685790aed 0x48c01180e300a6 0x23408b82a10036))))) (q (q (q (q (w 0x102404a40238122 0x17e42f38557003a 0x1ce400c80910046 0x66030801b00a2) (w 0x7622884570c19 0x6411180d90501 0x180a011c01b003a 0x1bac19c8421007e)) (q (w 0x88c01186010c1a 0x107c00d801d0032 0xf9c18181268033 0x44004806d00b2) (w 0x38c04783290276 0x147419e863d0672 0xc8420f855f0afa 0xa8408184950216))) (q (q (w 0x18d4058801b00a2 0x129423c843f0002 0x4600c81170d5e 0x17c4011c06b0eed) (w 0xce409d80f10842 0x6c02881030aae 0x107c00885f90032 0x4600d80510e72)) (q (w 0x18f201fc73d0c79 0x114400c8053821e 0x4620f801b0022 0x18140c980350b01) (w 0x155c01a85748033 0x3ec00c814b0bce 0x107c0094019820a 0x4400d80010032)))) (q (q (q (w 0x431a4035822e 0x1ae0a585ee80c3 0xd4008811700c2 0xd40878634806b) (w 0x45c087806b0002 0x155a01ac011006a 0x1e401a406b805a 0x91c007406f8036)) (q (w 0xf0c22883390c22 0x44375800f8036 0x1be03786fb00de 0x53c285809b0a99) (w 0x6c22b810d020a 0x1bc11c80fb006a 0xd412486b080df 0xd603786010036))) (q (q (w 0x1ac4008800f0abd 0xec01a810f0206 0x1dfa008c035021e 0x107c00e403581ae) (w 0x41c284401d8036 0x152c016852900fa 0x6c00e8537083e 0x8c35a401d8022)) (q (w 0x14a419c813b01e2 0x1a9c008801b00a2 0x76008801d0212 0x6c22880110a95) (w 0x14da00ec01d083e 0xa84091873f08ae 0x4429e80150a56 0x1ada011c01b00a2)))))) (q (q (q (q (q (w 0x74011803b8022 0xe8c22b8034803b 0x14dc21085410d4e 0x25a011c0110036) (w 0x1a3a007c011001e 0xa8433b82e50282 0xf9c0a084f6806b 0x12406880090052)) (q (w 0x3b402080e900ee 0x71c0368035014e 0xce409d817b04ce 0x3c2a081090a52) (w 0x14d41c7801b08a2 0x150c088850908e2 0x4429e83410002 0x44011801d0d4e))) (q (q (w 0x14fa004c0230076 0x14d2004c0090022 0x4da007c5370492 0x284116823d00f6) (w 0x6e19782e28023 0xe407e80370015 0x36407781350266 0x76004807101c2)) (q (w 0x3c408f80590019 0x24032400d8012 0xa6004802e8047 0x454003812901f9) (w 0x1c4212805d01aa 0x192a01ac00901ba 0x7405e4037818a 0xd42fc803f0c1a)))) (q (q (q (w 0x7631e854b01a6 0x152a01ac3150239 0x4a01dc60d00a6 0x194201fc0010492) (w 0x7401d803f0efa 0x42a5863d0c96 0x37406d401d81a6 0x150c07286fe8077)) (q (w 0x7429f80d30002 0x2240d38006807f 0x17406a81150262 0x2406e8071084a) (w 0x1060828156800f 0x4ac300823101ed 0x1c02086350bde 0x37401d802f01de))) (q (q (w 0x34c01f800100e2 0x102003c009003a 0xbe0048001005e 0x96c015826500e5) (w 0x15f4212805d018e 0xb0c0a5834d0bde 0x394017863b0c6a 0x34c01f8001000e)) (q (w 0xa003c009003a 0xe400540038012 0x364099813501de 0x24038800301c2) (w 0xa5c3db835e803b 0x1c21a80ff013a 0x4bc29e402f8012 0xee00e85fe8073))))) (q (q (q (q (w 0x189c37781050089 0x17b431585ff028e 0xe429e80010076 0x20c06780308077) (w 0x2c07b803f808e 0x37400185ff01de 0x5a022c00900e2 0x18c0d98277000a)) (q (w 0xf641b6824b00ae 0x189c0048147071a 0x17b431585ff0c5e 0x14f401c803b008a) (w 0x3401740398002 0x4fc021802500fe 0x3bc03880030016 0xc2006c00901ba))) (q (q (w 0x2403f806701e2 0x1c400680f68063 0x14fa006c00901ba 0xe4000854308e2) (w 0x19a4102403b801a 0xe4000824d0076 0xee29a800d801a 0xec006810f0bdd)) (q (w 0xee00e8536801b 0x13c0b28021055d 0xdba010c4b10912 0xad41d784cb09c6) (w 0x86400d835105f6 0xaf41ef84d50042 0x51c15083410612 0xe4405980b7071e)))) (q (q (q (w 0xe414180070076 0x1bfc00680150a8a 0x1ba2003c039002a 0x3bc00580f70062) (w 0x34038801d0006 0x6e00483a3000e 0x4342c080a50a41 0x52c30284570182)) (q (w 0x1c00680010036 0x10200dc0090072 0x9401c80070002 0x37400d80f7005e) (w 0x1a00dc00900e2 0x6e00d80390296 0x1409e805f0195 0x92c2908193004a))) (q (q (w 0x240008669021a 0x4003801b0c0a 0x1802003c00d0072 0x3dc077800b007e) (w 0x2403880dd0006 0xe40a5853e8007 0x18d400680070006 0x15d2001c001000e)) (q (w 0x179c07d810500d6 0x51400680030a6a 0xc00085f30072 0x9c001c0030bde) (w 0x46405540078012 0x156404580af0016 0x3c07d81050aee 0x31c0fd8249000e))))))) (q (q (q (q (q (w 0x36004800300ba 0x1c2ff829f002d 0x3e00480030a7a 0x9ca00ac6ff0029) (w 0x4142a640178002 0x2ac00580bb01f6 0x5c14f80df0292 0x340078007002a)) (q (w 0xc02e80c7084a 0xd408c400d8012 0x15f412d802b0126 0x924300853f01f2) (w 0x17406384250746 0x3e004800d0006 0x180200ac00d0c4d 0x15f2003c00d000e))) (q (q (w 0x52412d82c3069a 0x18400a8425000e 0x174063800f0c76 0xe0048003001a) (w 0x12a003c0090279 0x24012400d8012 0x560048054801f 0x8c200bc00900b9)) (q (w 0x2404c401b8012 0x860048086803b 0x27a012c0090111 0x2405140278012) (w 0xbe00480be8057 0x1f52018c0090185 0x2406440358012 0xee00480cc8073)))) (q (q (q (w 0x3ca01fc00901cd 0x2402640438012 0x11e00480f4808b 0xa7a00fc009003d) (w 0x2400240498012 0x12e0048112800b 0xf2026c00900b5 0x1400340098012)) (q (w 0x1e0018068800b 0x2c00a804d0019 0x1600780048017 0x34a005c0430015) (w 0x360018629083a 0x46c09480250015 0xa409f8034802b 0x1832012c54b0a92))) (q (q (w 0xa43754037806e 0x340128037007b 0x14424340258002 0x43c30640378a92) (w 0x960128037007a 0xde01280030d49 0x3401b873d00d1 0xc2201bc003004a)) (q (w 0x8421480f104c2 0x10d420680b90056 0x86001800f00a2 0x46c19086dd040d) (w 0xe4150802b014e 0x3c31f85f1002e 0x841a0841d0006 0xc32f400f8002))))) (q (q (q (q (w 0x34034800f083a 0xdc01282590006 0x11c4011400f8006 0x4007800d0a86) (w 0xd4306400f821e 0x1a00bc00f0c16 0x202003c017001e 0x15240018541008e)) (q (w 0xfc189802e801f 0x5e0a980510036 0x8601f83130095 0x144206800508ba) (w 0xa4020402382a6 0x3c00080230ca2 0x160400885208047 0x52c060810d08a6))) (q (q (w 0x7ec00080230026 0x46003800d001e 0x1420e80030169 0x962002c153081a) (w 0xb40c940138006 0x140a580c10b02 0x4400780010026 0x17e2002c00d000e)) (q (w 0x14420684250042 0x1094022401182a6 0x19442fb80150012 0x642fc40098022) (w 0x115c000801d04da 0x17dc22987388023 0x2400886510286 0x1c001800f0002)))) (q (q (q (w 0x2d2004c005001a 0x107400185f10092 0x1c0028009001e 0x43be863e800b) (w 0x64a003c41d0006 0x43be864b0052 0x340038005001a 0xc409f4005800a)) (q (w 0x1e002863d08a2 0x17bc01d8313003d 0x1c30080170296 0x18d431e853f0c76) (w 0x1e002800d0002 0x1431e8029027d 0x98c05482188013 0xcc25b8479056a))) (q (q (w 0xd2c1a484e502aa 0xb0c0cc82a10016 0x6c013842d0286 0xe1400486010cde) (w 0x18d400383ef07b2 0x14fc319863d0002 0x1431b8613001a 0x14319841d0006)) (w 0x6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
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
  have good : Claims4 f s2652399 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2907,(R Z4070 u112 112)⟩,⟨(R u65 Z434 65),(R (R Z1658 u80 80) u92 92),Z3437,(R u65 Z434 65)⟩,⟨(R u16 Z788 16),(R u36 Z2030 36),Z3883,(R u16 Z788 16)⟩,⟨(R u85 Z1065 85),Z2646,Z3974,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1496,(R u58 (R u57 Z2955 57) 58),Z4096⟩,⟨(R u106 Z503 106),(R u36 Z1773 36),Z3575,(R u106 Z503 106)⟩,⟨Z883,(R (R Z2195 u44 44) u59 59),Z3911,Z883⟩,⟨(R u85 Z1156 85),(R u124 Z2682 124),(R Z3999 u112 112),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1543,(R Z3206 u122 122),Z4143⟩,⟨(R (R Z562 u76 76) u107 107),(R u101 Z1895 101),Z3668,(R (R Z562 u76 76) u107 107)⟩,⟨Z936,(R u63 Z2388 63),(R Z3932 u76 76),Z936⟩,⟨Z1215,Z2778,(R Z4024 u107 107),Z1215⟩⟩,⟨⟨Z284,Z1585,Z3320,Z284⟩,⟨(R Z720 u80 80),Z1958,Z3787,(R Z720 u80 80)⟩,⟨Z989,(R Z2591 u122 122),Z3953,Z989⟩,⟨(R u121 Z1271 121),Z2829,Z4045,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1390 u92 92),(R u121 Z2935 121),Z4074⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1698 65) 101),Z3508,(R u65 Z449 65)⟩,⟨(R u16 Z793 16),(R (R Z2059 u100 100) u112 112),(R Z3895 u76 76),(R u16 Z793 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2651,Z3981,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1527,(R u124 (R u108 Z3084 108) 124),(R Z4125 u107 107)⟩,⟨Z516,(R (R Z1815 u100 100) u107 107),Z3611,Z516⟩,⟨Z906,Z2325,(R Z3918 u76 76),Z906⟩,⟨(R u85 Z1167 85),(R u124 Z2691 124),Z4003,(R u85 Z1167 85)⟩⟩,⟨⟨Z141,Z1550,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4150⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z3719,(R (R Z589 u28 28) u44 44)⟩,⟨Z959,(R u63 Z2394 63),(R Z3936 u76 76),Z959⟩,⟨Z1219,Z2793,Z4029,Z1219⟩⟩,⟨⟨(R Z298 u69 69),(R Z1601 u127 127),Z3327,(R Z298 u69 69)⟩,⟨(R Z771 u80 80),(R u101 Z1986 101),Z3820,(R Z771 u80 80)⟩,⟨(R Z1015 u28 28),Z2613,Z3957,(R Z1015 u28 28)⟩,⟨Z1282,Z2851,Z4051,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,(R u121 Z2940 121),(R Z4084 u107 107)⟩,⟨Z471,(R u36 Z1724 36),Z3514,Z471⟩,⟨(R u16 Z797 16),(R u108 (R u106 Z2154 106) 108),Z3900,(R u16 Z797 16)⟩,⟨(R u85 Z1106 85),(R u36 Z2659 36),Z3985,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,(R u121 Z3138 121),(R Z4131 u107 107)⟩,⟨Z522,(R (R u36 Z1843 36) u44 44),Z3652,Z522⟩,⟨Z923,Z2345,(R Z3922 u76 76),Z923⟩,⟨Z1180,(R u101 (R u85 Z2742 85) 101),Z4010,Z1180⟩⟩,⟨⟨Z158,(R u63 Z1563 63),(R u124 Z3301 124),Z4163⟩,⟨Z648,(R u37 Z1911 37),Z3737,Z648⟩,⟨Z969,(R (R Z2456 u44 44) u64 64),Z3942,Z969⟩,⟨Z1223,Z2802,Z4035,Z1223⟩⟩,⟨⟨Z343,(R (R Z1628 u28 28) u64 64),Z3337,Z343⟩,⟨(R Z775 u80 80),(R u101 Z1997 101),Z3830,(R Z775 u80 80)⟩,⟨Z1038,Z2630,Z3963,Z1038⟩,⟨(R (R Z1336 u92 92) u122 122),Z2866,Z4057,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1487 85),(R u121 Z2944 121),Z4088⟩,⟨Z491,(R u106 Z1758 106),Z3563,Z491⟩,⟨(R u85 (R u65 Z862 65) 85),Z2188,Z3905,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),(R u124 Z2675 124),Z3990,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1539,Z3198,(R Z4136 u112 112)⟩,⟨Z533,(R u101 Z1890 101),Z3660,Z533⟩,⟨Z929,(R u106 Z2374 106),(R Z3926 u76 76),Z929⟩,⟨Z1200,Z2764,Z4018,Z1200⟩⟩,⟨⟨Z173,Z1574,(R (R Z3314 u112 112) u127 127),Z173⟩,⟨Z671,(R u101 Z1938 101),Z3761,Z671⟩,⟨Z980,Z2577,Z3946,Z980⟩,⟨Z1228,(R u63 Z2811 63),(R Z4041 u112 112),Z1228⟩⟩,⟨⟨(R Z403 u80 80),(R Z1654 u92 92),Z3424,(R Z403 u80 80)⟩,⟨(R u16 Z783 16),(R u36 Z2017 36),Z3868,(R u16 Z783 16)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2642,Z3968,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2884 u64 64),Z4063,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1366 u28 28) u59 59),Z2908,Z4071⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1666 1) 37),Z3488,(R u65 Z441 65)⟩,⟨(R u16 Z789 16),Z2047,Z3884,(R u16 Z789 16)⟩,⟨(R u85 Z1066 85),Z2647,Z3976,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1500,(R u124 (R u121 Z3027 121) 124),Z4099⟩,⟨(R u106 Z504 106),(R u36 Z1774 36),Z3577,(R u106 Z504 106)⟩,⟨Z894,(R (R Z2196 u41 41) u59 59),Z3913,Z894⟩,⟨(R u85 Z1157 85),(R u124 Z2684 124),(R Z4000 u112 112),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1544,(R Z3207 u122 122),Z4144⟩,⟨(R u16 Z566 16),(R u101 Z1896 101),Z3670,(R u16 Z566 16)⟩,⟨Z941,Z2389,(R Z3933 u76 76),Z941⟩,⟨Z1216,Z2790,(R Z4025 u112 112),Z1216⟩⟩,⟨⟨Z287,Z1587,Z3321,Z287⟩,⟨Z722,(R u37 Z1971 37),Z3789,Z722⟩,⟨(R Z1011 u28 28),(R Z2592 u122 122),Z3954,(R Z1011 u28 28)⟩,⟨(R u121 Z1274 121),Z2838,Z4046,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1391 u92 92),(R u121 Z2936 121),Z4075⟩,⟨Z455,(R u101 (R u65 Z1703 65) 101),Z3509,Z455⟩,⟨(R u16 Z794 16),(R u121 (R u106 Z2096 106) 121),Z3896,(R u16 Z794 16)⟩,⟨Z1076,(R u36 Z2653 36),Z3982,Z1076⟩⟩,⟨⟨(R u65 Z67 65),Z1529,(R u124 (R u108 Z3095 108) 124),(R Z4126 u107 107)⟩,⟨Z518,(R (R u36 Z1839 36) u44 44),Z3614,Z518⟩,⟨Z920,Z2329,(R Z3919 u76 76),Z920⟩,⟨(R u85 Z1168 85),(R Z2696 u100 100),Z4004,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1553,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4152⟩,⟨Z618,(R u37 Z1906 37),Z3721,Z618⟩,⟨Z962,(R u63 Z2399 63),(R Z3938 u76 76),Z962⟩,⟨Z1220,Z2794,Z4030,Z1220⟩⟩,⟨⟨Z331,(R Z1603 u127 127),Z3328,Z331⟩,⟨(R Z772 u80 80),(R u101 Z1987 101),Z3826,(R Z772 u80 80)⟩,⟨Z1016,(R (R Z2615 u49 49) u59 59),Z3959,Z1016⟩,⟨Z1288,(R Z2856 u127 127),Z4052,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1475 85),(R u121 Z2941 121),(R Z4085 u112 112)⟩,⟨Z473,(R u36 Z1728 36),Z3515,Z473⟩,⟨Z830,(R u108 (R u106 Z2156 106) 108),Z3901,Z830⟩,⟨(R u85 Z1107 85),(R u36 Z2663 36),Z3986,(R u85 Z1107 85)⟩⟩,⟨⟨Z88,Z1536,(R Z3155 u127 127),(R Z4133 u112 112)⟩,⟨Z528,(R (R u36 Z1844 36) u44 44),Z3654,Z528⟩,⟨Z924,(R u106 Z2361 106),(R Z3923 u76 76),Z924⟩,⟨Z1182,(R u101 (R u85 Z2745 85) 101),Z4013,Z1182⟩⟩,⟨⟨(R u36 Z159 36),(R u63 Z1566 63),(R u124 Z3303 124),(R u36 Z159 36)⟩,⟨Z650,(R u101 Z1932 101),Z3756,Z650⟩,⟨Z970,(R u121 Z2516 121),Z3943,Z970⟩,⟨Z1225,Z2803,Z4036,Z1225⟩⟩,⟨⟨Z346,Z1634,Z3339,Z346⟩,⟨Z776,(R u101 Z1998 101),Z3832,Z776⟩,⟨(R Z1039 u92 92),Z2636,Z3964,(R Z1039 u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2869,Z4058,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1488 85),(R (R u121 Z2945 121) u122 122),Z4089⟩,⟨(R u106 Z492 106),(R Z1761 u100 100),Z3564,(R u106 Z492 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3908 u107 107),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),Z2677,Z3992,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1540,Z3199,(R Z4137 u112 112)⟩,⟨Z550,(R u101 Z1891 101),Z3661,Z550⟩,⟨Z930,(R Z2379 u112 112),(R Z3927 u76 76),Z930⟩,⟨Z1201,Z2767,Z4019,Z1201⟩⟩,⟨⟨Z179,Z1580,Z3317,Z179⟩,⟨(R u16 Z684 16),(R u101 Z1939 101),Z3762,(R u16 Z684 16)⟩,⟨Z982,Z2586,Z3948,Z982⟩,⟨Z1230,(R u63 Z2814 63),Z4042,Z1230⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1655 u80 80) u92 92),Z3432,(R Z404 u80 80)⟩,⟨(R u16 Z784 16),(R u36 Z2022 36),Z3875,(R u16 Z784 16)⟩,⟨(R u85 Z1060 85),Z2643,(R Z3971 u107 107),(R u85 Z1060 85)⟩,⟨Z1341,(R Z2885 u64 64),Z4065,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1388 u92 92),Z2910,Z4072⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),Z3500,(R u65 Z443 65)⟩,⟨(R u16 Z790 16),Z2053,Z3885,(R u16 Z790 16)⟩,⟨(R u85 Z1068 85),Z2648,Z3977,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1501,(R u124 (R u121 Z3029 121) 124),Z4100⟩,⟨(R u106 Z505 106),Z1810,Z3578,(R u106 Z505 106)⟩,⟨Z897,(R (R Z2299 u41 41) u61 61),Z3914,Z897⟩,⟨(R u85 Z1159 85),Z2686,Z4001,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1545,(R Z3209 u122 122),Z4146⟩,⟨(R u16 Z570 16),(R u101 Z1898 101),Z3680,(R u16 Z570 16)⟩,⟨Z944,(R u63 Z2390 63),(R Z3934 u76 76),Z944⟩,⟨Z1217,Z2791,Z4026,Z1217⟩⟩,⟨⟨Z288,Z1591,Z3322,Z288⟩,⟨(R Z723 u80 80),Z1983,Z3791,(R Z723 u80 80)⟩,⟨(R Z1013 u28 28),(R Z2593 u122 122),Z3955,(R Z1013 u28 28)⟩,⟨(R u121 Z1277 121),Z2839,Z4048,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1392 u92 92),(R u121 Z2938 121),Z4077⟩,⟨Z459,(R u101 (R u65 Z1704 65) 101),Z3510,Z459⟩,⟨(R u16 Z795 16),(R u121 (R u106 Z2100 106) 121),Z3897,(R u16 Z795 16)⟩,⟨(R u85 Z1103 85),Z2654,Z3983,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1530,(R u124 (R (R Z3100 u92 92) u122 122) 124),(R Z4128 u107 107)⟩,⟨Z519,(R (R u36 Z1840 36) u44 44),Z3632,Z519⟩,⟨Z921,Z2332,(R Z3920 u76 76),Z921⟩,⟨(R u85 Z1170 85),(R u37 (R u21 Z2710 21) 37),Z4006,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u63 Z1560 63),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4155⟩,⟨Z645,(R u37 Z1908 37),Z3722,Z645⟩,⟨Z967,(R u63 Z2401 63),Z3940,Z967⟩,⟨Z1221,Z2796,Z4032,Z1221⟩⟩,⟨⟨Z334,Z1606,Z3333,Z334⟩,⟨(R Z773 u80 80),(R u101 Z1995 101),Z3828,(R Z773 u80 80)⟩,⟨(R Z1036 u92 92),(R (R Z2616 u49 49) u59 59),Z3961,(R Z1036 u92 92)⟩,⟨(R (R Z1309 u25 25) u28 28),(R Z2858 u127 127),(R Z4055 u107 107),(R (R Z1309 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1478 85),(R u121 Z2942 121),(R Z4086 u112 112)⟩,⟨Z476,(R Z1737 u42 42),Z3521,Z476⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 (R u106 Z2158 106) 108),Z3902,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1108 85),(R u36 Z2666 36),Z3987,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1537,Z3158,(R Z4134 u112 112)⟩,⟨Z531,(R u37 (R Z1888 u5 5) 37),Z3656,Z531⟩,⟨Z925,(R u106 Z2362 106),(R Z3924 u76 76),Z925⟩,⟨Z1189,(R u101 (R u85 Z2746 85) 101),Z4014,Z1189⟩⟩,⟨⟨(R u36 Z160 36),(R u63 Z1571 63),Z3305,(R u36 Z160 36)⟩,⟨Z656,(R u101 Z1934 101),Z3758,Z656⟩,⟨Z971,Z2537,Z3944,Z971⟩,⟨Z1226,Z2804,Z4037,Z1226⟩⟩,⟨⟨(R Z400 u80 80),Z1641,Z3341,(R Z400 u80 80)⟩,⟨(R u16 Z778 16),(R u101 Z2000 101),Z3854,(R u16 Z778 16)⟩,⟨(R Z1040 u92 92),Z2639,Z3965,(R Z1040 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2880 u64 64),Z4060,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1490 85),(R u58 (R u57 Z2951 57) 58),Z4090⟩,⟨(R u106 Z495 106),Z1765,Z3570,(R u106 Z495 106)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3909 u112 112),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1129,(R u124 Z2678 124),(R Z3997 u107 107),Z1129⟩⟩,⟨⟨(R u65 Z125 65),Z1541,Z3200,(R Z4139 u112 112)⟩,⟨Z555,(R u101 Z1892 101),Z3663,Z555⟩,⟨Z932,Z2382,(R (R Z3930 u76 76) u107 107),Z932⟩,⟨Z1213,Z2768,Z4020,Z1213⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1582,Z3318,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z718 u80 80),(R u101 Z1940 101),Z3763,(R Z718 u80 80)⟩,⟨Z983,(R Z2588 u122 122),(R Z3951 u107 107),Z983⟩,⟨(R u121 Z1265 121),(R u63 Z2815 63),Z4043,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z405 u80 80),(R Z1656 u80 80),Z3433,(R Z405 u80 80)⟩,⟨(R u16 Z786 16),(R u36 Z2023 36),Z3880,(R u16 Z786 16)⟩,⟨(R u85 Z1061 85),Z2644,(R Z3972 u112 112),(R u85 Z1061 85)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2887,Z4066,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1389 u92 92),Z2911,Z4073⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1692 65) 101),Z3505,(R u65 Z447 65)⟩,⟨(R u16 Z792 16),(R (R Z2058 u100 100) u112 112),Z3886,(R u16 Z792 16)⟩,⟨(R u85 Z1069 85),(R u36 Z2650 36),Z3979,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1511,(R u121 Z3040 121),(R (R Z4124 u107 107) u112 112)⟩,⟨Z512,(R (R Z1813 u100 100) u107 107),Z3579,Z512⟩,⟨Z898,(R u101 Z2317 101),Z3916,Z898⟩,⟨(R u85 Z1166 85),(R u124 Z2688 124),Z4002,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1546,(R Z3210 u122 122),Z4149⟩,⟨(R u16 Z576 16),(R u101 Z1901 101),Z3716,(R u16 Z576 16)⟩,⟨Z945,(R u63 Z2392 63),(R Z3935 u76 76),Z945⟩,⟨Z1218,Z2792,Z4027,Z1218⟩⟩,⟨⟨(R Z296 u69 69),Z1596,Z3325,(R Z296 u69 69)⟩,⟨Z762,(R u101 Z1985 101),Z3816,Z762⟩,⟨(R Z1014 u28 28),Z2594,Z3956,(R Z1014 u28 28)⟩,⟨(R u121 Z1280 121),Z2842,Z4050,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1393,(R u121 Z2939 121),(R Z4083 u107 107)⟩,⟨Z462,Z1712,Z3512,Z462⟩,⟨(R u16 Z796 16),(R u108 (R u106 Z2145 106) 108),Z3899,(R u16 Z796 16)⟩,⟨(R u85 Z1104 85),(R u36 Z2657 36),Z3984,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1532,(R u121 Z3137 121),(R Z4129 u107 107)⟩,⟨Z521,(R (R u36 Z1842 36) u44 44),Z3635,Z521⟩,⟨Z922,Z2343,(R Z3921 u76 76),Z922⟩,⟨(R u85 Z1171 85),(R u101 (R u85 Z2736 85) 101),Z4008,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u63 Z1562 63),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4159⟩,⟨Z647,(R u37 Z1910 37),Z3724,Z647⟩,⟨Z968,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3941,Z968⟩,⟨Z1222,Z2797,Z4034,Z1222⟩⟩,⟨⟨Z335,(R u16 Z1609 16),Z3335,Z335⟩,⟨(R Z774 u80 80),(R u101 Z1996 101),Z3829,(R Z774 u80 80)⟩,⟨(R Z1037 u92 92),(R (R Z2618 u49 49) u59 59),Z3962,(R Z1037 u92 92)⟩,⟨Z1319,Z2859,(R Z4056 u112 112),Z1319⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1482 85),(R u121 Z2943 121),Z4087⟩,⟨(R Z481 u42 42),(R u106 Z1755 106),Z3524,(R Z481 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u106 Z2168 106) u122 122),Z3903,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1109 85),Z2674,Z3988,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1538,Z3186,(R Z4135 u112 112)⟩,⟨Z532,(R u101 Z1889 101),Z3658,Z532⟩,⟨Z927,(R u106 Z2372 106),(R Z3925 u76 76),Z927⟩,⟨Z1195,Z2753,Z4017,Z1195⟩⟩,⟨⟨(R u36 Z161 36),(R u63 Z1572 63),(R u124 Z3308 124),(R u36 Z161 36)⟩,⟨(R Z669 u69 69),(R u101 Z1937 101),Z3760,(R Z669 u69 69)⟩,⟨Z972,Z2541,Z3945,Z972⟩,⟨Z1227,Z2806,(R Z4040 u107 107),Z1227⟩⟩,⟨⟨Z402,(R (R Z1653 u80 80) u92 92),Z3412,Z402⟩,⟨(R u16 Z781 16),Z2009,Z3861,(R u16 Z781 16)⟩,⟨(R Z1041 u92 92),Z2641,Z3966,(R Z1041 u92 92)⟩,⟨(R Z1339 u122 122),(R Z2881 u64 64),Z4061,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1493 85),(R u58 (R u57 Z2953 57) 58),Z4095⟩,⟨Z502,(R u36 Z1770 36),Z3572,Z502⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3910,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1130 21),Z2680,(R Z3998 u107 107),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1542,(R Z3205 u122 122),Z4141⟩,⟨(R (R Z560 u76 76) u107 107),(R u101 Z1894 101),Z3665,(R (R Z560 u76 76) u107 107)⟩,⟨Z934,(R u63 Z2385 63),(R (R Z3931 u76 76) u112 112),Z934⟩,⟨Z1214,Z2769,Z4021,Z1214⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1584,Z3319,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z719 u80 80),(R u101 Z1941 101),Z3784,(R Z719 u80 80)⟩,⟨Z985,(R Z2589 u122 122),(R Z3952 u112 112),Z985⟩,⟨(R u121 Z1268 121),(R u63 Z2823 63),Z4044,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1657 u80 80) u92 92),Z3436,(R u1 Z408 1)⟩,⟨(R u16 Z787 16),(R u36 Z2028 36),Z3881,(R u16 Z787 16)⟩,⟨(R u85 Z1062 85),Z2645,Z3973,(R u85 Z1062 85)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2906,(R Z4069 u107 107),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
