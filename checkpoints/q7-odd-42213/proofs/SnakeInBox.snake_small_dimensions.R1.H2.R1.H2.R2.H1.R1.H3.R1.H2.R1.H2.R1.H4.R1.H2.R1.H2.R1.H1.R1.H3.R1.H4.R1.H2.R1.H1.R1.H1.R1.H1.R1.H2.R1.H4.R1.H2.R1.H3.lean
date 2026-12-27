import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2694931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597560) (lf 57349) (lf 57349)) (lf 1433763) (lf 132506252353681) (lf 3482023)) (node (lf 95118293049477) (lf 132503030800529) (lf 123710025195735) (lf 3342667)) (node (lf 47832446984199) (lf 139101174472877) (lf 7047258153) (lf 126453501706256)) (node (lf 237585) (lf 127007486173319) (lf 9445818464106941382832) (lf 11274838056))) (node (node (node (lf 4630585349) (lf 15772336214) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 972894631594852500) (lf 3309861)) (node (lf 927837190414786694) (lf 12148056213) (lf 140752589668568) (lf 3375457)) (node (lf 87421711769747) (lf 4228309039) (lf 2056427) (lf 126454307012636)) (node (lf 24741763391493) (lf 1794255) (lf 991285) (lf 117659824472116))) (node (node (node (lf 9597689991) (lf 138553766936676) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 8191327264458147414166) (lf 3375413)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 1062977070777794724) (lf 3252619)) (node (lf 1946329101) (lf 17248559295) (lf 139104127393965) (lf 10604077086)) (node (lf 1368103) (lf 15906480269) (lf 1711436585126035516) (lf 126456051843126))) (node (node (lf 2751537157) (lf 91880723694654925561987088) (lf 16846119067) (lf 3178821)) (node (lf 99516339626117) (lf 12819325083) (lf 9076870067985174806694) (lf 3441023)) (node (lf 122606218076311) (lf 125908377247941) (lf 1974385) (lf 15033720928)) (node (lf 127005875298439) (lf 16040714383) (lf 141304224686305) (lf 12885884992)))) (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 14698586323) (lf 3211535)) (node (lf 918828892453707908) (lf 12282405043) (lf 123710025097375) (lf 3391829)) (node (lf 100615985488007) (lf 139100905971869) (lf 8121032745) (lf 86871887822876)) (node (lf 6510092317) (lf 4765294601) (lf 2023635) (lf 123156577386536))) (node (node (node (lf 10000343173) (lf 125359358771296) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 52232641372183) (lf 3375401)) (node (lf 792713258540826760) (lf 34638307581975) (lf 15504023779) (lf 3424615)) (node (lf 120407060603027) (lf 106115691405471) (lf 68727060930637) (lf 138548935098396)) (node (lf 55528088969221) (lf 5436448837) (lf 827477) (lf 12080472116))) (node (node (node (lf 10134610055) (lf 138553901154406) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 9076798001593970114710) (lf 3359031)) (node (lf 1220629) (lf 12953493673) (lf 1612349146718330918) (lf 3449251)) (node (lf 86322065875085) (lf 565315) (lf 7584211047) (lf 11274616867)) (node (lf 56628540153895) (lf 7449747535) (lf 141304224653501) (lf 12214796342))) (node (node (lf 335881) (lf 132503030849705) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 810733704834072708) (lf 9224227824150620029082) (lf 7047274597) (lf 85771570872336)) (node (lf 855771350710796430) (lf 954875284410613892) (lf 13577312605488510992432) (lf 15436374118)) (node (lf 10920688686960707141640) (lf 7583965263) (lf 141304157569248) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 15772319828) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 8043744303020015894674) (lf 3326229)) (node (lf 113809185431687) (lf 12282388627) (lf 1843297) (lf 3473751)) (node (lf 819742003734659206) (lf 9298010295745849426076) (lf 132506789388457) (lf 100066027552796)) (node (lf 303139) (lf 1477237857080344584) (lf 2056371) (lf 131952670539816))) (node (node (node (lf 11074117765) (lf 131956428636256) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 1540282755446259734) (lf 3522857)) (node (lf 936845489248256136) (lf 1396149973036613654) (lf 130307766132933) (lf 3162479)) (node (lf 837756402579759250) (lf 105015911309471) (lf 139104396091621) (lf 100066161770526)) (node (lf 125905692598437) (lf 7315497029) (lf 16577781943) (lf 138550545711156))) (node (node (node (lf 13355901063) (lf 1925240) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 15034163412) (lf 3506487)) (node (lf 3557007381) (lf 12886376616) (lf 131407277777063) (lf 3187075)) (node (lf 846763051944411276) (lf 1728707) (lf 132507192058063) (lf 12214255651)) (node (lf 88859811120685952352403462) (lf 14027448519) (lf 139105000063164) (lf 116561118134336))) (node (node (lf 92368641532038) (lf 106114751766697) (lf 6510338139) (lf 3457353)) (node (lf 5838659603) (lf 139101174472891) (lf 62129454243881) (lf 98965710602256)) (node (lf 999903581552427150) (lf 5839118407) (lf 132507192107217) (lf 16107462768)) (node (lf 11342749833) (lf 7583965201) (lf 3187075) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 123159664394326) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 117112149942421) (lf 3490073)) (node (lf 96217938911367) (lf 1387141674136010772) (lf 141302345490641) (lf 3178845)) (node (lf 172041) (lf 4362592311) (lf 893035) (lf 116558702215196)) (node (lf 1466531) (lf 1695949) (lf 1126035161941164210) (lf 105565196386356))) (node (node (node (lf 13221798021) (lf 15301697636) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 119311441649815) (lf 3309867)) (node (lf 10134659219) (lf 12819292311) (lf 1062977070778040516) (lf 3441009)) (node (lf 981886983952621714) (lf 4362592305) (lf 139104396091565) (lf 117658348077086)) (node (lf 125906229436549) (lf 15906513101) (lf 16980598971) (lf 116560447045686))) (node (node (node (lf 2751537159) (lf 138554572243056) (lf 2751537159) (lf 2751537159)) (lf 35737416572945) (lf 14967070931) (lf 3375425)) (node (lf 83418980840616371454885892) (lf 1414164371881811994) (lf 9076870068535266394278) (lf 3416479)) (node (lf 103364630315148) (lf 6778626117) (lf 1080995317913796814) (lf 1335363)) (node (lf 127004935774343) (lf 14966972615) (lf 25636487230) (lf 126456722931776))) (node (node (lf 112709673787525) (lf 132504104607917) (lf 6376087639) (lf 3195211)) (node (lf 5838659591) (lf 106115557138605) (lf 66528037642341) (lf 116557896908816)) (node (lf 253969) (lf 56630687883271) (lf 9445818464107210014928) (lf 16912769148)) (node (lf 10994736881380318609442) (lf 132505178595473) (lf 3293443) (lf 1597547))))) (node (node (node (node (node (lf 548869) (lf 16912449603) (lf 548869) (lf 548869)) (lf 1532079) (lf 1080987069898670284) (lf 3514795)) (node (lf 112711552966797) (lf 132504104607889) (lf 123710025195679) (lf 3490125)) (node (lf 100615985488019) (lf 139101174472861) (lf 8121098345) (lf 131951059927056)) (node (lf 532509) (lf 127008023044231) (lf 9445818463007429755056) (lf 13087604776))) (node (node (node (lf 2483200005) (lf 131955757547606) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 117112082825364) (lf 3162407)) (node (lf 927837191354310790) (lf 103915996881045) (lf 140752589668560) (lf 3490145)) (node (lf 102815008792731) (lf 4228309023) (lf 1941613) (lf 15771861020)) (node (lf 55528357437477) (lf 1794243) (lf 1024101) (lf 123157382692916))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 9076798002144061571222) (lf 3391797)) (node (lf 12013756563) (lf 12953510069) (lf 1892455) (lf 3375481)) (node (lf 4093878293) (lf 12953559217) (lf 8855504637150434525356) (lf 131951999451166)) (node (lf 30239724216359) (lf 1062963875027648652) (lf 141304224768237) (lf 12214689846))) (node (node (lf 2751602697) (lf 91882494649641645491191824) (lf 1126021967331868826) (lf 3227973)) (node (lf 117108525670533) (lf 16845889723) (lf 1908841) (lf 3473791)) (node (lf 105014032031887) (lf 117111747289221) (lf 62129856716849) (lf 15301640227)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 141304224686273) (lf 138551351017536)))) (node (node (node (node (lf 1204357) (lf 125358553464916) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 14295916691) (lf 3490065)) (node (lf 9961593105864873598982) (lf 12550840499) (lf 122610245099679) (lf 3359063)) (node (lf 118208171532423) (lf 139100905906333) (lf 132506789404901) (lf 10940022812)) (node (lf 532497) (lf 7047012361) (lf 2023603) (lf 125355600674856))) (node (node (node (lf 11074084997) (lf 126458870415456) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 188022797295686) (lf 3424553)) (node (lf 936828446616682632) (lf 170428463505446) (lf 1876069) (lf 3457383)) (node (lf 120407194820755) (lf 106115691372719) (lf 68727060930605) (lf 10940039198)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 827445) (lf 15772057652))) (node (node (node (lf 11208351879) (lf 16107044971) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 123709622509781) (lf 3408183)) (node (lf 1946329107) (lf 12886393012) (lf 1612345848116068390) (lf 3473785)) (node (lf 103914386186389) (lf 581699) (lf 7584211023) (lf 11275624488)) (node (lf 56627600613383) (lf 6375989319) (lf 140754468946156) (lf 138550679928886))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 105181121531399715726917660) (lf 3375433)) (node (lf 954848892909928580) (lf 1548349) (lf 57731273498665) (lf 86871082516496)) (node (lf 999886538786652302) (lf 1026932878448541828) (lf 13577312605488242360368) (lf 1335403)) (node (lf 10920940888539839889416) (lf 7583965261) (lf 141304157569216) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 131955623329876) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 1744981) (lf 3375385)) (node (lf 96217938927759) (lf 12550824083) (lf 6510338141) (lf 3490135)) (node (lf 963870385950048390) (lf 1564735) (lf 128108541542568) (lf 105563585773596)) (node (lf 319523) (lf 1477237857751449608) (lf 1859795) (lf 11275272232))) (node (node (node (lf 13221601413) (lf 15033368672) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 122610110881991) (lf 3162411)) (node (lf 936845489248239752) (lf 12282388647) (lf 130307766132901) (lf 3285391)) (node (lf 981871590655615122) (lf 105015642808479) (lf 132507057823949) (lf 105563719991326)) (node (lf 125906229469349) (lf 7315628109) (lf 16577650871) (lf 105565330604086))) (node (node (node (lf 13356032135) (lf 16912449643) (lf 13356032135) (lf 13356032135)) (lf 35737416605737) (lf 1794139) (lf 3522871)) (node (lf 5704491029) (lf 1531963) (lf 128108608413863) (lf 3219847)) (node (lf 86321998758028) (lf 1859779) (lf 132507192058031) (lf 12215148598)) (node (lf 96218610196615) (lf 14966989007) (lf 140754468831420) (lf 117660629778496))) (node (node (lf 92368641532036) (lf 97318390276241) (lf 6510338135) (lf 3490121)) (node (lf 3691241495) (lf 103916399665309) (lf 8121032807) (lf 100065222246416)) (node (lf 8191210140077751713934) (lf 6912860231) (lf 141303419363537) (lf 983075)) (node (lf 15637749925) (lf 101553901350691461298487312) (lf 3227907) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 125358687682646) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 119311307415701) (lf 3522841)) (node (lf 113810124955783) (lf 12148170901) (lf 141302345441489) (lf 3277149)) (node (lf 153933104447496) (lf 4362592303) (lf 909419) (lf 117658213859356)) (node (lf 1859747) (lf 1679555) (lf 1024121) (lf 12080144436))) (node (node (node (lf 7231862348606289805445) (lf 15772450916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 135804250415255) (lf 3326251)) (node (lf 10403094675) (lf 16577454263) (lf 1062977070778040484) (lf 3457393)) (node (lf 1286173) (lf 1441187619047702576) (lf 139104127590605) (lf 123155906297886)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 16846119099) (lf 117659958689846))) (node (node (node (lf 73735) (lf 16912449656) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 16846151899) (lf 3440961)) (node (lf 99516339626131) (lf 12819341499) (lf 8781695141208057757862) (lf 3506557)) (node (lf 1302559) (lf 5704818693) (lf 1080995317913796782) (lf 1597603)) (node (lf 100617059360903) (lf 16040714439) (lf 25636356158) (lf 12885778496))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 6376054863) (lf 3244363)) (node (lf 5838921751) (lf 106115557138589) (lf 7584161893) (lf 117657408552976)) (node (lf 532511) (lf 98531217821735768159698950) (lf 9445818464107210014896) (lf 98967321215016)) (node (lf 1433773) (lf 132506252353741) (lf 3326211) (lf 16107044931))))) (node (node (node (node (node (lf 155655) (lf 16913031292) (lf 155655) (lf 155655)) (lf 1925295) (lf 1080978823360118928) (lf 3547567)) (node (lf 774704907479523460) (lf 8855301943827497320616) (lf 123710025162959) (lf 3359055)) (node (lf 118208171532435) (lf 103915996946589) (lf 66528037642281) (lf 9664659472)) (node (lf 794653) (lf 963883583311200390) (lf 2056439) (lf 116559507521576))) (node (node (node (lf 4630814725) (lf 14362280022) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 118761551593620) (lf 3227943)) (node (lf 1187857) (lf 846776247694688404) (lf 1153045214564909264) (lf 3514795)) (node (lf 120407194837147) (lf 4228243487) (lf 62129722662989) (lf 131951865233436)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 1024085) (lf 125356405981236))) (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 9076770979996205891734) (lf 3506485)) (node (lf 14161240211) (lf 12282405033) (lf 61029808136231) (lf 3408249)) (node (lf 6241361941) (lf 1153027620231151792) (lf 9298240007368015970476) (lf 10604183582)) (node (lf 56628003282983) (lf 5436465223) (lf 141304224768189) (lf 15772074038))) (node (node (lf 139273) (lf 106114751783081) (lf 53332555817045) (lf 3293509)) (node (lf 117110136348821) (lf 12550824091) (lf 62129454243941) (lf 3506559)) (node (lf 122606218076303) (lf 125907840311429) (lf 62129722499121) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 1712209) (lf 141304224555201) (lf 14227767363)))) (node (node (node (node (lf 1335429) (lf 126458065109076) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 14698602707) (lf 3490067)) (node (lf 87420906365063) (lf 12148170899) (lf 122609976598687) (lf 3408215)) (node (lf 118209782210711) (lf 7084401006900703232156) (lf 128108608659625) (lf 92369446043676)) (node (lf 794641) (lf 1477237857751449668) (lf 2056419) (lf 126455112319016))) (node (node (node (lf 13221568645) (lf 15033262176) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 188022797295638) (lf 3457321)) (node (lf 7674638247921714299016) (lf 170428463505430) (lf 59930162274341) (lf 3506535)) (node (lf 120409073901723) (lf 106115691372703) (lf 62129722466349) (lf 92369580261406)) (node (lf 88255274414894044026257412) (lf 7315529805) (lf 696373) (lf 131953475846196))) (node (node (node (lf 13355835527) (lf 16108052592) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14564376788) (lf 3424567)) (node (lf 3556941843) (lf 12215287976) (lf 13208364209916567142438) (lf 3506553)) (node (lf 103914386186381) (lf 1614019) (lf 7584210991) (lf 12080021539)) (node (lf 56628540203047) (lf 5302181903) (lf 1153060609606910140) (lf 12885450816))) (node (node (lf 92918464454789) (lf 132504104607919) (lf 105181121517887267174711324) (lf 3408201)) (node (lf 1237015) (lf 106115557187765) (lf 66528037642343) (lf 10939924496)) (node (lf 999903581552459926) (lf 1026937276495052932) (lf 13577312604388730732592) (lf 1925283)) (node (lf 10920940892388331929608) (lf 7584096337) (lf 141303352131776) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 14228062292) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 51132995510293) (lf 3408153)) (node (lf 113810124972175) (lf 6863008549520194945170) (lf 1585320401457348688) (lf 3539287)) (node (lf 188437) (lf 4362592315) (lf 131957033582760) (lf 10469531676)) (node (lf 1351843) (lf 1477237857751433224) (lf 1859763) (lf 138549740404776))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 122610110881943) (lf 3195179)) (node (lf 1204243) (lf 12282388631) (lf 128108474179749) (lf 3375473)) (node (lf 981886983952629915) (lf 864796144299327662) (lf 132507057823917) (lf 13087522846)) (node (lf 125905424130181) (lf 100344827939109294114897932) (lf 25233924200) (lf 12214362166))) (node (node (node (lf 7305658333200028598407) (lf 16913358972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672361) (lf 6376104027) (lf 3391803)) (node (lf 3556941829) (lf 4228358203) (lf 131407143297191) (lf 3375485)) (node (lf 103364630364308) (lf 1613893) (lf 132507191861423) (lf 12885426211)) (node (lf 127005338443943) (lf 16040730831) (lf 7449862207) (lf 123158187999296))) (node (node (lf 1155085) (lf 132503030833321) (lf 6510338127) (lf 3539273)) (node (lf 5838725143) (lf 139100906021045) (lf 66527500754985) (lf 105562780467216)) (node (lf 253981) (lf 6912925767) (lf 132507057856721) (lf 1335416)) (node (lf 15637749897) (lf 132506252353743) (lf 3252619) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 118761551708356) (lf 3277083)) (node (lf 113811198697607) (lf 12685058213) (lf 1153045214564909264) (lf 3211615)) (node (lf 1269787) (lf 4362592287) (lf 1941739) (lf 123155772080156)) (node (lf 1351717) (lf 1794253) (lf 991333) (lf 13087703092))) (node (node (node (lf 1105927) (lf 131956697071716) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 122609976533143) (lf 3178801)) (node (lf 12013707411) (lf 12282290327) (lf 1044961022799544484) (lf 3482023)) (node (lf 1946378261) (lf 12953575613) (lf 139104127590573) (lf 125354929586206)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 1135045110511911098) (lf 123157516910646))) (node (node (lf 2751537157) (lf 62125695639569) (lf 14967070875) (lf 3522881)) (node (lf 117108525670547) (lf 12685107355) (lf 9076843046387410583718) (lf 3359103)) (node (lf 4228112407) (lf 6778560517) (lf 1080995317913600174) (lf 14228414548)) (node (lf 127005875364007) (lf 13893165199) (lf 210014103650366) (lf 15772155968))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 6376054815) (lf 3260747)) (node (lf 47832446984211) (lf 139101174472885) (lf 8121032805) (lf 123154966773776)) (node (lf 794655) (lf 127008023109831) (lf 8892402629997261095088) (lf 100066832859176)) (node (lf 1417379) (lf 123709085556881) (lf 3350935) (lf 16107724912))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117661971955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 14430150867) (lf 3383707)) (node (lf 918828891648401540) (lf 8855234388183685070992) (lf 123710025162911) (lf 3211601)) (node (lf 118209782145171) (lf 139100905971885) (lf 7584161833) (lf 138548129792016)) (node (lf 6509797393) (lf 1035941177349128326) (lf 2023651) (lf 117659019165736))) (node (node (node (lf 9463472261) (lf 138552827412566) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 1761367) (lf 3309863)) (node (lf 82209907429028706310520840) (lf 1499191) (lf 140752589619408) (lf 3359079)) (node (lf 102814874558611) (lf 106115691405495) (lf 62129722662957) (lf 10469965852)) (node (lf 55528894308389) (lf 1679437) (lf 1024053) (lf 126455917625396))) (node (node (node (lf 13355786375) (lf 15436021862) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 9076798002144061472918) (lf 3522869)) (node (lf 7748434236364146507923) (lf 12953510057) (lf 1612349146718330950) (lf 3424633)) (node (lf 6241624093) (lf 1597507) (lf 1957999) (lf 138549069316126)) (node (lf 30239321546759) (lf 6376005711) (lf 139105067180221) (lf 131953610063926))) (node (node (lf 2751602697) (lf 97318524493969) (lf 53332555767885) (lf 3342661)) (node (lf 117110136283269) (lf 16845856923) (lf 66527500755045) (lf 3539327)) (node (lf 122608365592731) (lf 125908377182341) (lf 13577312605488510992464) (lf 15435874339)) (node (lf 1384489) (lf 6510223439) (lf 141303419248833) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 14227955796) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 14430134419) (lf 3277077)) (node (lf 96216999387271) (lf 12550856883) (lf 1008928926708973774) (lf 3424599)) (node (lf 118209782145159) (lf 9298023808194401632412) (lf 132506789404841) (lf 98966515908636)) (node (lf 794689) (lf 1477224662940811272) (lf 2056403) (lf 11275165736))) (node (node (node (lf 10000375941) (lf 15772418144) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 188022327394326) (lf 3506473)) (node (lf 936845489248256140) (lf 170427993604118) (lf 130307497681093) (lf 3309933)) (node (lf 120409073868947) (lf 106115691307167) (lf 110016824868412175078228012) (lf 98966650126366)) (node (lf 95119098552453) (lf 6241755205) (lf 16577781975) (lf 12080578612))) (node (node (node (lf 11208417415) (lf 983147) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 15034163414) (lf 3473719)) (node (lf 1946329093) (lf 12886393000) (lf 131407277777095) (lf 3539321)) (node (lf 103914386137229) (lf 1630403) (lf 110620845065368920025317422) (lf 12080930868)) (node (lf 88859811084653856798556166) (lf 100949364644900102929432590) (lf 140754468946108) (lf 13087801408))) (node (node (lf 92368171745412) (lf 132503030849681) (lf 1826911) (lf 3424585)) (node (lf 3691175955) (lf 106115557187741) (lf 7584161895) (lf 92368640737296)) (node (lf 999903581552459918) (lf 1630279) (lf 141303419363565) (lf 16107044899)) (node (lf 10920940892388331913224) (lf 6510223377) (lf 3162371) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 138552693194836) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 1531274456545656852) (lf 3473689)) (node (lf 113811198713999) (lf 1482805) (lf 141302345490649) (lf 3440987)) (node (lf 188425) (lf 35738356211743) (lf 131957033566376) (lf 13087506460)) (node (lf 1368227) (lf 12175328519692063703106) (lf 1728691) (lf 100067638165556))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 135804250415303) (lf 3244331)) (node (lf 1234000593027235859) (lf 12819292327) (lf 130307497435301) (lf 3408241)) (node (lf 981886983818403986) (lf 1581121) (lf 139104396091597) (lf 116558836432926)) (node (lf 125906229502117) (lf 14027432133) (lf 16980599003) (lf 13087719478))) (node (node (node (lf 1122313) (lf 16107110512) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 1558297154291458074) (lf 3350935)) (node (lf 5704687637) (lf 4094124059) (lf 9076870068535266394310) (lf 3391869)) (node (lf 103364630364300) (lf 5704884293) (lf 131407143362735) (lf 12886237248)) (node (lf 127005875314855) (lf 14027448463) (lf 25636487262) (lf 125357211287616))) (node (node (lf 86321394720901) (lf 106114751766673) (lf 6510338079) (lf 3162443)) (node (lf 3691175943) (lf 139100906021021) (lf 7047274537) (lf 13087408144)) (node (lf 6509813789) (lf 5839052807) (lf 132507057660081) (lf 16912449571)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 3260675) (lf 15436636262)))) (node (node (node (node (lf 1409359877) (lf 14362173526) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 118761551708308) (lf 3178789)) (node (lf 113811198828687) (lf 12685058197) (lf 123709958062288) (lf 3318163)) (node (lf 10404369013426501156891) (lf 4228341815) (lf 1958123) (lf 125354795368476)) (node (lf 29140078370853) (lf 1695939) (lf 991317) (lf 116560312827956))) (node (node (node (lf 2617434119) (lf 15301804132) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 9076798002144061571270) (lf 3211569)) (node (lf 10403111059) (lf 16577388695) (lf 1062975421309026468) (lf 3506545)) (node (lf 4093878299) (lf 12953575601) (lf 130307497500845) (lf 126454441230366)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 2072701) (lf 125356540198966))) (node (node (lf 73733) (lf 62126769446929) (lf 14698569883) (lf 3547567)) (node (lf 117110136283283) (lf 16845873339) (lf 9076870068535266164902) (lf 3383707)) (node (lf 87421577519247) (lf 97926681115943859833552900) (lf 1076488969238724782) (lf 14362632278)) (node (lf 127005338427527) (lf 16040845519) (lf 210014103650366) (lf 131954281152576))) (node (node (lf 112711552868493) (lf 132504104607913) (lf 105784551419033653416149022) (lf 3293515)) (node (lf 47832447049751) (lf 106115557073053) (lf 66527500738601) (lf 125353990062096)) (node (lf 6509813777) (lf 118211393151111) (lf 9445818464107209818288) (lf 105564391079976)) (node (lf 1532077) (lf 132505178579089) (lf 3449251) (lf 983107))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x176a42ec3750855 0x1441f1485f8646 0x8f409c848902e2 0x21a430c2030472) (w 0x1b7c3454863877e 0x180435584ca90cb 0x1b7c32446018d22 0x21a6156861310cf)) (q (w 0x1b5a435c47710bd 0x70c15546d78db2 0x18dc0d581f90642 0x17cc2f885f50c3e) (w 0x2820d5c0070bde 0x165426c461f8492 0x15242ec486d8b16 0x14c401b836a90df))) (q (q (w 0x16dc2e5841d083e 0xb7409c48718812 0x176a439c15302b2 0x21d634785ff0dc2) (w 0x21de24484830749 0x1b7243cc58f083d 0x36c0a8487b8dbe 0x21d421641518242)) (q (w 0x21fe07f847d10fb 0x11062208589088d 0x4da223c6d70d6d 0x1e9235bc291051e) (w 0x1b5e3d687b10a62 0x2206194832f0411 0x220e36e86df0d85 0x1824442c6d30cf1)))) (q (q (q (w 0xc000808b072e 0x181c36e85da8003 0x22e276856a8007 0x1aa42ff86e10bbd) (w 0x17fe36c86888bbf 0x1b92304c6a50d45 0xc642ed46038c06 0x1b760ec80548d47)) (q (w 0x822443c5b905d1 0x14c42e9427184e2 0x18e434f867e9113 0x10aa445c1f9072e) (w 0xbf42e743cd879a 0x7e42fe863a911b 0x223e203841e8c77 0x173a448c36f0855))) (q (q (w 0x16e410448938612 0x225e10a8208912b 0x6a321c6d90c85 0x174a400c7751002) (w 0x48400d48998a6e 0x1b1e36486c69137 0x1b7c353489d8cb6 0x227e2db84628d4f)) (q (w 0x10b231cc63903f1 0x6a345c6070d16 0x1092395c72b0e6a 0xc641554735806a) (w 0x228e30386491143 0x5a41ec845d091d 0x16ec2cc48a582e2 0x1a3e364868e914f))))) (q (q (q (q (w 0x22ae21588a98dc2 0x1932456c6c90cdd 0x22be370864d8d92 0x17ca458c5db0556) (w 0x22ce00386370d82 0x12e425e82210a89 0x22de1838208916b 0x1ae4315c6c90c55)) (q (w 0x22de17a88b69173 0x1a2634486d90cd9 0x12ea45dc12508c5 0xc2c10448bd8a76) (w 0xb8419a48bf85ee 0x17ea460c17102d6 0xa3406345fb8bfa 0x230e14785988bfb))) (q (q (w 0x1944462c6a50d25 0x232618985da918f 0x22c2465c5b70b31 0xaba458c4770646) (w 0x1a9433948cd918e 0x186e302861a919f 0x17ce2fa85f3000d 0x8fe11f82370689)) (q (w 0x5b22fac5010721 0x103445348d18246 0x17d603485f4914f 0x194a318c6050c61) (w 0x75410446538c0a 0x235618985d891a7 0x235e1f685070725 0x48c0ab48d980d2)))) (q (q (q (w 0x1816302864691b7 0xe32323c8b303f1 0x18dc0fc48b387da 0x237603483908c6f) (w 0x82233dc67b072d 0xbcc10442ed85da 0x1af435d48df860a 0x23862c882a48d77)) (q (w 0xe32471c3091126 0xac03748e5919e 0x19c635e86708057 0x1c4a473c07b0451) (w 0x1bba474c18f030a 0x12ea475c06900ca 0x3cc15848ed8a7a 0x17c42f7800691df))) (q (q (w 0x17c60be87468bdf 0x10ba478c32311dd 0x1af431648f3919a 0x175a47ac6170c5b) (w 0x10c2301c6930c06 0x4941d2469381da 0x147429085ca91ef 0xe161a7838491f3)) (q (w 0x12f247dc5ab0e79 0xb7c18748fd86ce 0x168c40548ff844a 0x181c32482ae9203) (w 0x240e09081548c0f 0x2ba482c0530709 0x1dc44d490780f6 0x226e20d815902aa)))))) (q (q (q (q (q (w 0x1092484c27b015d 0x3b40b8490b86ce 0x243e2398786921b 0x244620582910b31) (w 0x244e06e8121018d 0x1c3a48ac40b0522 0x16ac4054917830a 0x192436f86289233)) (q (w 0x246e205841e8c93 0x55248ec32310fd 0x2ec0b5491f824a 0x248e20384429243) (w 0xb9617382e50b31 0xb9e1cb88850d39 0x10ba34ec2410141 0xbe4176488581da))) (q (q (w 0x5b41ee88f685db 0xbe61a7887702e2 0x21de25e83bd0975 0x7b247bc3550849) (w 0x101c21049259172 0x11f418e85da924f 0x24ae03481ec9253 0x11f4218492d8a0e)) (q (w 0xfc41c9492f86ea 0x24ce04980b09263 0x1b8249ac5490bad 0x1ec0ac49378d92) (w 0x1a2634483949273 0x249a49dc485087d 0x120421f493d8896 0x103c222493f881a)))) (q (q (q (w 0x20024a0c5b3020e 0x21541764943820e 0xbfc104494585fa 0xf6c2ae42ef85de) (w 0x252610f8158928f 0x1ae24a5c4a909b1 0x1ad42b546c98d92 0x253e2a484c6929b)) (q (w 0x13224a8c5490ad1 0x24dc35445df8bbe 0x1aae35e86aa8d53 0x129235ec4870949) (w 0x128249bc3f5090a 0x1b2433749538902 0xfc41ca856d0cdf 0x24c12546c980ce))) (q (q (w 0x255e43286c292ab 0x48c1744959885a 0x22a6454842c92b7 0x552491c44b1245) (w 0x167c40b495d8246 0x208a4b0c59b12bf 0x8e444b496386ea 0x259602384dc912f)) (q (w 0x19ce35286730725 0xe524b3c3550729 0xee4253496987e2 0x17ee2fd800692d7) (w 0x13724b6c5a51029 0x25be254850b0b5e 0xe524b8c21b097d 0x13fc41e497380ce))))) (q (q (q (q (w 0x24743a249758a0a 0x25e6049817092ef 0x15242b5866f0725 0x964381466f87e2) (w 0xb7c2cc497b84b6 0x197632f865c92fb 0x24a232fc3750995 0x174a454c47d1152)) (q (w 0x974409497f8442 0x12c05449818df2 0xbc41044983808a 0x80c18849858602) (w 0x12a426b431183f6 0x1bd412e87de930f 0x262e2c684be9313 0x11f42ed498d8b96))) (q (q (w 0xc410f81bc931f 0x187e1f0861e837b 0x1a72431c03310c5 0x6540de469d8096) (w 0xa560cc8294837b 0x157a2dec5210b79 0x147c2ac455f8a3e 0x156e28f855a8ab3)) (q (w 0x10421c3c34f070d 0xd341b4441186a2 0xdae1a6836a86d3 0x78a1b6c34d06d9) (w 0x65c0f241e3832e 0x157628f855c83cb 0x15122a1c51d0a85 0x6540dd45458a3a)))) (q (q (q (w 0x6fe0ca81be8377 0x225a47fc5c711fd 0x147c4a34897832a 0x14be28c852e928f) (w 0x73a0e8c19303a1 0xd241af41cf8326 0xdee1a5837a86bf 0x6b22a7c51b0a9d)) (q (w 0x13a432f41ad8322 0x24be07a892e8cbf 0xf32438c3a310e1 0x97436443cd88f6) (w 0x218611d88608d93 0x19ba44dc34d1135 0x6440d5466f89de 0x17e62fc80068357))) (q (q (w 0x2da003c5f7000d 0x18cc0fc40b78c1a 0x7e631a81f88bef 0xe5a16cc65505b1) (w 0x19e41cb460d8cee 0x18d633e83968c67 0xe5a32ac67f072d 0x1a0c1da43978d02)) (q (w 0xf3e34283ce876b 0xf3a22bc69708ad 0x1b6416c43cf8dbe 0x182e352860a85b3) (w 0x2da30cc6a50c31 0x1a941da40b78d4a 0x188e3688622876b 0x17da33bc6d10d61))))))) (q (q (q (q (q (q (w 0x1b4430645f78da2 0x7e636981f88c1b 0x1892319c6d30c65 0x1b0433146258d82) (w 0x19a636086688cc7 0x18d2003c6b3000d 0x1a7c33246358d66 0x17e634f85f88ccb)) (q (w 0x184232ac69f0ca9 0xe7c00d46118cae 0xd461a8801a873f 0x6a1a6c34d0035) (w 0xd1c00d46578ff2 0xd3e1a7801a868f 0x6a1a9c3530035 0xe8c00d439b8736))) (q (q (w 0x19e63c1801a8747 0x6a33ec7f30035 0x1f3c00d467f8fce 0x1a0e402801a8d03) (w 0x6a342c7fd0035 0x1edc00d46978fd6 0x1a963fb801a8d3f 0x6a358c7ef0035)) (q (w 0x1bdc00d46b38f3a 0x6e38b801a8d83 0xe9200cc0190749 0x3c1d246d18eb6) (w 0x5600a83a4801f 0x195a1d2c76d0da1 0x1d641a346578ed6 0xd4e0cd8352868f)))) (q (q (q (w 0x19f233cc74b0cf1 0x1d7433f467d8eca 0x1a063ab86808cff 0x1a12341c7790d05) (w 0x1d7c34b46858ee2 0x1a7e3a9869e8d2f 0x1ac2352c7690d49 0x1d3c35946b18ec2)) (q (w 0x1b0637686c08d67 0x21c200dc70b0035 0x141c36446d1873a 0x1b4e00888608d93) (w 0x3c00a80191001 0x16c426e46d990a2 0xab2376c1d70dbf 0x1c5e37386f78ca6))) (q (q (w 0x160c2dc82750619 0x144429885d30b96 0x150c11285ce8eb3 0x167c2ce880a8eb7) (w 0x1db61ba87a68ed7 0x21023adc75b0b95 0x1e762cd87838b3a 0x16743dbc5a10f49)) (q (w 0x1f9e27e87a48f9f 0x17623f5c8b90ad9 0x1fbe2c684e10a8e 0x5623f9c36f11b1) (w 0xfb41ca47f7837a 0x173c10d88948ff3 0x72c32347fd8ba6 0xcdc2f64647838a))))) (q (q (q (q (w 0x9dc1358208900b 0x21c607785f290c3 0x19fa44ac1c90991 0x16442e848b981b6) (w 0x1f415285431323 0x264e0ac81bd00f6 0x256a4cac58f0889 0xd1443085b90516)) (q (w 0x26663b58814932f 0x266e28c851b0ad1 0x16dc245840d1175 0x103c08280c6933b) (w 0x267e06d8121051a 0x1dac4d0c5a9107d 0x214443087049347 0x1d4c43049a58eea))) (q (q (w 0x26623e2c6f30f8a 0x1abc29749a39346 0x3bc156452f8caa 0x269e16187c88d5f) (w 0xa924d4c62d0d95 0x16e42e749ab833a 0x26be04a80ae935b 0x218a4d8c08d02e1)) (q (w 0x5642118993044e 0xa924d9c0e50ba2 0x26d60728159037a 0x1bfc38f80e51325) (w 0x15840c2818d0b3a 0x16444d9499383ce 0x1c30749b3936a 0x183e064841e800f)))) (q (q (q (w 0x1efa4dac3bf0111 0x264c4d149b78b3a 0x26e62ce87d69327 0x17724ddc1c90995) (w 0x1fc24dec32308ee 0x167440d49bf8b3a 0x6144d987269383 0x26ce0f38561080e)) (q (w 0x1b624e1c0e5083d 0x20924e2c48d0916 0x264e4c989a31366 0x3c00a80190d01) (w 0x12b6256856c9347 0x264c17e830911d1 0x26ce0e382ae9327 0x2a24d8c10b1361))) (q (q (w 0x21c24e3c08d00f6 0x36408d487181ee 0xd5406484229393 0x3cc19182ac9397) (w 0x273e1898344939b 0x108c1df803306d5 0x1e724e8c0e502b2 0x168c41f49d39326)) (q (w 0x264c4e9885b13ab 0x41408588009327 0x250e087894293a7 0x275e11782310bb1) (w 0x8be11782310bb9 0x17761528289059d 0x98e13185f70c79 0x25524ecc31f0555)))))) (q (q (q (q (q (w 0xd242fa49558666 0x90c45b49db8696 0x36228fc1970a3e 0xbec3944007800e) (w 0x186c36740d985fa 0x277e03481ea93bb 0x1f1a4f0c8b70549 0x278e3e587b30bc6)) (q (w 0x200c3fd85e30f99 0x279e29c888093cb 0xa944f4c5910b9d 0x175a4f6c2fd13d7) (w 0xc542ed49ef8a36 0x27764ee85b493e3 0xe4a4f9c4070845 0xe41a649f580d2))) (q (q (w 0x27e61f7839493ef 0x265a4fdc1dd0581 0x279e2f185d313ce 0x3c00c80150cf9) (w 0x27fe1aa89f293fb 0x28060d4805d03dd 0x280e31686cb0b69 0x7ba502c0e70d05)) (q (w 0x233c3664a0791ea 0xbf43bc89449413 0x282e0f082c0928b 0x283620380e50845) (w 0x27da507c7f70bb9 0x43416049f7832a 0x268e3ee89a29423 0x284e04a83f9015d)))) (q (q (q (w 0x28562ce818f0fad 0x1d942cd89e71081 0x63437f82fb1076 0x61438f817d0e7a) (w 0x264c2ce8a15107a 0x39418485dc8dff 0x154c0ee84d88e7b 0x3c00a86969327)) (q (w 0x110a410c8210032 0x107a4a1c5b31286 0x16a440a49e781be 0x285e2dc85d0942b) (w 0x196450cc8670559 0x28762db85ce9437 0xd1250fc1c903d5 0x168c42d4a218506))) (q (q (w 0x28962a385d69447 0x137426b82430411 0x173c29c858d0b72 0x22bc4354a278ba6) (w 0xbec20389d09453 0x28b644c86d89457 0x1f8441f8a2b1429 0x20940c2818f0e4e)) (q (w 0x16e42e646ff8dfe 0x28be23b87469457 0xe42518c55309bd 0x544fb4a3386aa) (w 0x28de007836a946b 0x219c51cc3190559 0x11d4238867a9477 0x28fe32982aa947b))))) (q (q (q (q (w 0x9e613c826d0411 0x1372520c36f0891 0x6a521c4490b26 0x1c22522c0e501ce) (w 0x291e0728a450216 0x1a12524c26f015d 0x292e4268019002a 0xd3a526c6531399)) (q (w 0x37c5224a4f81be 0x135c12181e2948b 0x103c1a84a5189ba 0x295603e815894a7) (w 0x9bc52bc093015d 0x296e04680a894b3 0x29760de85970549 0x27e252fc3d50ab9))) (q (q (w 0x39415249f980ca 0x3cc18b82ac94c3 0x298e1de836a862f 0xf261e483c5098d) (w 0x2ba532c36f0719 0xe1a533c0b1004e 0xe12267c4cf07b6 0x10f602883d9087a)) (q (w 0x1042534c0bf0271 0x9c04440c18182 0x282013c0af0162 0x120c0b6816b048a) (w 0x17842e540a18742 0x29b629885ca94d7 0xe124c7c98f0e59 0xdd43374a6f87a2)))) (q (q (q (w 0x259602289648cdf 0x13e63c584f90f21 0x1742538c4f30f19 0x10242114a738a7a) (w 0x29de2d0877a94eb 0x29e629a81b70975 0x12ea53dc5030f21 0x12a425c4a7d8952)) (q (w 0x40c084867894ff 0x2a0e20384449503 0x2a1607380df0cf1 0x10b2543c6a90991) (w 0xf341e74a8981f6 0xf36432854b06e2 0x223a1e7c0650cdd 0x1944b44a8b8896))) (q (q (w 0x2a3e432842e951b 0x1762548c66b0725 0x43c54146a98d52 0x5860b081529507) (w 0x1662549c0fb085d 0xdc20f4a958952 0xc6443a4a97883a 0x1bdc34a487588e6)) (q (w 0xc6407d8a930def 0x9240b84a998696 0x2a762cf87e49537 0x1e6a54fc59b1005) (w 0x140c4594aa18b42 0x1b3446783490696 0x2a8e28185b49167 0x255c2da48b39166)))))))) (q (q (q (q (q (q (q (w 0x2a9628189579526 0x1784553c4010945 0x22ce45987fa9553 0xe42555c09f02e1) (w 0x14241c84aad9412 0x1112557c3490696 0x8840dd4ab18b5e 0x2ad618185d29567)) (q (w 0x173a4ddc34b1375 0x28242da4ab78606 0x1a42848aaf1413 0x2aee25b84229573) (w 0x12245554abd8ba6 0x1b0c4328a929557 0x2a92560c7e9157f 0x112c54e4aa58696))) (q (q (w 0x2b162038a969587 0x562563c53b0ba1 0xf642224ac98066 0x13dc4dd4acb8886) (w 0x2b3618c886e9377 0x2b3e21f80510885 0x2b46085837f0881 0x1122569c3df0ab9)) (q (w 0x14c425d4ad58216 0x2b661b484bc95af 0xdaa56dc04f0889 0x112256ec5310a6e) (w 0x118409b4adf86fe 0x1b0c2da4ae18b72 0x2b9616e85ce95c7 0x26fa552caa50ff5)))) (q (q (q (w 0x2b940984ae79112 0x2b0e56187e895cb 0x2ba62c2858f159d 0x5524b5c96b0ba5) (w 0x2a645614aeb85f6 0x22245524a998f6a 0x179422582fd0fd2 0x200c3f887e50f36)) (q (w 0x166c2ce859f0b42 0x1fa63da8a990f9a 0x6cc25d8531153d 0x2a7a54ccab90f02) (w 0x1f9420e84af14d6 0x2a642c685930b3e 0x1a455744af8fd2 0x1e044dd86ad119e))) (q (q (w 0x12bc28585110fea 0x28aa257c9bf0f6a 0x89c2a247f58a62 0x26fe25484bc9377) (w 0x227a515c489093d 0x2b042da4a998902 0x167c3f2841f080e 0x1fec28187e90696)) (q (w 0x22321a5c7b5095e 0xb243e644af8bca 0x1c5455c87810306 0xd2e1a58a9d01ca) (w 0x2a8238ac3190675 0x2b3c1a7434b8696 0x10742c785ca8f6b 0x1fee1db83b90fd3))))) (q (q (q (q (w 0x253a54ec0fb1471 0x276c3c044e589ca 0x8942a247f18fe2 0x196e456865a929f) (w 0x15aa1a5c34b0ffd 0xc642ec49db84b6 0x2a9607682ac953f 0x2abe1ff807d0165)) (q (w 0x1e02560c3091111 0x2b9c3ff47819572 0x2b0c17e8aa09587 0x15843ff880313ca) (w 0x63c3ff859b0f9a 0x1fb4459834b0fda 0x15ea1a5c7ff0696 0x103422147cd8aaa))) (q (q (w 0x12f455984b88fdb 0xf9425148b38b26 0x178444449e588de 0x2ace2d982c09543) (w 0x1e02442c8651109 0xd2c2d0879b058a 0x3c00c867e8f03 0x294a408c811002a)) (q (w 0x16bc22084430706 0xe0c04686dc94a7 0x2b0e03e81528dbb 0x9c2573c23d0ab9) (w 0x9a42bd427184ca 0x2bb62e988bf0aa6 0x222a461c5b11185 0x6ea577c31f0642)))) (q (q (q (w 0x12e410e8af18072 0x2bd6184871295e7 0xe4a57bc4a90dd9 0x178c2e94af9822e) (w 0x22fc50b4afb8606 0x89c0574a178412 0x37c2fe4afd8436 0x2e44904aff8816)) (q (w 0x2a662068a989243 0xcc445b8a730411 0xb8409b4a738666 0x13cc28188449603) (w 0x2c1607d82ac9607 0xb6c1044b0790ce 0x2c262e785cb044a 0x292e426800f1495))) (q (q (w 0x1b40d7827303ed 0x14fe29f84be835f 0x10b257bc50d15ed 0x1b9c4374b0b88e6) (w 0x21ec4944b0d8ca6 0x6440c989de961f 0x277e2cd87728323 0x10b2454c0f51151)) (q (w 0x7744a54b1188de 0x64650181909297 0xb14589c5090e91 0x11cc2eb4b158ee6) (w 0x1d240c88772962f 0x29f258acb15058a 0x1d8c3b381b30a62 0x1d8e27184fd09e6)))))) (q (q (q (q (q (w 0x13220c9c1931141 0x1dba3b3c64f0d56 0x2b8a3b1c5030ec6 0x1d8c589476f90ce) (w 0x219c36185b50ec7 0x64e58a87510326 0x1d540c882c90e91 0x6463b987630326)) (q (w 0x23b20c9c8cd0859 0x1ac36e4749836e 0x21bc2a48a868dbb 0x1d5645785d88ea3) (w 0xef41b447638632 0x23364d481ea915f 0x1dda4d4c1d51461 0xe120c8c19113be))) (q (q (w 0x277e26c877787b6 0x16843b94a318dda 0xf0411385428ee7 0x2c4e2398494950f) (w 0x24ca58ac58f0845 0xf4c253493384ce 0x252e2d8894a9633 0x2b4a58dc28f12b5)) (q (w 0x135a569c4d703aa 0x160a58ec37d0aae 0x1d3258fc53707f6 0x26ea0c8c1910ee6) (w 0x139c265474d8782 0x1dce2d98a828997 0x26a236ec10b0db9 0x2e452349a98a1e)))) (q (q (q (w 0x1b4e1d086d29377 0x1fba297c5190a5d 0x11ec1e647ef8b0a 0x291e2878aec879b) (w 0x1c6038800900e5 0x1ce26d858709bd 0xf3226dc40b13cd 0xc0c4cb43cd87d2)) (q (w 0x13d427f883689bf 0x27ac2c78aba932f 0xc244f3c5cf0ba6 0x6451a4a8381ca) (w 0x108c01c8a62946b 0x224c4f585d30b1e 0x29c201cc0e50612 0x2a1c0ac4a718a12))) (q (q (w 0x224a590c5d315db 0xef42e94b238b6e 0x2c9e0c287d4964b 0x2ca61ba80f1085d) (w 0x1322595c44d0941 0xdd426342318462 0x2cbe07d811a965b 0x174a41dc83b13f9)) (q (w 0x10b24fec539060e 0xdd42174b3181e2 0x293e0738a4e9667 0x20fa59ac79d10b5) (w 0x2cde59a85a30f3a 0x20f259cc59b10a1 0x200259dc50309fa 0x10b259ec67d0b3a))))) (q (q (q (q (w 0x3fe07f8b3f88fa 0x20cc5a0c59d1051 0x2d162cd88349687 0x61e37581870e11) (w 0x61c0bb817f0dd1 0x5fe58c84a082ef 0xcea0c3c44b0839 0x110250dc3191436)) (q (w 0x175a58cc043008e 0x3d459f4b4788f2 0xff41fb800e967f 0x1d6c29e85ca9693) (w 0x2d362c984229697 0x17ba323c1910c8d 0x6442fd45ef8322 0x17ce0c885f28bf7))) (q (q (w 0x18e22fcc1910bf1 0x64431d46398322 0x18de0c886368c77 0x7e22fbc1910bed) (w 0x64444541f98322 0x98e0c882629117 0x21c2003c191000d 0x64457748718322)) (q (w 0x17e431381ce8323 0x2bbe31a869a839f 0x12a40eb850d09b1 0x2d461f6856a969f) (w 0x6400780150d61 0x17ec1cb4b53905e 0x16cc083844296ab 0x16442e54b57881e)))) (q (q (q (w 0x89c112815896b3 0x234e0cb88d296b7 0x2d76062845f026d 0x11a6306869908d1) (w 0x1a66112821b0689 0xc360fd82030619 0x7645afc38309b9 0xd5c5aa4b618b5e)) (q (w 0x16342ca82e896c7 0x2d9e2d0885096cb 0x13825b4c59b10a9 0x16c45a74b6b8382) (w 0x2dbe023838496db 0x1eaa56ac38315a9 0x7244774b718b42 0x1eac17e85cc91df))) (q (q (w 0x14842cd85a110aa 0x178c5b445cd8a3a 0x2dd630d811a96e7 0x7b2295c52b1115) (w 0x1b1c2da4b778392 0xdd41c64b798d72 0xb041b7869296f7 0xda2349c5b109c2)) (q (w 0x7043034b7d806e 0x12ec57884b88c0f 0xdc05d834e96ff 0x2e0e0c7882e9703) (w 0x61a51fca3f0d9d 0x219442e4187880e 0x194c0e488a0970b 0x6940f748a18d9e))))))) (q (q (q (q (q (q (w 0x2e2603481ee970f 0x2b6a5c5c8a10b69 0x2be4218405380a6 0x2b6e1f6837509de) (w 0x107257cc19d0531 0xdd42724b8d86d6 0x19ce33986ac971f 0x2c5c370868f10b9)) (q (w 0xfb45894b1788e6 0x149c292888a9627 0x3ec38b86a29723 0x22ac49a4b938632) (w 0x1341c348ab86ea 0x2e5e01a81ba972b 0x2e6642885cd0fb9 0x21444268b730fb9))) (q (q (w 0x199c1af4b739732 0x112c24f4b998bf6 0x94c0f74b9b890e 0x40c48942538346) (w 0x132a489c40b0522 0x2e0a1bcc1cb06f2 0x21545b9884d0bc2 0x2ce442a88f91672)) (q (w 0x17441848b708997 0x2136428851d0a42 0x1c8a59cc3150bb1 0x21445b48183109a) (w 0x21442f285cc8e47 0xf1c2a5856a8b9b 0x21360348394878f 0x1c8c3ee85cd16d1)))) (q (q (q (w 0x17ca2e6c82f10a2 0x1eaa391c637038e 0x17442f6894516ce 0x1474102852111f2) (w 0x215426584910ac2 0x816428859b0b9a 0x132e07880f90bf5 0x1b0a28ec54d0c6d)) (q (w 0x21ec49a40038006 0xe00185b48a43 0x17ca2e6c8651511 0xeac2b647ab86ee) (w 0xc6c18a86388fbb 0x18e63538ae2862b 0x242a417c5e51569 0x704158485181c6))) (q (q (w 0x23e61f6849490ab 0x242e36188651615 0x16602c80f90235 0x27c207cc5e11125) (w 0x238a4f8c39708f2 0x1a6c23548e38bc2 0xc24507446b8c6a 0x2bd617e8af48d37)) (q (w 0x7ac0f7822d03a1 0x18e03181ee845b 0x212a560c5e11581 0x96c0f64b678ace) (w 0x2dc6091816896d3 0x13162ec84c50561 0x16143fe823f0581 0x8142f285cf068a))))) (q (q (q (q (w 0x2e0e12d899a96e7 0x7ba5cec1e109b9 0x7ba00fc01f0046 0x27a45b94023841e) (w 0x2dce18f85da93d3 0x1525cfc53d097d 0xb542ed4ba1811a 0x1c4418187b285ab)) (q (w 0x95412786369747 0x2e9e1818344974b 0x1e643ab89e10fc5 0x2be44c649e1840a) (w 0x2be6298888905d6 0x2ea62f085e30fa9 0x115423583b30fb9 0x3f405b43c7878e))) (q (q (w 0x13360e484cc88d7 0x1f763ea82c30f45 0x17843d64bab8f7a 0x19943104bad8f46) (w 0x19962c684b88c43 0xab25d7c50b0971 0x12a45d74bb181fa 0x1e9c36b87ad175f)) (q (w 0x8141044bb38f4a 0x220610288808413 0x237a45fc205117d 0x81445a48df840a) (w 0xbb610282ec916b 0xbe2177c20505dd 0x81444b42f9840a 0x26161028984912f)))) (q (q (q (w 0x3a45bc205116d 0x81426f400f840a 0x1ff610287fc89bf 0x52430c20510c1) (w 0x81400c4015840a 0x289e1028a268033 0x9e251bc205146d 0x8145394279840a)) (q (w 0x2c261028b0894e7 0x291a138c20504e1 0x81450b4a47840a 0x2d261028b48942f) (w 0x234a51ac2051469 0x3c3594205840a 0x2ed612d856c91a7 0x2ede00780190d3d))) (q (q (w 0x1a0a5dcc55312a9 0x543524bbb8032 0x234a5dec00f0032 0x12ea469c019002a) (w 0x19e25dfc1b10a6a 0x159a5e0c00f0032 0x1dc01d4bc38762 0x2f1e28689be978b)) (q (w 0x2eee00780151775 0x2a25e4c1b3178d 0x9d41044bcb8126 0x48c104427584d2) (w 0x5640aa807b179b 0xcc41044bcf917e 0x26402a4bd18666 0x2d6c2e841d383a6)))))) (q (q (q (q (q (w 0x2f5610e85d297a7 0xe525ebc8b70b9d 0x143426b4bd987ca 0xfdc1fe8bba97b7) (w 0x2f0600a8bc097bb 0x8225dbc015176d 0x25741044327864e 0x2e43594bdf917e)) (q (w 0x2f8e16187bc97c3 0x2f9608481030d01 0xc9a5f3c2c30e21 0x14442bd43278656) (w 0x2fa63d687a50dae 0x17621adc35b16c5 0x6cc4df4b638a9a 0x2bdc4a38b4e937f))) (q (q (w 0x12244694b4f8b62 0x15c40394beb8906 0x17841fa84a297db 0x2f44468820897df) (w 0x179c2f087e291a3 0x2f4445f8bd297e3 0x16342ca82c10666 0x251c1998a9a97a7)) (q (w 0x199254dc6ed09b2 0x199653685110a62 0x20025f9c2790689 0x13725fac1090206) (w 0x251c26c49df93be 0x2fe6069872697ef 0x2cb2372c6e51269 0x177a5fdc6910d56)))) (q (q (q (w 0x6c447645df8a92 0x167c16287ae97fb 0x30062a984d897ff 0x300e1fb83fd0db1) (w 0x129a300c6011525 0x12245164c058802 0x122436c4a2d8b6e 0x17845168b2a980f)) (q (w 0x2fba516c30901f2 0xee42514c098912 0x30362aa857e9817 0x21d623988750859) (w 0x6343824c0f81f6 0x271e03589c69823 0x304e1e683711521 0x12ea60ac5e114d9))) (q (q (w 0x82260bc5310a22 0x8e40b84c198a7a 0x12f445784ba9837 0x307e2a384d8983b) (w 0x152458b4c218bb2 0x17c2a681ce962f 0x2dd434a454d8bb2 0x12ec01b88ae96eb)) (q (w 0x9cc4e348af897a 0x14ae294852a938f 0xf3a0dfc009037d 0xc0c3cc4c23849a) (w 0x167c4d04c258e1e 0x211c2a38bda984f 0x2f6e599856706de 0x1aec46283e5071a))))) (q (q (q (q (w 0x1944291849f0ce2 0xab42e8846f0c9e 0x162c2c8859510fa 0x238c1848857054a) (w 0x3ec0648bf9082a 0x109c22681b30b3e 0x2b241b44c298826 0x26fc1fe8309115e)) (q (w 0x127c393850d0952 0x1940c188470e0a 0x1864462811b1666 0x3ec23782ad0ca2) (w 0x1134419885b0366 0x21f44dfc413084e 0x20cc42d80fb1852 0x2f6c5494c298b3e))) (q (q (w 0x127c35d88c507ca 0x11bc32786510a46 0x165443e82ad0ba2 0x215c152858b0b22) (w 0x3245fc88e30612 0x11340d9859f01f6 0x2a4a471c413084e 0x231420b811b0712)) (q (w 0x192c32885ff0c32 0x3ec61488e3055a 0xc642cf883310b6 0x3ec61385a510ea) (w 0x2ffc16487e10f92 0x18662cf87af0b3e 0x305a43ac2c30ead 0x81460048e38952)))) (q (q (q (w 0x2f6e2c685b90412 0x186237bc6f71665 0x9342b646198b5a 0x62c3824bff87ca) (w 0x30a60908800984f 0x1322615c37716a9 0x2fec42e44c98d52 0xf94126856a8d53)) (q (w 0xdd45478a9097f7 0x30b63a681589523 0x129a617c3330581 0x4940a94c3187f6) (w 0x174429d86d89867 0x17942398832986b 0xf941c64c378fc2 0x30ee1c284e09873))) (q (q (w 0x30f660a858d182d 0x1d12132c2650ff9 0x30041044c3f82f6 0x2f441608595051e) (w 0xfec51a4c418b62 0x1d6433285b707ea 0x289a3accc15187a 0x19ba4d4c9a9117e)) (q (w 0x305c3b8425f84be 0x105424a466f832a 0x71c1bb88f2944f 0xf7c1f088c091e7) (w 0x19c4b44c3d8aae 0x310e440834492d3 0x2e925bacb750859 0x8b611681ef0c4a))))))))) (q (q (q (q (q (q (q (q (w 0xd6a312ca070235 0x24d43ec43498692 0x23860de88e086b7 0x2bc2503c95b0411) (w 0x12e425d830105fa 0x311604c820895e3 0x1eba452c2491149 0x24743e44c478b5a)) (q (w 0x141c16487929893 0x31364c283449897 0x313e3c484ff1051 0x1dea27cc97509f1) (w 0x1dea27fc7a509fe 0x238a4bac7ad0a0a 0x2c5c41948e38366 0x31465fb84dc962f))) (q (q (w 0x1c12629c47310f9 0x24743a2818d09be 0x2fe416187c90eea 0x315613587fc89bf) (w 0x5c40b484830d6d 0xb040ee8a068d6f 0x229426e4a078b62 0xa3c159886d0412)) (q (w 0x16c45bf85c3140e 0x3ec62942b38952 0x1d9e3b382ae914b 0xd1262bc88117e5) (w 0xb0c3be426584ca 0x316e2cf8c4698b3 0x3ec26f831318a5 0x25ac0bf86d889bf)))) (q (q (q (w 0x2fe459184df1066 0x109c209844d16ea 0x137e07d806905fa 0x11bc23984a11065) (w 0x109c209844d09be 0x1fd413c44df98b6 0x316c26f89a68feb 0x1e4c1648c5a89bf)) (q (w 0x289c42644df89be 0x1a4443286710d42 0x1a407d842d16ea 0x1a861f68507134e) (w 0x1a843c98c4b0c31 0x179461b88571066 0x167c62d84df0bc6 0x8142ab84d889bf))) (q (q (w 0x16dc2dc89a30412 0x1f8230cc7570b0a 0x281a26fc4df0b3e 0x14e410446a197a2) (w 0x16e44c985d3140f 0xe12513c5cf0b1a 0x30240398c410212 0x264a625c8bf03ba)) (q (w 0x16c42e88a170b1a 0x316e11b857a98a7 0x316a58dcb1b0411 0x60c38e4c5b8486) (w 0x2dfc10a84ba98bb 0x31862db85d098bf 0x16342dc89930411 0xc2c2a98c4a98c7))))) (q (q (q (q (w 0x2f440b84c4b917e 0x29f62858a7c98cb 0x2c6a633c5b91831 0x2c6e2e8853d17a2) (w 0x2dfa634c53b0b95 0x1d6a635c5cb0b1a 0x319c2e94c6d8772 0x172a633c8bf0b9e)) (q (w 0x7746174c6d98da 0x135c0f08384985f 0x23b2637c55d09b2 0x12fa5eac53d17aa) (w 0x152c4a64c71843a 0x285a2a5c3e9079a 0x25362d88bd113f6 0x30ba515ca2b0ab9))) (q (q (w 0xda425f4c2f8b62 0x206041821f0102 0xba4062845f0821 0x202062c28f1186) (w 0x30bc63382090b86 0x30ea040c4a90b22 0x117e04f80990492 0x2b124dac0331369)) (q (w 0x178458f4ac58896 0x2e0e2828b82963f 0x264a337c19b0cdd 0x13b44a849938b62) (w 0x2dde27a8b769877 0x2eca521c5af1485 0x141c4b44bb38b7e 0x14ae28c852a92d3)))) (q (q (q (w 0x117a5c8c5191721 0x734118445f8482 0x8c61f48c12839b 0xf1a30cc58d0c31) (w 0x161c5e943c79336 0x26a628789a89337 0x2cb201cca830071 0x22fc58d4a8389d2)) (q (w 0x266e0cd899a9637 0x135a5e9c069165d 0x60c3884c1387a2 0xfac0308b5498e7) (w 0x141c27b884480c3 0x31de0c7878898eb 0x281a63cc1830e19 0x281e2e785d30b72))) (q (q (w 0x16c454d4c7b917e 0x16441604a9b83ae 0x120c6034c7d8b0a 0x31fe0c78832980f) (w 0x28b43934c8189be 0x109c0bd81830e8a 0x320462384df0826 0x2f444bc88d0945b)) (q (w 0xb040b3849e92f3 0x20041b481e1076e 0x55c0db80e1097e 0x204104815102b2) (w 0x2c6c63385b90b86 0x3b425485b1185e 0x1dd44558b75108e 0x113451688570512)))))) (q (q (q (q (q (w 0x5ec3a28413084e 0xb143c980691902 0x137c0c187270612 0x311c2d4883f0f92) (w 0x2c6c049816e8103 0x1b642db812514e6 0x11bc24f83f707fa 0x1d1439387050102)) (q (w 0x11340bd81830316 0x104c21385a9107e 0x1f2462384df0eea 0x7841a840819902) (w 0x2045c984de96eb 0x152427887669727 0x154c45b4c838392 0xda41fd8b250af2))) (q (q (w 0x12a453e84b90372 0x15e629885e10a16 0xf1a516ca2d10ad 0x51e20b833b028e) (w 0x219c2ff86bb0cb2 0xe421e3c64b0c9e 0x186283838d00c2 0x19742ff86bf028d)) (q (w 0x18433a866d119e 0x3f408084290692 0x47a030c25b0a0e 0x2dc30e813f05ae) (w 0xd5c1a4833b0c6a 0x194443383c70cb2 0x11e403082ad11e6 0x141c12d854b1726)))) (q (q (q (w 0xc643ff884f0b7e 0x28b448e8c810922 0x2e4a030c08109be 0x20fc0308793137e) (w 0xc6462385bf0b52 0x320424884df0102 0xc243fb89ea80c3 0x2de1fb84a28103)) (q (w 0x2bb40ac88e10ba1 0x2042f0830901fb 0x47e60d88c08103 0x5c209fcc070945) (w 0x2f44603809f17ea 0x1b6416788a90e8a 0x27ac2e981b90a76 0x7ec19b83091646))) (q (q (w 0x35c63384df0f5e 0x320403080c917f2 0x1b620a3c9a10eea 0x11bc45542d787ee) (w 0x2f446178171108e 0xd263ba828917ea 0x219c1a48a9d0f91 0x8240f780990c52)) (q (w 0x48c03485071002 0x5ec3a281550242 0x17740ce81b70372 0x1840648bf90612) (w 0x1f8412d89a10eea 0x178442b87930bca 0x51e6238c81028e 0x18ea1a4c86f108d))))) (q (q (q (q (w 0xb5a128c25704a2 0x62c24f87050776 0x5540ac8125089a 0x247443e874508de) (w 0x1f2418480fb0632 0x104c21382c517f2 0x137c0a380610192 0x1e32030cc471902)) (q (w 0x51e4cb878b09ce 0x95e3c484f51055 0xd5e3c485051061 0xf1e28484fd0f15) (w 0x182214c50914f5 0x161460040618b3e 0x12a45798a7c89bf 0x1e9427387a68a97))) (q (q (w 0x14c452344e78b42 0x16a62f085610cde 0x187645b89ad0411 0x18d627e84f3106d) (w 0x5400c800f06a5 0x192e2c685ce8c77 0x193e3d684ed0f4d 0x1ebc32cc5ab107d)) (q (w 0x202c2d5879e8fef 0x230608186b290fb 0x142c298854b1541 0x23ce1fb849e91c3) (w 0x1e8a4cbc33705a1 0x37448d49ad831e 0x297c62f89ae9237 0x7ec29e807b18de)))) (q (q (q (w 0x154c2c049af8952 0x27ae1418ba6937f 0x173c1a285b91349 0x1d14393832d0606) (w 0x28b60be818d030a 0x1cd61b3873511f9 0xacc0f089af09b1 0x1dd439a8bf51002)) (q (w 0xace48d84a90b62 0x17442cb84b10839 0x20040f08c7d0582 0x246c159885117ea) (w 0xcb41818659089e 0x5f40c287450e4e 0x28b42f1818d0e0a 0x18440a84270922))) (q (q (w 0x16c44cb87e10f5e 0x31541a242b38f92 0x1cd651289548963 0x12c44c2834303ba) (w 0xcb4309887b0bca 0x2b845ae859892ab 0x5c40b78103056a 0xbc44c2846f0126)) (q (w 0xcb425889550606 0x20cc2f285b10e8a 0x30ba15ac7750fc2 0x2614076845f0d6e) (w 0xad4258811b0606 0x17942d88775084e 0x1d1419680691066 0xf4436c42b58fc2))))))) (q (q (q (q (q (q (w 0x8f42db813f09c2 0xd142e7853b03ba 0x1c9c181882f18ce 0xcb415a87050302) (w 0x17942d887750e8a 0xad625487e11066 0xc0c633832b0961 0x5e40ba87050e4e)) (q (w 0x1f243ba8659056a 0xacc3f088330bca 0xace4cb87af0f26 0x1e6215ac5a10f2d) (w 0x7745dc432b8b42 0xc0c2584955930a 0x28b63818725135f 0x31ec523c26d0689))) (q (q (w 0xa0c4aa4a7b8606 0x28b453d86e90962 0x27ac3604955865a 0x3400987710e16) (w 0x25561968955002e 0x7742c884730d25 0xd143fe85cf047a 0x168438749eb8c96)) (q (w 0x27ae4f58303145b 0x3b453dc0690235 0x6640cb82c115e7 0x1b0c30d886513d6) (w 0x255428285b50d9e 0x1cba4aac5b1065a 0xb444aa89eb8b42 0x25560c2818d02fa)))) (q (q (q (w 0x1bbc386832d135d 0x25543a5877f0e5a 0x6140c6817d031e 0x1e7a4aac2b3059a) (w 0x63c19549af8b42 0x2e9e28485b49727 0x8b614c82d50459 0x2c4c3fc83af06bd)) (q (w 0x6940d385ef0cc2 0x204c2828473045a 0x178c3f2880f0f3e 0x1b0c43d86050c62) (w 0x1b3c30d8059119e 0x1b34304811701e2 0x2e4c03084c3174e 0x1eb20d2c2b312aa))) (q (q (w 0x65c5ba41a78b42 0x107407185970582 0x69c3fc8355084a 0x69448a8509089e) (w 0x124421380ed022e 0x1b3446785e30b62 0x25545c9832d174e 0x1b0c4328b0b0566)) (q (w 0x28b208bc2b3174e 0x45c4f541a5830a 0x29dc0be82b3034a 0x45e15982b50566) (w 0x29da0d2c1dd0411 0x38c0ac422d974e 0x2c4424f42d580ee 0x27ae04a817092ab))))) (q (q (q (q (w 0xf4c0584a2d8912 0x12fa588c09502e2 0x107a5bac53b06c2 0x77463e4b9381d2) (w 0x1ff61a285cf0ffa 0x45c5dcc5a10f45 0x65c63e41178566 0x1ada3fec5cf0ffa)) (q (w 0x2614617859508be 0x1cbc19687fd0606 0x16c421380ed01ea 0x29ec3fec74f0bca) (w 0x1b3c30d8a770b42 0xb441598117045a 0x10aa08bc2b3056a 0x2db41b785470c06))) (q (q (w 0x16ac239883f15ee 0x8e410442b3822e 0x1ebc15988328857 0x1ef40c787b28567) (w 0x30bc4a342b38566 0x192c2c884d90dda 0x180e0eb85b10b9e 0x163425483fd0eb5)) (q (w 0x295a53dca9b0946 0x1c9c45f807d04ce 0x29ec60383fd0306 0x29ee301818b0e0a) (w 0x306e52f83d109c1 0x196262ac50d0cb1 0x109c5138c4b0eb2 0x1d663d787750b62)))) (q (q (q (w 0x28c253dc77514f5 0x1c9a518c1d70b62 0x108c0718c5f8306 0x164c254875b06c6) (w 0x4245fa8a310b1a 0x1f84213875914f6 0x159a3acc061102a 0x1b4054475b87d6)) (q (w 0x1d1462a875894f7 0x1d663d787e102f6 0x24071899b1461 0x24cc637499b83ae) (w 0xb0451684990b2a 0x271c0358bd112f2 0x16c448a899b1002 0x24562f0877503ae))) (q (q (w 0x1c1440a842718be 0x1ca4cdc0610316 0xe64499855d070a 0x174454b85430936) (w 0x1b42c685930952 0x4245fa8a31035e 0x109c0c587051336 0x1842f0881503ae)) (q (w 0xc345a78658835f 0x62c3828427122a 0x6bc3d785e1102a 0x317a48ac0610fc2) (w 0x2a5c24d8933117e 0x2fd4518806d0b26 0x62c38289150212 0x20543ba8427035e)))))) (q (q (q (q (q (w 0x2c520d7c0610fc2 0x2bb40ac85d10066 0x31540d7491581c6 0x1f843ac8c3f0f5e) (w 0x6be08b82b30f92 0x45c0d782c70f91 0xace2d089ac835f 0x1d6625481b511f9)) (q (w 0x40c2ce86b30f4a 0xacc0d7499b8212 0x2c22159c1af0656 0x1c3a640c58d0336) (w 0x178451381831896 0x108a625c74f0b62 0xbe40b483bd0296 0x21b45ac86ed0492))) (q (q (w 0x2f4461785950b2e 0x52e0eb830b117e 0x180c0a581830e1d 0x126454d42f98e9e) (w 0x62c378893305f2 0x312c4cd8b4f16de 0x2db457b83db0952 0x16843cf84270f9e)) (q (w 0x5ec39742f980c2 0x1fba17cc5a105f2 0x2c24640849997ee 0x163424c46038626) (w 0xa0420089be8933 0xcaa376c5e118f6 0xacc08b81af05f2 0xbe61c080148567)))) (q (q (q (w 0x1d6a22bc47908ad 0x14965a383970a4a 0x45c159850d0f9d 0xad408b82c7035e) (w 0x4246174117835e 0x2ec42a68b2e835f 0x186c43d83770562 0x1b3c3618abf0ca6)) (q (w 0x3ec153834b1546 0x1c3c37686f08567 0x143c3a781830316 0xacc3d6818f0f46) (w 0x130c2d087990632 0x44a2a6c11703ce 0x2240b8800b0012 0x24cc05483fd17d6))) (q (q (w 0xc0c18089850126 0x179413e874f0962 0x44c58587a28227 0x1cbc3788b070626) (w 0x2cbc07f805700ca 0x1b3c361861b10ca 0x153407d82a7084e 0x2872089c1170b42)) (q (w 0x15442a98a35130a 0xd842f1827f17d2 0x2ecc3d684a9182e 0x16fc2ce8aa30f9e) (w 0x44c376c74f0986 0x153403085a10f3e 0x153606e86b28227 0x1dea3adc0fb1475))))) (q (q (q (q (w 0x1b3c30d85a117a6 0x44e08b8113045a 0x2002481c0dd1205 0x7540ec8bdf01ba) (w 0x12a45fe875900e6 0x10bc41f854706de 0x1d143ba85ab0bb2 0x23143738c550e4e)) (q (w 0x60c18c86510ca6 0x3ec0898a3902f6 0x266e08987e1022e 0x205250ec3f71021) (w 0x266e03081131336 0x173251acc7f0fc1 0xb5c0594b0988e6 0x22042db82270a82))) (q (q (w 0x179425885d30b9e 0x14340fb42d78eea 0x8142d5819d107e 0xbac18082f10532) (w 0xc4c43f87448533 0x1dd42f284b105ae 0x5bc08e846a85af 0x11bc4408093039e)) (q (w 0x219c2e68745055e 0x8ac320864502ea 0xc044c282990e4e 0x1c1413e82d70606) (w 0xa9c1a584c30eea 0x3ec08d805703ce 0x46c02d805f00ca 0x4ac0b7411d81f6)))) (q (q (q (w 0x11bc25488bd0032 0x2004216883f0aae 0x1ac03685ab0496 0xa6404981f503e2) (w 0x1dd413e84b1130a 0x60439341f18bca 0x1c14132830303eb 0xc4c0e0874503e2)) (q (w 0x219458282af01fe 0x1854309864310ce 0x17943ba80fb023a 0x92c5e6816e823b) (w 0x178c20183d507a6 0x2a4058826500fa 0x7644e3808d1102 0xb54481827d1002))) (q (q (w 0x1c9c38287450606 0x15c0c2818d02fa 0x20543ba80fb0236 0x7c608e883300c2) (w 0x20cc0f88b090c25 0x45c089899b023a 0xb32089c1130f5e 0x44e08b8113054e)) (q (w 0x31aa08bc2270151 0x2d241b5411d97aa 0x7c61db83d1080a 0x75c0ea8c7b0e21) (w 0x16346104299832e 0x2dbc03942af8b0a 0x2fbc2bb857103ee 0x2c7a16bc50f0946)))))))) (q (q (q (q (q (q (q (w 0xe1451b801304ea 0x136426e84230aa2 0x16342c785b90b6e 0x13821e9c50f0b0a) (w 0x7c41028a3707aa 0x2c84251830b076e 0xb5c0df838483e3 0x143c2518bed17de)) (q (w 0x16dc0f88422837f 0x31b417b858d0b1e 0xe120f8c4a31642 0xc345a742d7802a) (w 0x2fd40a5430d8e22 0x1d143ba850d0eb2 0x14454d414b8f92 0x14342548af71462))) (q (q (w 0x15de281856688d7 0xb5a0a5c5a10295 0xd8426e84d907b6 0x16e42db8423040a) (w 0x143425485850b1e 0x16040848a6e85af 0xc2c13485531882 0x143c51389a918f6)) (q (w 0x20ca30ac1d70b62 0x289434946418b42 0x21ec464858d0b22 0x168441f464390ca) (w 0xc3416b85ce8c8b 0xc3628684a917aa 0x173a349c89115ed 0x12a45ea82d70296)))) (q (q (q (w 0x16ac322830d0a1a 0x109c08980c901a2 0x7dc2048aba8297 0xf6c11e8965002a) (w 0x2bdc5b68b4f1462 0x21fe28684a90b62 0x52c43f88a90f65 0x172c63482f7040a)) (q (w 0x2f5418682d70b9e 0x16ac32284a90a1a 0x44c06880c9084e 0xbde2d087268297) (w 0x120c1d28615176d 0x173c1858c09037e 0x23ec1e985cb0a6e 0x22a43f0430d884e))) (q (q (w 0xbdc2d4830d0b42 0x344064814b0532 0x21b20a5c6410226 0xd3214ccb590aea) (w 0xd841d280150032 0xd4421142f786ce 0x540078a370032 0x77463d430d874a)) (q (w 0x52e0a582d087a7 0x52c2bac5a11029 0x63c3f0414b80c2 0x52e0a585a10b53) (w 0xe521e9c19707a5 0x19161f2849b11ee 0xe541c983591855 0x17441b58b1486b3))))) (q (q (q (q (w 0x245457681590106 0x109243fc8bf17be 0xe0424b848305ee 0x143457b846b1462) (w 0x32421386590952 0x16843e487e1187e 0xb440a585ed0226 0x1902448c0610aea)) (q (w 0x22460a588910bc2 0x136445f856f0ba1 0x22f62c785931802 0x22f4464c44f083d) (w 0x75c2d087750e4e 0x143c24884270b62 0x22f42d087c8917b 0x12442f680d10192))) (q (q (w 0x224416880610aea 0xb5a0a5c1130296 0x20bc2e78b210a7a 0x218c19384b09123) (w 0x108c181815916b6 0x2ad4431c5cf0b1e 0x1dd440a87270606 0x32403085a10f92)) (q (w 0x22f60a5811301a2 0x19fa47dc66106bd 0x5540ac80770242 0x45608a8112922b) (w 0x23de3fc844f11ed 0x19ac4cdc0690a0e 0xb1c3c981150d16 0x205461b883310ae)))) (q (q (q (w 0x17942f185a10f92 0x109c0a58337117a 0x45608980c900c2 0x45438781830f31) (w 0x16c423581f08297 0x5842cb8c2e83e3 0x172c1de83c10846 0x2fac349864310fe)) (q (w 0x1b0c43281f108de 0x1d3c21381d71546 0xb443d680610f3e 0x1cbc3cb81130192) (w 0x4543d787991152 0x185416841f18296 0x1d3c213814b03e2 0x1e64454872f0f2e))) (q (q (w 0x4543cc89ad022a 0x299c03588c08297 0x99c049893312f2 0x4640c586450de2) (w 0x21fc0fd874f0192 0x7c6064874f08d6 0x165c0fd81611299 0x107c43f83bf077a)) (q (w 0x125c5f58693084a 0x219446781f108de 0x2a8c28186c30d9a 0x1cbc3a780c9084e) (w 0x1843cf87ad1152 0x17b416881830e1e 0x1ebc3cc87970226 0x2eb20f8c14b022a)))))) (q (q (q (q (q (w 0x52c0f88561031e 0x234a0a5c1150f32 0xfdc1fe84230812 0x60442686f106aa) (w 0x179423784a307ca 0x10b20f8c0610f3e 0x1dec0f8c1f10ffa 0x18560c287a288d7)) (q (w 0x1b3443288cf08d6 0xb1c11689750d86 0x1ebc3cb81130192 0x20ba235c1150296) (w 0x191618185e510c6 0x233c322899b0f45 0xb1c3bd822d0d9a 0x109c3d6846b0e1e))) (q (q (w 0x1d3c3cf81130192 0x4543d7879700c2 0x7c4387446b8296 0x324470864509fe) (w 0x21943bd874f0f3e 0x8b436688cf0d86 0x190a0f8c061058e 0x1c3c18185cf07a6)) (q (w 0x7c43d18473030a 0x178c163822d0d86 0x1ebc3cb814b08d6 0x22ea08ac113022a) (w 0x1b0a0a5c5b70812 0x3ec55181f19476 0x1e0e38006845b 0x71e08a82a70595)))) (q (q (q (w 0xb2e18185e51121 0xf440082d51821 0x1d144818193039e 0x3ec45283210646) (w 0x20cc23982a70696 0x130c21381e70596 0xb3403088150606 0xa9c06485a10e4e)) (q (w 0x3540688115038e 0x298a066c113019a 0x173c2c784231592 0x1c9c1818ab51112) (w 0x3342f185a1102a 0x44c064806101a2 0xc4c58340cd838e 0x1d3c37686c304ca))) (q (q (w 0x356030879f0bca 0x1e920c9cb070d85 0x148c5c885cb05ae 0x175425183e50aee) (w 0x1e7c213846f08f2 0x8ac0c9831f00c2 0x11ec06a8301130a 0x1b0c36586bb0b9a)) (q (w 0xd2c06485e51546 0x3563d6874f054e 0x1e8c5518b090d85 0x6fa06ac7ad01aa) (w 0x16dc1028a6b182a 0x994469830105e2 0x11bc189872f1812 0x21942e68b0701fe))))) (q (q (q (q (w 0x2c7c2f1874f084e 0x1e7a0dfc50f04fe 0x6fc3d141cf8dda 0x3540e786c31612) (w 0x3343d782cd00c2 0x44c08a82a7038e 0x356283884c819b 0x2aa089c32f0961)) (q (w 0x14ba08ac033005a 0x11e421641bf8426 0x15ac296851c838f 0x19ec5d283eb0ada) (w 0x1561f08054839f 0x1fbc28b838105ed 0x1382157c5b7055e 0x2aa02ac38100aa))) (q (q (w 0x4044d942cb811a 0xf4e32087a28203 0x315a235cc2f0411 0x173c2e985b90a72) (w 0x174422f8c1889ff 0xb0463e828f0d6e 0x11aa147c4a90b62 0x173c29e85910b72)) (q (w 0x13fc3a2446b8ba6 0x14b6204841e8a3b 0x152e298850b0a95 0x108a320c0650e09) (w 0x3c00a835101d2 0x14ec17b83a50032 0x191604c81688c87 0xbda349c1850e3d)))) (q (q (q (w 0x199653686650b6e 0xc34007801901d1 0x129c0bf86d107f6 0x163c20e46b78606) (w 0x108c0648af88da3 0x2fbc1ef857e8ddb 0x2e5c21147ef87ea 0x9e460647fd897e)) (q (w 0x2222431c2f1130a 0x16743c5487f85fa 0xe9427f872a9123 0x22f600a800f0032) (w 0x281a28ec7750a39 0x1f3410448c1930a 0x16342dc8bfd04ea 0x1d923e6c5110a62))) (q (q (w 0x2aa437a48e18b3a 0x2a5c5c649338302 0x25d63e68664929b 0x26a60e483750c01) (w 0x69a4d6c59d1079 0x1ff24d9c5b7095e 0xc0417e858d0b1e 0xbdc29d85d30b96)) (q (w 0x4da4d9c9b31496 0x281e0b8816f017e 0x1d0c2448881013e 0xbc44c2872502ea) (w 0x1dc41d083010606 0x7244b18600813f 0x2af44f64963884e 0x1382512c5cf0b1e))))))) (q (q (q (q (q (q (w 0x289e2ab81df0702 0x21144b182c30f8d 0x39c06f839f144e 0x82421481a7144a) (w 0x192c29e85850b72 0x1dc404f85d30b9e 0x2e4074409f8f22 0xd1457384d8834f)) (q (w 0x28de0c882ac944b 0x173c29b858f1299 0x129a35bc6b70ba6 0x1fec2534a3b98da) (w 0x1adc51d858f129a 0x25364bd8b888d6f 0x1fa617b86430fd1 0x31a400a83a506a1))) (q (q (w 0x107448d88510b1e 0x1e323f4c2f70fd2 0x246e63a879109de 0x15fa51dc0c90235) (w 0x27f430e4a4b8a72 0x2a6e27b89a894df 0x1c8227fc30309fd 0x6143884ab5830a)) (q (w 0x1e9401c86929577 0x1a4e2d0859d1052 0x29da55ec1850e15 0x2bde3bf888905fa) (w 0x1db461c4af98d26 0x1ff413c83550afe 0xbf4180854b0e9e 0x163c2c688890a62)))) (q (q (q (w 0x23a22a5ca6d0b72 0x16842a587990072 0x21ec23985d70a8e 0x16d436688cf0d86) (w 0x2bc11180268a97 0x1d3c43188d28edb 0x1634578486385fa 0x2bc62988a6d1112)) (q (w 0x1a4c57c85090a95 0x2be612680b08a97 0xa8e4c682a30845 0xf4a2a5c18f0a95) (w 0xf4e2a5869310fe 0x3172349c26f0411 0x1f542d087a30072 0x26e21e9c54b07a6))) (q (q (w 0x5ba2a5c7cf05fa 0x5dc11d8399091e 0xd1425882090a86 0x37c09b8abd0d32) (w 0x21ec2ed83131192 0x1f3c01c85b50d86 0x173c2c785b90b6e 0x11cc27c84270ba6)) (q (w 0x150a0bbc3d30a96 0x5dc4dc448f8d32 0x2bd46124177831e 0x21fe1f689668a97) (w 0x23262d081850a95 0x1c0c089c11318cd 0x6140c687430e4a 0x173a381c77102fa))))) (q (q (q (q (w 0x44c37746d18da2 0x6140c6872d0e1a 0x1c02089c74b02fa 0x1da4189818d0962) (w 0x21ec06689350bb6 0x2c2455d470188e6 0x1b0c38080390586 0x1c0c08985050b6a)) (q (w 0x44e464817707a6 0x23a401c80cd06b5 0x11cc2da86c310f6 0x44c3bf87df0a0a) (w 0x7243b3411387a6 0x2a145138bc082ef 0x279c30e85850b6e 0xd6e254874b0b9e))) (q (q (w 0x2ee2089c18f0225 0x1f52380c11305fa 0x1c0608987010306 0x1c0438e80391771) (w 0x44c5a047018226 0x1b2c35d8c3a8e07 0x1ac451385b51056 0x37c073861d16a6)) (q (w 0x14f429d85850b6e 0x173c32589e70a46 0x5da3b3c7610ba6 0x1d9c3d141778a92) (w 0x1da618982ac8ecf 0x1b3c32980fb068a 0x1d9c1268bab0b6a 0x20c41ab87030b42)))) (q (q (q (w 0x44c3ea870107a6 0xd5c2d087669193 0x20c4464825b0e02 0x1c0c089878907a6) (w 0x3f607280fc8227 0xd5e4e88a5d02b1 0x283a236caef08d9 0x1c4c2a5879901ca)) (q (w 0x44c2f189b88e03 0x2bb42e847038922 0x3f618180fc8ecf 0x3f40668521106d) (w 0x167441e87d70e3e 0x61427c85b50d86 0x3343ec44f98e06 0x13e623984f88e07))) (q (q (w 0x1a6a464cb831095 0x16843d28a0f81ca 0x13e40c4871f066e 0x8d42a744f98b3a) (w 0x12a428a42358bae 0x148c0ce84bf0982 0x25cc2b681ef06aa 0x19822a7c25d00ce)) (q (w 0x2a243e3456d8bde 0x217442280cd0586 0x16d4361886508e6 0x175e24881130bc6) (w 0x3341618a890ef9 0x109c4878adb0f1a 0x1b3446786c310ca 0x214407288b2921f)))))) (q (q (q (q (q (w 0x2f9a428c7210a2a 0x107442880cd01ca 0x21344cd80fb06aa 0x1b0c43288ab085a) (w 0xfb42f186cd119e 0x109c2278113121e 0x175c0c284730922 0x278a2ebc5b509f2)) (q (w 0x2c243a4830918a6 0x1f6428584a9019a 0x1f7c239853110ba 0x21463ab88650b7e) (w 0x266c1ba80e50e05 0x1dfc474885111b2 0x124408984270bae 0x1b3446786c309f2))) (q (q (w 0x178c3c844f98b6a 0x16843d345d78efe 0x21465ff82ca8e07 0x10a2459c2a7059d) (w 0x243e24881130bc6 0x13e448785090efd 0x243e0ce8a7c89f3 0x13e24b9c58f0ba1)) (q (w 0x541a844f9831e 0x1ecc16287989337 0x1f1c16287ac94bb 0x146c54188429513) (w 0x146428d8b669507 0xe34010835e8a33 0x242c2da40218726 0x2e14361490b81f6)))) (q (q (q (w 0x3945e74abb8b6a 0x20de2ce883695b7 0x33436185210f81 0x99416489e30b6a) (w 0x1a7c23989c71102 0x1cc437982d51206 0x1d4c3d987111746 0x63c48584f90b7e)) (q (w 0x9960c6817d030a 0x11cc55d82c70fb1 0x9940c784f9019a 0x99627c8265058a) (w 0x1684327490b89e6 0xee41db84b88c9f 0x278e16487d6876f 0x1f7a55dc2c90fb1))) (q (q (w 0x2aec2768aef8592 0x2bbe2818aee960b 0x2ad2273c4e704c9 0x14c427987d915f6) (w 0x2aea273c26509ce 0x139e27c84e71216 0x238c485c59d13c5 0x63c27c84e7019a)) (q (w 0x13e4582864e89cf 0x1c92327c4e704ca 0x2bbc0664ab58a06 0x139c13284f90c9e) (w 0x9a44df4265831e 0x13cc3d344e794de 0x2edc4778bbc89f3 0x16041fa88bd1782))))) (q (q (q (q (w 0x2c7c1a28313048e 0xbf4446826d0b6e 0x1ecc4d487d88c9f 0x29bc32788bd8efe) (w 0x16d436786530f9e 0x51c1328ba907a6 0xf4e19b82ce828f 0x9945a04147828e)) (q (w 0x144c47081468c9f 0x1ef45c58ba8828f 0x20ac089878904ae 0x26a439f48e184ca) (w 0x26fe60482f691df 0x23bc19583010ffa 0x1b0c43280ff15ee 0x16dc2c685d30b6a))) (q (q (w 0x14c4535858f14e2 0xad447085e1028e 0xcac17e88bc8657 0x14c453885e10ba6) (w 0x234a195c8e1028e 0x128c17b83fb0dda 0x1a8c126846f0fde 0x1974302887b0e2a)) (q (w 0xbac2da86cf0d86 0x163c2db85e10ba6 0x237245ec53114d6 0x22f415a48ef86aa) (w 0xcac470814714e2 0x1c5412687ee856b 0x16d4367865d0bc2 0x22f61ba88dc8e2b)))) (q (q (q (w 0x233c38a877d0f82 0xd5417b85b50d9a 0x29c419582b50546 0x29ac175858f0b6e) (w 0x14c447085e10ba6 0x9645c34147828e 0x1a1c33183f306be 0xe4c1d486330cf6)) (q (w 0x96623d84790722 0x317215ac2651771 0xd54212832b81ca 0x233c22780690722) (w 0x109c2da83750d9a 0x9940898ba90f12 0x9944158257056a 0xfd42d0886287e7))) (q (q (w 0xc043fe836105ee 0x163455085310bc2 0x18ce60a85b70b1e 0xdd40348a330dd9) (w 0x30542c786330f32 0x18144678a770f9e 0x17842da86cf0d9a 0x26e2331ca7107e6)) (q (w 0x51c33186878586 0x218e1ba88ee8e2b 0x305457b858f0546 0x233c38a85311542) (w 0x178433185b50d9a 0x1f3a331ca7107e6 0xfcc33187d90c66 0x51c33187d90586)))))))))) (q (q (q (q (q (w 0x96612c885c8c67 0x1dec39689bf0dd9 0x30542db858f0bc2 0x1bb663887fc8cc7) (w 0xbdc4318c090e7d 0x16dc49486630dda 0x2a8460a858d0b1e 0x21ec46787cf0a62)) (q (w 0x1b3c36186cd0c0a 0x18cc53883f30b6a 0x191c2fd89f08c0b 0x2a0c129835d0792) (w 0x94e1d483790cbe 0x94c1aec1830e3d 0x1a459488bd13ea 0x1b3c3188ab906ea))) (q (q (w 0x1b0c43d86a710ca 0xde62da86cd119e 0xe43198891106e 0x29c41f986050bc2) (w 0x155411b857e8793 0x2a045378bd118fa 0x191e4fe874b0e5a 0x218c32fc1830e41)) (q (w 0xd9c17b83f50c8e 0x163c2db82a31252 0xf242988aa1182a 0x1b0c366887b119e) (w 0x18cc30280390b6a 0xfcc2f0814714e2 0x2f8c31c84cc828f 0x1e243ea8549056a)))) (q (q (q (w 0x20c4402826506ea 0x10a4132882b0226 0x2e3c3c542a3828e 0x1e4455186c30d4e) (w 0xf262a48b2c856b 0x2a8c36183f38d4e 0x27e04f89b2899b 0x1f7a302c429099a)) (q (w 0x10a43028633899a 0xa8c0a387cf0e06 0x179431987d88c0b 0x51c21486050c67) (w 0x3ec0bb46058546 0xb0c15a89b712c6 0x5ba31cc1470852 0x1764237872d0626))) (q (q (w 0x1524455892f013a 0x1d2c5e08a850c3a 0xd5415084bc813b 0x27417e864b117a) (w 0x14f404f80df026e 0x145431c89e70a76 0x174c2db85b90072 0x1b0c43d886505fa)) (q (w 0x12bc2da86cd119e 0x51c21482a30c0a 0x2f4c16187c0813b 0x1e3441b89e70192) (w 0x16d4367861b013a 0x18140a3842905fa 0x22ac23784a2813b 0x1b3446789f507ca))))) (w 0x1f643ef83750b6a 0x51c214809d0efe 0x51c21486330546 0x9d8546)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,66527433572414),(3,13958232730964579545593444893926244356),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940892388331790341),(16,812186592599971418776158175302),(17,89464532510089730620424200),(19,62871669684270893469147278),(21,92370050818182),(28,1153060607123431581),(41,9076770979996205637767),(42,609136323133350497794323972231),(44,1261055727171174407),(48,16979255381),(49,10920940892388331913233),(56,11275468937),(57,1071984270166769830),(64,76472970819332340091953300),(69,111225640025578959729721392),(78,76473044552258289421443136),(80,68010157743384189075587206),(91,1153045214564835473),(96,981902380739747991),(98,5071174397523272421231499501068471),(102,139103724535895),(106,1477242805553758249),(108,869298644079050780),(124,9335178533710127866013),(126,626470203840253967296644841629),(127,188022327271455),(128,1396163716931985415),(137,77380587516760990008942679),(138,936857034120347781),(139,8744549419590232424584),(142,633901773380113489857359544488),(143,67102467358088673296040078),(159,9445746390018349588600),(163,76473450457213846862897239),(165,9335052420825128099997),(168,6936791010669057171596),(176,8227964015537009361036),(187,4169432591648145350678),(191,140752589619407),(195,123709488275652),(200,262470492037476332793527459884),(201,207263780814903),(210,8523233532201361793186),(211,810733704968315012),(213,421967749281312230811706925688909971111940),(214,10773348927599370608644),(215,8523220018653901873287),(221,810742502202318980),(222,125355601207437),(223,307042076661112988414421516325),(227,188022595969046),(230,13208337187765825708079),(231,65804249997893968773498326056115322921),(232,10847144912193109417990),(233,59848285192545700758487175),(241,819750800968704134),(242,1035923583082487942),(248,207262304362518),(250,10469965841),(252,1769972931565568044),(258,1040433780048076967),(260,102266259734690),(278,544997683157803063),(279,210013029539887),(280,508963938336628744),(282,115465919294318281243607103),(287,1153027620096827559),(296,15089945617330784911409),(297,19185017658470722943273631510920524538170692168580116789739528),(299,8486511172590022500448),(300,140707112580475309673285808093832211545192301868682410178537398280),(303,4169428079253095849992),(305,277330607695589446404865884176),(306,1139527811834060887),(312,869296994543542434),(314,1085469776657326242),(316,1085473625552068770),(327,23112570688101369658935826306814969249465046892694),(330,837769598330101906),(332,633901773564607953290590052518),(337,76473044601822627488538711),(343,519993498582039761695268525018466663587902),(345,299615645424993778092655050772),(346,72543961648846626802556968),(357,7674561686727914750087),(362,959370085260206213),(363,5132071145447509533574677539397780),(364,1878035133500973082),(370,1108009767241474203),(371,12950091770787864870978),(374,869298644079460514),(375,869298643609600157),(379,1031444175731146949),(380,1040451374381850759),(390,8412697199442136760468),(392,1135011022027219100),(394,1819512527936544812),(395,170428664832031),(403,869299743725289634),(405,8265100711258311360577),(419,80273342496835),(420,1720501509546713150),(421,1491011),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(427,68916630877785510250782868),(428,3657466509564609364549745593785629328673931268),(429,348491185248211343915331765843455202623528),(430,125354795368513),(431,11953940565911115702276),(436,116561924366468),(437,125358017388676),(438,125358554259588),(444,4665518756650369876380589255827497),(445,12027736550504854511622),(450,117661570228358),(451,126457663250566),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(465,986377388634980484),(466,119860593524899),(474,129661279064764051601522700),(475,1044961022799651021),(483,125355600846953),(484,1612350795985772631),(486,227056735150159),(487,508963388580560913),(489,12215189569),(505,1860048775491149911),(520,981902380739747986),(532,131952670613609),(533,860289795288826018),(542,14966907031),(544,999917878962077846),(547,3121521),(555,1891562427138105370),(559,74357461319992923332534415),(564,2150173130585465956269840052797468),(565,5192923326018621569257535232532630),(566,2515281262251981731506388558430236),(583,77380107959970117470134462),(588,7748501988852452751263043002089534),(598,911158024905821670478988050469),(599,1139548159779283125),(600,77380587377136758519251089),(610,115463853218432584549589014),(612,495453140528119846),(613,1842020080779714564),(614,544997684298965079),(615,131407277514886),(621,118761551470739),(623,75868987556423631027691686),(626,1612350795918647366),(627,5192923329041046992427079574036642),(636,1035926878462746676),(639,77380587593311188155621533),(652,1657456611449176144),(654,77380587593311189900132382),(655,1139542110049312935),(656,227056735281246),(658,555404300915976843947222945646310935085122),(661,309519165997544756919495245870),(662,120411020501140),(663,307042076661112988414421516332),(671,8449626711987856973988),(673,1080994217999302828),(674,1135039063399170220),(677,1139514613868953628),(678,64381941429492603098791988),(679,500950148459636122885829694159596789506065),(684,131957436235982),(685,131957436235950),(686,131957436039342),(687,131407076245678),(694,1463706163987136516),(698,14227767349),(699,13577348635934931648592),(700,626470506182461410584500281506),(724,12885885025),(734,138555311210682),(742,227055460081719),(747,9482765956958927716392),(750,7084396500551491420308),(751,4169432591650762768422),(759,1751936540138848260),(760,138549069316193),(761,1787965337157812228),(762,1477236207812902953),(763,1751958533056086060),(764,1823994134176776196),(765,1842008532686258180),(766,7748447747163028619411),(767,3416405),(768,3837386685926659776550),(769,519993997083117858247279852900056418271394),(771,227060358766614),(772,3514721),(773,3514641),(774,14352044320389790793794),(775,118761551708181),(776,3350805),(778,123157382332445),(780,5132071145749814730407088525484096),(781,3547417),(782,9445872475962495828130),(783,131401304367238),(784,2662693),(785,3186983),(786,31433842382078812067364872),(789,3449129),(790,3481897),(792,3547433),(794,126459139006569),(795,1783483730447679532),(797,124809201172684),(800,9664659465),(801,626469297182805273467113865372),(802,7010550965365929853063),(804,2548009),(805,140754468757692),(806,3449143),(807,9335079445171671081047),(809,3547447),(810,14942340130748496445506),(811,80273342496875),(812,15301804085),(813,2695489),(814,3547457),(815,126454307012673),(818,77380587593330982787858601),(820,3252551),(823,1139536611148849264),(824,3481929),(825,1616849446199934984),(827,3187055),(828,756685010740740136),(829,14610298737421724516418),(830,1026900988382969956),(831,954843394345042004),(832,864771401797632064),(833,1134987379439861884),(834,1080944183911415920),(835,1026921332502110272),(836,1535784652907249672),(837,227055460081686),(839,3449175),(841,8892168410377017901201),(843,963850593599782998),(844,1153051809688305837),(845,76472970670713552388726932),(846,113260906021007),(847,819735405523927094),(848,41543060570417834259477853543242899606),(849,210013029670967),(850,1035908187637710950),(851,3383655),(852,495453140528382039),(853,3481959),(855,170428463505427),(856,1008886589873487968),(857,810728206269186100),(859,633901773084934052332917235892),(861,3481969),(862,9445746394417134698655),(864,657604719426961424),(867,3449209),(868,508966136084504593),(872,9445872495206566756540),(873,68009752131199995640766599),(875,8744567407048492089396),(876,119860593524856),(878,8523364128893101547655),(879,8560329705973257527462),(882,235303072489566),(886,4787215711311954991283090314657960),(891,463918594536169494),(895,1026920227353051177),(896,626466576509298211853911359516),(897,126455917781094),(907,210560637919254),(913,17613609726801645310645872814238875652),(917,711649014467035166),(922,945841504864320034458362323038),(926,76472417268391341102235805),(932,9335097462319832539309),(934,138554573168781),(936,508963939410231334),(938,20871757886),(940,8560329707623531487365),(941,227054990139447),(945,170981440626743),(947,76473782543651417588211860),(948,170437120548886),(949,15302557817),(950,62871669742819887648219278),(951,20871848040),(953,7969961830873688367239),(955,131406002446470),(960,991299),(961,138553766936697),(974,16913301625),(981,14647106646730057334788),(986,4990022473165680938140083596443780),(987,125356406153316),(994,7121280982050014674960),(998,633901773933556344464017268898),(999,15302295673),(1006,1008906928287907892),(1011,1026919679208005684),(1012,633901773121796015282944852148),(1013,10957874945921974403120),(1014,9076798003793396162710),(1015,77380587593334831883870384),(1016,180335209152579),(1017,1477290086768582697),(1018,633901773564567400001813487778),(1019,15302295672),(1020,12101573076292473487368),(1021,9445872495206566863053),(1022,4787215711311954991283089710612648),(1024,80273342496888),(1032,981901280825409620),(1040,981902380337037398),(1047,1139540463197888669),(1051,126459139006566),(1053,1026940575633997924),(1062,1477237857751433257),(1064,61148078186314737718653025574493978728),(1066,1396207697866973206),(1070,188023401332823),(1071,210013029589023),(1072,869296994543485073),(1074,3383639),(1075,3383607),(1076,154485544902678),(1077,210013230915615),(1078,1071984270166614182),(1079,210014305050686),(1080,1787965339640979460),(1081,8043492071200085131404),(1082,100617461981248),(1083,1044961022799618212),(1084,138003206545556),(1085,3383679),(1086,125358554120276),(1087,12101951383609444933640),(1088,869299742987010207),(1089,3137913),(1090,227059285286982),(1091,9334908288592877338778),(1092,1153060609002873020),(1093,262470492037476332793191841836),(1094,1153060609606557877),(1095,118761685950612),(1097,1153060609606459549),(1098,13208364209916567019561),(1099,105015844151461),(1100,1153060609002676412),(1101,4401810305995681375456423547379846),(1102,3088705),(1103,1139532766213980314),(1104,1697913688730034217),(1105,227053513662502),(1106,53332152926263),(1107,9076816018191838306482),(1108,5839003679),(1109,62129319952471),(1110,3449161),(1111,8560320698774942154901),(1112,53330005245983),(1113,12886278199),(1114,76171182117838041390874820),(1115,1139514621721690274),(1116,64079746868077093224218708),(1117,9224371956382669463709),(1118,12101532543345400250409),(1119,1139514621251829917),(1120,9445872508949119746210),(1121,9224412492627606724791),(1122,3514711),(1123,2810167),(1124,13577884568688433569833),(1125,9335160511064878760114),(1126,13909313428480787251208),(1127,3514697),(1128,549700692219197857197899096214),(1129,981897982156111924),(1130,25637150830),(1131,12101573072442370629640),(1132,1477242806694625321),(1133,846779544954445964),(1135,851279847053607069),(1137,9335137995816191828137),(1138,1932101420115869764),(1139,71333560125763489279221905),(1140,12886179937),(1141,11275468809),(1142,9335097462319832473764),(1144,170427993604127),(1145,1013431976446255249),(1146,2433305),(1147,6653185011820738078370788583153672),(1148,1585329197751713884),(1149,14315123807345938309124),(1150,8560320698775009263749),(1151,1130533811484336284),(1152,125358553669716),(1153,959370085394522259),(1154,117661570228391),(1155,7674638263315883761806),(1156,8892267487367984693388),(1157,1026920232185176128),(1158,999903581552361495),(1159,1085497268072390693),(1160,9224480046622218576019),(1161,959367336615452819),(1162,524943402037294886083166781524),(1163,98966516277300),(1164,125358553333813),(1165,131956831748201),(1166,5838921759),(1167,986391683158745236),(1168,999886538451083406),(1169,9076811516241478590614),(1170,13614165527149926465544),(1171,972895731307806868),(1172,210012559908895),(1173,1333122667527872550),(1174,1333127615330197542),(1176,12101573076290661130248),(1177,76473450434700798138515485),(1178,210014305050718),(1179,9445818456959042117839),(1180,846771848238760081),(1181,74357239914028594649227462),(1182,1013428127954141332),(1183,9076811514592278274246),(1184,972895730301067411),(1185,67103352950441142610067576),(1186,869298644079460476),(1187,131957435981998),(1188,846771848775704724),(1189,8781695141208258961583),(1190,89469365737213464821440548),(1191,1135039063399170237),(1192,13577312604388730921008),(1193,1153045214363582679),(1194,12618586375094706823190),(1195,544992735355519031),(1196,207264250781718),(1197,75564874335441879278280861),(1198,846779544954445972),(1199,138552693194873),(1200,16913170553),(1202,9076843046387410083975),(1203,1477288986652835848),(1204,1477242804748230673),(1205,9445872500154570481852),(1206,14228103288),(1207,8892371100950437871782),(1208,8449626707038779580580),(1209,139104060334268),(1210,633901773933556344464419922082),(1211,86869472370743),(1212,549700692145365843257385468049),(1213,1080943079768596521),(1214,9076816013242291151026),(1215,1153060605445644453),(1216,8855391997672062066729),(1217,792725353370058887),(1218,1139516821281816738),(1219,9076870068535266418886),(1220,8855301925678172479529),(1221,1130533264211607716),(1222,9445872506202756776100),(1223,14094069163918753251368),(1224,139104060145843),(1225,8892375605650314944687),(1226,9261373529272213880982),(1227,12080971841),(1228,15302557780),(1229,65894242622850079749456004),(1230,1139531116677685405),(1231,968373436358566035),(1232,15301804117),(1233,981897982156210240),(1234,869296994543140880),(1235,106115019767862),(1236,468430991934283817),(1237,846776247694557221),(1238,131956697145456),(1239,116560313131092),(1240,8191322747111201710215),(1242,108313439338637),(1243,125356540370998),(1244,125357211459648),(1245,64987621932496274090868764),(1246,1720435537305067551),(1248,125358687854678),(1249,972894631594729629),(1250,1004420928095117432),(1251,6383334645262242160775),(1252,5679758057313514048020738541158404),(1253,117112081784853),(1254,20804198431),(1255,1153027620096835647),(1256,8412674679793524318365),(1257,968361341193584760),(1258,15301845112),(1259,25635987503),(1260,170428262178854),(1261,111225344864159681416273961),(1262,18858582120),(1263,74357498236005668575559814),(1264,475422778704764485921533329460),(1265,1026920232185004096),(1266,140752588628049),(1267,77380587539278989488464020),(1268,5192923324203904683272233825878166),(1269,8191286718314182787217),(1270,9445872482560035291284),(1271,25636462686),(1273,118211795779732),(1274,1477237857751449641),(1275,108312969494662),(1276,1477237858892283921),(1277,74357461157846294518423702),(1278,1153060609002479789),(1279,118211795386437),(1280,10920940921525859852293),(1281,19932323944),(1282,76170185763930494244798588),(1283,67103426624814251014062222),(1284,22079807592),(1285,74357461157846294518218887),(1286,968391031027835037),(1287,76472970765295192749965469),(1288,74356870862035935812698271),(1289,8892262985418564313228),(1290,14228062309),(1291,9335115446478148223133),(1292,227053312335894),(1293,292766964819296278),(1294,68010121088617062100770900),(1295,89464348038150891455676424),(1296,9445818439365111021713),(1297,16912416869),(1298,348490022356264151628021647185918190649510),(1299,9076838540037728886919),(1300,170980568129567),(1301,72544367733973661022273695),(1302,8301967182756440096913),(1303,1134993975838253151),(1304,70126220951341721758015622),(1306,15033958520),(1307,6287809447624055307756440889163798),(1308,170428664832022),(1309,153941627289608),(1310,14610298741271156064322),(1311,207262103035942),(1312,9076798001593969721415),(1313,70126220933327874010955926),(1314,959366236432547868),(1315,9445818439365111021743),(1316,8892267488467496321164),(1317,77380587593335930254393517),(1318,29058588703),(1319,7859209291242790887558),(1320,609136625549358428175966994566),(1321,69823657410009289765077124),(1322,923341288241266833),(1323,7674638264415529607308),(1324,8892267488468435869836),(1325,6493970066010503446663),(1326,864784041483092020),(1327,131957436063918),(1328,7859159751647963676829),(1329,130307430326404),(1330,1477290086164463684),(1331,936845489248256133),(1332,981886983952621719),(1334,1153060609606951141),(1335,9445872508948314439842),(1336,126455112474729),(1337,626473226191597407327640371359),(1338,120410819035284),(1340,8892375604550803300525),(1341,6494015102006911402117),(1342,1085497268072390820),(1343,1062977070912282820),(1344,6752265023136403062824),(1347,131957302001805),(1348,1080956826818101300),(1349,123709488275604),(1350,1477242807164370961),(1351,227054990180374),(1352,3837386685927330594824),(1353,188022327394359),(1354,9224480049372071608498),(1355,118761551708293),(1356,1139534415481462938),(1357,56630687752233),(1358,170430141308983),(1359,210014103412791),(1360,1139543212245655740),(1361,25233924209),(1362,170434436251703),(1363,1153054010859307153),(1364,1139543211977195665),(1365,8301967182757513912470),(1366,1697914238821498888),(1367,8892253978219175354504),(1368,8523368657784919343254),(1369,7932955736241568268438),(1370,1080949680596918300),(1371,1153060609606557853),(1372,8120721449),(1374,10940022881),(1375,207263780880439),(1376,9335137994716411764893),(1377,923324245609709713),(1378,123709488275589),(1379,1139548160047816892),(1380,887312491222302853),(1381,9076770979996205965462),(1382,1720437186975244343),(1383,9076798002144061571207),(1384,8191327264457945768071),(1385,4990067043843388858169645962961063),(1386,74357461301979076927676551),(1387,9335137996365948010660),(1388,70126147164364328817426564),(1389,626462041856801968191643558033),(1390,1139543212782297220),(1391,74357129229057803783684231),(1392,1139548704904274066),(1393,27649843304),(1394,77380587633824342945783954),(1395,131957436039345),(1396,1130525566757953671),(1397,869294244422172820),(1398,8855504633849214902420),(1399,8855252399829992415296),(1400,77380587593332633128935592),(1401,153941761662996),(1402,1139514621720789020),(1404,936828446616649777),(1405,1139543212715155613),(1406,1067467472507117710),(1407,959366236768223379),(1408,981889732597473426),(1409,131956831363177),(1411,227054990114871),(1412,227055661408311),(1413,188022998622230),(1414,170981642264638),(1415,227054990139423),(1416,62568921720526025079791752),(1417,1585329197751697495),(1418,138003005079700),(1419,1008872294812803159),(1420,999917878961578119),(1421,626473226191561373581543989405),(1422,74357498236005668643004591),(1423,9335137996365679403184),(1425,1153060607526084765),(1426,1153060606586691772),(1427,123158187737117),(1428,188023401275411),(1429,1153045214564892884),(1431,1261055728110698504),(1432,188022797295635),(1433,188023401275414),(1434,16913301628),(1435,2064612),(1436,210014103412795),(1437,131956697145449),(1438,125354124558468),(1439,22951944223),(1440,125359358943328),(1441,15302656096),(1442,138553498476640),(1443,210014103625815),(1444,1013429776952729733),(1445,9445872513900076433581),(1446,124808865546388),(1448,13577312605488242499632),(1449,1008926177124515936),(1450,262470492037476332790507159556),(1451,999917878961954963),(1453,130303739011220),(1454,116010960257179),(1455,74357498236005668642668679),(1456,8560329705974398263431),(1457,210014304714799),(1458,1022421581635739802),(1460,89464680084053315413131272),(1461,9076870067985174806567),(1463,117661570228361),(1464,7010605008561659625614),(1465,210013029621815),(1466,9335083949870810767524),(1467,89464975227449398050234376),(1468,24764162152),(1469,12101532543345400348740),(1470,116561924366485),(1471,71335183677961894102401192),(1472,7342691439533838475398),(1476,1333122667527872548),(1479,1612350795918647383),(1480,279807395833728110513388732462),(1481,65289853518020263967604868),(1482,126457663250575),(1484,247613398103503846055725809668),(1485,1013428127954239647),(1486,74357498236005667501957255),(1487,9335083949869669654692),(1488,59847953106111429574983815),(1491,25233924137),(1492,1157564208629153856),(1493,1008859097384534068),(1495,1085497268072390852),(1497,76471790025011701868167220),(1498,111225344855152482161532969),(1501,1135026966690889852),(1503,8892375604550803234985),(1504,981897982156013608),(1505,111225344864159681416372293),(1506,59243416400319521383055493),(1507,1040457421158686884),(1508,1040457421158785193),(1509,6494042131301458346120),(1510,6420241645857945133211),(1511,76470978287233507569860753),(1512,860288145685758111),(1513,1261055728110870548),(1515,9445872513896116764834),(1516,1477295583722504200),(1517,5132071149981424160061994871103650),(1518,9298172442926566744188),(1519,76470978332271153245298836),(1520,6641507992001781465140),(1521,1008912431550562358),(1522,7084373970457585549376),(1527,1139543211977195727),(1528,1157557610485874752),(1529,77380144655278989490208930),(1530,824246153117728888),(1532,85769960726549),(1533,13577744987886713684072),(1534,9335097462319832473769),(1536,74357830281905344559308966),(1537,1013429776952729720),(1538,1153054010859258001),(1539,1013432525396369528),(1540,1139543211977072799),(1541,1153051811836051661),(1543,53332152950839),(1544,9664659553),(1545,74357719601440902302277839),(1546,1139548160853319905),(1549,609139043400997663483308130470),(1550,8560320698774942154884),(1551,9076843046387410321519),(1553,797199263364472849),(1555,9664659521),(1556,5866771765802279403640),(1558,9298240007364928577684),(1559,8523220018653901873302),(1560,1153054010859258061),(1561,986375740105851020),(1562,76473782494106325337211000),(1563,9482765930569507987520),(1565,13577348635934797389872),(1566,72241841050086835198615702),(1567,10604183617),(1569,77378373745322217581068447),(1570,6862963503626974257287),(1571,12080578645),(1572,100063611904031),(1574,77380587377136757714043042),(1575,8412724196295184293984),(1576,74357793388417197140197542),(1580,869294245159551016),(1581,9445818463007429484711),(1582,123155772080193),(1583,10469965889),(1584,139104060399804),(1585,5132071149981424160061995609325730),(1586,67102135271651103913197710),(1587,9445872502350774812829),(1591,4990067043843388858164698697621678),(1593,100066027642934),(1595,123156577132584),(1596,92369446248488),(1597,9445872508947844579485),(1598,1130507972356915350),(1599,15033368641),(1601,508963386433019926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694931,get4 s2694931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c01c83790569 0x27e04e81470852 0xad635383c90f21 0x9643d643798d86) (w 0x133412cc37500c2 0xde44648ab900d2 0x1b3c31884ab04ca 0x1b3446786c310ca)) (q (w 0x27c2da86cb0d76 0x13360a38429013a 0x30ec0f78b47037d 0x1c9412d83e90a92) (w 0x22f44fa83a90306 0x1aec1bc8ab900d2 0x1b2c318887b119e 0x16d436786c30d9a))) (q (q (w 0xe425585bf06ea 0x51c214809f099a 0x13943c5409f813a 0x94c4fa41bf8f22) (w 0x20f45948069117a 0x21ec43286cf0c62 0x6fc55c86cd119e 0xdd42da86c30d4e)) (q (w 0x14bc1098b8884a7 0x30ec4ed8b47075a 0x96c2a48b8f079a 0x1aec0df8ab904a6) (w 0x1b2c31886a710f6 0xdd42da86cf0d86 0x2740a384290b7e 0x72c0128b98837f)))) (q (q (q (w 0x27d449681ef07d6 0xdd45948069117a 0x253408489788427 0xc40ce849706a2) (w 0x17742118425043e 0xc24072890302b2 0xd5412c81830e4a 0x1d0c3e38069117a)) (q (w 0x12ac19b82650ee2 0x233c43286cf0c62 0x2c3c55c88c90d9a 0x1b2c35d82b51142) (w 0x94e21485b50d86 0x2ae4129825b0425 0x18c443288cf056a 0x16d436786c30d9a))) (q (q (w 0x6fc255842900c2 0x2741518147013e 0x148c1aa898c813f 0x197a0dfcbb5109a) (w 0x7bc0ce89970e7a 0x16d4367863100d2 0x27c3c6884504b6 0x51c214809d066e)) (q (w 0x27e2378520813b 0xb420a3c1090581 0x278c3d24213852e 0x94e04e85a10b3a) (w 0x2afa12cca8f15c5 0x194c07d8319098a 0xa8e361887b0d9e 0x16743df82c50f6d))))) (q (q (q (q (w 0x94c04e85b50546 0x25d460a42538c6a 0xad62f085610cde 0x1f542d082c90f45) (w 0xb143de42d184ca 0x16843d182a306f3 0x13cc13282d10b6a 0xb241638796875b)) (q (w 0x16841ba895714ba 0xeb415a8b03013a 0x2a22262c09d04a6 0x1b0c2d082a307e6) (w 0x94c1d682b50b6a 0xad458184c5013a 0x94e04e8253075a 0xb143e042a3906e))) (q (q (w 0xb2438143ad81f6 0x1f021f9c09d04a6 0x1e9c1d682c51472 0x16d436786530b42) (w 0x94c04e83f30fb2 0xa8c15a8b02875b 0x274129882b075a 0xa5c5d5409d84ca)) (q (w 0x18e12e806284a7 0xa8e26b890509b1 0x1b0a1d6c0cd0139 0x11bc49943f38eb6) (w 0x291a262c7130d16 0xc4c26285e105fa 0xe42da86c3160e 0x193c07d85e114de)))) (q (q (q (w 0x1a1c4db44c5875a 0x13161d684c5099b 0x13140ca89ed0ead 0x131632785e1075a) (w 0xd72272c3f30b69 0xe4262835d8b3a 0x13161d6864f0bc2 0x1e2a302c1830e15)) (q (w 0x1dfa319c59d17a6 0x18cc266463597a6 0xeb42da86cf0c36 0x1cb45408c2e899b) (w 0x138417c834e8c67 0x174c32585b70a6e 0x154c0ee829f0b9e 0xf4c30285b114de))) (q (q (w 0x32406f80e7099a 0x2742f08039098a 0x108a17cc64f075a 0x8842c78543164a) (w 0xbf44f684af0ba6 0xeb416782218bca 0xf4e15382f90c9e 0x8fc513832f1449)) (q (w 0x2b9c30384d8898b 0xc4c1a2848f0732 0x192c2c280fb160e 0x179417e84af0ba6) (w 0x193c2da86c3013a 0x32431a83ad0a2e 0x16d4367861b07a6 0x279421643d385f2)))))) (q (q (q (q (q (w 0x33c22b8359091f 0x46c0a2813d0196 0x25fc30e435980d2 0x3b461788b713c2) (w 0x1c4c0ba873306b2 0xa5c04e85bf0072 0x2194367861b0d8e 0x1f6c3ab86cd119e)) (q (w 0x16d436183cd0512 0x5bc5ae842286b3 0x1a0437a8093022a 0x30bc08481030302) (w 0xc1c17a88b717a2 0xaa08ac2890eae 0x93405980af0082 0x6f403181ef0dea))) (q (q (w 0x1ccc08a85dd033a 0x125c507870102ea 0x1ecc03483590936 0x8843bf87d70fbe) (w 0x18c41d68297013a 0xbe432785b50d9e 0x1872015c78107a6 0x1f14262808d022e)) (q (w 0x25940c087310de6 0x1d4c388869f02ea 0x192c2c285b90586 0x179417e84af0ba6) (w 0x2bf42e841158a2e 0x2f4430184990936 0xb0404688b70626 0x1ccc07686f5185e)))) (q (q (q (w 0x7840ba811b0302 0x1c4c03485b10512 0x1dfc3ab87b30d02 0x37c07380e5022a) (w 0x2741e9802b0192 0x21ec367861b075a 0x145c32785b50d86 0x96c5c4402b85f2)) (q (w 0xcdc34d8c78822b 0x6f6184835c822f 0x1a40f7825b1359 0x6742da86cf0c62) (w 0xeb408b81bd0bba 0xac08bc33705f2 0xd660728c78837b 0x189c292823303a1))) (q (q (w 0x280449585f90bf6 0x1c7c392825b079a 0x1a408d818301e2 0x2324361887b0c62) (w 0x186c02c86cb0d76 0x2f4c02cc5b50d9e 0x6f406480e506b2 0x130c3c082f90056)) (q (w 0x1b3c30d83ad013a 0x27dc4f0402b8b6a 0xdbc26e81dd03c2 0xf4c2fa85170f66) (w 0x12bc3bf87d705f2 0x163c2cb859306aa 0x16fc20f84250b12 0x1b344678297013a))))) (q (q (q (q (w 0xac26d864f0b6a 0x324266402b875a 0xef42e8402b8056 0x45e08b802a81e3) (w 0x324072805906b1 0x274261875b022e 0xac1d685b50d86 0x1b3446787f105f2)) (q (w 0x167433e402b8b6a 0x45e0f0814680b3 0x51e103820314dd 0x6f6015890b0759) (w 0x7da103c2c90ead 0x1cc5b782f9853a 0x139c13a855307ea 0x51c102850f14de))) (q (q (w 0x1d4a13ac5e113fa 0xd76009819b1462 0x173c325858509b1 0x9d653782750aa6) (w 0x26da0dec4e50379 0xac1d681bd058a 0x9d427e87648057 0x3344fe8147040a)) (q (w 0x109c59d85e1078e 0xac271864f013a 0x6f625b82a48057 0x163c2cb82758ba2) (w 0xbf4227841f084a 0xeb43ea802b084e 0x2f4c12943cd84ca 0x32455186cf0c36)))) (q (q (q (w 0x44c5d48831079a 0x44e13283ad0f12 0x1092129c3371165 0xc2439e85d1096e) (w 0x107c2c781830e3a 0xeb40158427089e 0xcac1328113066e 0x44e13283ad0226)) (q (w 0x16d4361875b06f1 0xeb447188310a06 0xac132811305a2 0xd5453a4113813a) (w 0xff41fb884d1346 0x10b423784a307ca 0x219446781810dea 0x3ec2da86c30d9a))) (q (q (w 0x279c17e877f0a12 0x9960158113075a 0x994168c5e5059d 0x279a132c2a70226) (w 0xeb41328af505a2 0x996153802b0226 0x1dfc28489dd17a5 0x1b3c30d8bd285a3)) (q (w 0x14ec29e85b506b6 0xbf455085d30852 0x99406482d10bca 0x2740158113075a) (w 0x10b4237816e84cb 0x1a041b3842316ba 0xccc07681030212 0x5d4399845f185e))))))) (q (q (q (q (q (q (w 0xa242da86c310ca 0x1dfc3d985090b62 0xbf417a88b715ea 0x12a4213803913ce) (w 0xeb4132809d0056 0xcae1b384be85a3 0x30bc084829d0d02 0x2bd448881750e66)) (q (w 0x12a42e485c5116e 0xa2404e85b10056 0xde6084868086b7 0x1ccc5e88be5051d) (w 0xf36213813b02ea 0x2b6c4818379185d 0xf343898b3f0e66 0x18c0f586f50382))) (q (q (w 0xa940ce81b70372 0x1b0c318886506b6 0x1a414485b50d9e 0x1dfc3d984290fbe) (w 0xeb416885e50bc2 0x99404e802b0226 0xd6e62c877e85a3 0x1cc434f88810c89)) (q (w 0x46c07680f50586 0x2b8429e820900d2 0xbf425785d30b72 0x14242da86cf0c36) (w 0x30bc45b846a81eb 0x5d408d873301da 0x1ecc38980690512 0x16d4367861b01ea)))) (q (q (q (w 0x3d6064835b0a12 0x29cc15785c3097d 0xb04157c2a10626 0x1ccc361810910f6) (w 0xa240f081750b6a 0x1a0438984290b62 0x3d42f285e10f66 0xb4406f80e701ca)) (q (w 0xac08983ad0952 0x1d4a07ac265013a 0xeb413280f510ea 0x14c462d84de81eb) (w 0x9962548c150a16 0x31ca129c25301e9 0x6fa168c3ad0612 0x30bc14e80ed091e))) (q (q (w 0xa240c187090e4a 0x1aec63c817b05a2 0x1b343658865119e 0x99421485b50d86) (w 0xc24129809d0056 0x44c07a83ad116e 0x9960dc832a837f 0x1df445482890c65)) (q (w 0x6c0d787088657 0x16c414489110306 0x1714132817b05a2 0xc2445b81bf0b92) (w 0xac07a83ad0952 0xd420d7c253013a 0x230c54089111416 0x82439685b90662))))) (q (q (q (q (w 0xcac45485b10512 0x27401584a90efa 0x240c0848684837f 0x60c5e887250582) (w 0x1f1c3a185b10512 0x7bc0f5825b0382 0x18c40df806902f6 0x6dc0dc85b50d9e)) (q (w 0x2a842ee8429033a 0xcdc1d68253035e 0x274015811301ea 0x6fe14f83ac835f) (w 0x11ac0f082af051d 0x3b452287110e12 0xd64034811b0306 0x1b0c30d887b02f6))) (q (q (w 0x2a8421485b50d9e 0x3240728253037e 0xeb42548427035e 0x274015811301ea) (w 0x65439e8604835f 0x3d419b83ad035e 0x2bc02b8bd881eb 0x1bd4133809305f2)) (q (w 0x22dc10289b50302 0xd5417a830915ea 0x21b411e81f6835f 0x6fe102820912ca) (w 0x162c146828b0d02 0x3fc0d7873284a7 0x1b0c3668865119e 0xb1413a87b31546)))) (q (q (q (w 0x2f24254850d17fa 0x7da07fc2070592 0x2cbc37a805710a2 0x1ccc30d86bb0302) (w 0x2a8c19186cf0d96 0x7642d887b30566 0x1a0438989b50b32 0x32406f80e50832)) (q (w 0x2bbc30c825301fe 0x79c26182070fbe 0x2f245fe8759056a 0x12ec2918b750592) (w 0xeb428684a90366 0x274015811301ea 0x16d40c18ab481ff 0x31cc184875b0d86))) (q (q (w 0x6fc1a641af8612 0x6fe2c5828d0516 0xb1416b81af04e9 0x44c15a80ff084e) (w 0xeb40d98bc9037e 0x3d4286875917fa 0x6be04e802b0952 0xc6415981830e49)) (q (w 0x31cc06481e70986 0xad40d780e5058a 0xac08980f5075a 0xd72089c0ff013a) (w 0x3fc089866f045a 0xac07a850d084e 0x178c3f0402b813a 0x3d601587f6813b)))))) (q (q (q (q (q (w 0x211c42b8c371155 0xac32c40ff813a 0x6be2fb863c8227 0x20cc0dfc1850e4d) (w 0x3d401c802b040f 0x94c63f80fe84a7 0x60c3f040ff8056 0x26a43e482c304a7)) (q (w 0x13ac07a80390e4e 0xac4238793107e 0x195418a85d884eb 0x2d1c1f583e90a4e) (w 0x1ad437189db0ad2 0x15245c786a70d56 0x1f8448d885704b6 0x213c41f8793108e))) (q (q (w 0x9d42f285e10ffe 0x29ba07fc02b01fe 0xe406642758aa6 0x20cc07f802b037e) (w 0x3f40df428f8056 0x3d401588330bda 0xc241ab40f5851e 0x62439340fd81ca)) (q (w 0x44c3d7802b01fa 0x20cc14780f5013a 0x63c62e40f58056 0xc4c42a860281fb) (w 0x219c43d861d0d32 0x2f4c3a28613098a 0xb0c3e480fb02ea 0x1c9c3c987750fc2)))) (q (q (q (w 0xac32580cd0072 0x31ba089c5cf0b0a 0x7845fa8c2f00aa 0xcdc0bd82cf0e8a) (w 0x192c2c289650226 0xa6c40085d30b9e 0x32406f80e7053e 0x15601580cd084e)) (q (w 0x94a089cb250a85 0x145c07a80550442 0x3fc06680390e4e 0x94c39340558056) (w 0x33401580390313 0x312428e422181fe 0x33411082fd0586 0x15601580ff00aa))) (q (q (w 0x3340c18a0f0e4d 0x1542f287e101fe 0x146202ac02b01ea 0x10fa07ac84b07da) (w 0x1ea2110c4070896 0x167c40742538b42 0xa6e2a88986851f 0xabe2d98923051d)) (q (w 0x41c32b8ac5051d 0x1f0c40f82af021e 0xbdc0c3428f909e 0x16744078839055f) (w 0x1214240884f0b3e 0x212a147c81f051e 0x140c3c7884311c6 0x210a159c50909e6))))) (q (q (q (q (w 0x70426381eb121e 0x1a422482c106de 0x14c43a0878f021a 0x11bc23b8313058a) (w 0x1aec4f785d901ea 0x1b2c31886a710f6 0xacc2da86cf0d86 0x214c4078839080e)) (q (w 0x213c2cd859f0b3a 0xa2440f85b30a36 0x1f0c1478253105a 0x70c3914253909e) (w 0xace2d38794851f 0x2d4215ac48911e5 0x9ec10442d18a0e 0x16142c5895a85af))) (q (q (w 0x1f4401587d285f3 0xcc644689ae8657 0xd662db8893135d 0x112c1adc5a10f41) (w 0x16dc44983590056 0xac4d743598942 0xac595435d86b6 0xde40c1871a86f3)) (q (w 0x16dc1ae84af0656 0xcc43e8435d86b2 0xd7422587190306 0xcc625085b706b2) (w 0x16621acc2470669 0x1baa1aec1990336 0x1bd21bcc18b02f6 0xde61bc873302f2)))) (q (q (q (w 0x8221d6c5b715c9 0x174a1e6c32713f6 0xf3429c83d38602 0x4bc0618449070e) (w 0x10141d68011017e 0x10342d9839d0742 0x30c1e68386817f 0x30e1d08011025e)) (q (w 0x30c09882dd13d1 0xe7421c8b4b064e 0x2fc55485b70b66 0x179454c84a10946) (w 0x41c57240bf8902 0x2a642db80bf0892 0x1794240840d0b66 0x24c4308c4c817f))) (q (q (w 0x187c14c8ab28187 0xe1c06184050d3a 0x4340b88449009a 0xe741d0812d065a) (w 0x2fa096c40d0b66 0x2a642db812d156e 0xd7424085e50946 0x2fe20685b30b6e)) (q (w 0x4b63cf80610f41 0x1e84097c5a11049 0x16840964131911a 0x18433f42998056) (w 0x16dc09842dd8056 0x2a42098c0bf0bca 0x1014061835d921a 0x11f4251874507ca)))))))) (q (q (q (q (q (q (q (w 0x13dc42b88ab08de 0x211c07f8a6d00d2 0xe8419e8775102a 0x1842e782f1073a) (w 0x17942db888d019a 0x1e4a061c1e70262 0xa6406183ad858e 0x16dc05f888d0262)) (q (w 0xac3d740bf8bca 0x3fc48c40c38f3e 0xb1c16180cd0186 0xa662ba80c28263) (w 0x1d141f283d706b9 0x1a4237847d0946 0x246c42388571156 0x172c1808643064e))) (q (q (w 0x2adc1d68a6d0b9e 0xb0c06682990056 0x179416380bf0262 0xbdc3f785148263) (w 0x171c3fe811d0686 0x163416380bf0602 0x4762c785e50586 0x12c41a28c230e09)) (q (w 0x14f44238857064e 0xac08e85d31542 0x15d42f282c3019a 0x47609882c30186) (w 0x47416189190185 0x47416180cd01fe 0xac3ba40c3858e 0x206a061c0c30eba)))) (q (q (q (w 0x4763d080ff8b56 0x101c2258ac51725 0x2c940bf83a48263 0x112c0c381310606) (w 0x179400b875f0eba 0x179422586b68263 0x30c161887d023a 0xb0c4d78814823b)) (q (w 0x250c24287e88533 0x2094203844b158a 0x8845ab87b48603 0x112c56287e9090a) (w 0xc021aec5b3080e 0x179405f835d06b6 0xb0c098811d0532 0x200205fc0c3017e))) (q (q (w 0x167c41240c38b3e 0x2fc1618c46823b 0x13840cb81a48263 0x167c09841a58952) (w 0x18408e40bf817e 0x2042098c999023b 0x176214cc82100c2 0x167c3e443019106)) (q (w 0xd762cf87ae86b7 0x641d2834d030d 0xff45a48811002a 0xf362d68814875b) (w 0x26ba22fc5a10d65 0x16144ca446b8b3e 0x2dea24cc5cb091f 0x41c1a644c589de))))) (q (q (q (q (w 0x2fd416044cd821e 0x17b42e944df8512 0x7fc101828689cb 0x13ae17b841c89cf) (w 0x2a2a28cc50f17b5 0x41c063451d81ca 0x10fa292c40f0522 0x10fa293c58b0b2e)) (q (w 0x19e22a1c34f06a2 0x1a1434186a511c6 0x166c35984f30a12 0x154e2d085b51546) (w 0x19fa2e1c59b0d05 0x1843dc45c58b3e 0x167c19545c98f76 0x17de1f8854e8beb))) (q (q (w 0x2022198c4830661 0x1e1a2fcc0610056 0x66c26e46038dfe 0xac0964607832e) (w 0x14c453e412d8f42 0x187e17b836a8c33 0x66c0cb801313bd 0xb742cd87788c4f)) (q (w 0xb9c23f46358ebe 0xc0618085b485cf 0x12fa23fc53b097d 0x18e60cd81950a62) (w 0x10fa31ec3f10ce5 0x159a24ac49508de 0xf441c346438a56 0x66c0ca8876870f)))) (q (q (q (w 0x19162cd88008337 0x32408c896713e5 0x1d3c17d8a608233 0x66433f8abd0b42) (w 0x340c78757032a 0x191e2cf8013002e 0x1dd20d7c1af04c1 0x148435246478c8e)) (q (w 0x3400b86448c9f 0x198e3bc865f8026 0x2e42339c31f0bb1 0x17642bb831f0642) (w 0x3400b80c28cfb 0x129a343c75d0026 0x44c368469987fa 0x5fc17b41138ba6))) (q (q (w 0x112c0c3811312a6 0x1d5c4a282a501d6 0x6640fe85610c0a 0x191c3b08201032a) (w 0x200416e86970b7e 0x3ae0098017001a 0x3ac2f281830d01 0x4c00d86470ec2)) (q (w 0x3ae331800d002e 0x191c3b0851d0d0d 0x34400863501d6 0xb02075c013002e) (w 0x44e2d9810d065a 0x4c40080eb08bd 0x25e2075c017001a 0x13843524199821a)))))) (q (q (q (q (q (w 0xac42a385490382 0x3b4086869f0bb2 0xd441a783530892 0x30c33f41fd81d6) (w 0x3ac1a681870187 0x18162d786a48403 0x2d4a31ac5a50cfd 0xe7c1d18201031e)) (q (w 0xab2323c0eb0736 0x112c2e2464d8c9a 0x61c33f468796a6 0x79c0c682608d37) (w 0x12e40fc85150c7e 0x159c41d8523041e 0x15841f68b510cfa 0xe8c1a3865706a6))) (q (q (w 0x3ac1cd839f069a 0x1aec361887b0a92 0x1a9427685b50d96 0x11c623a84711002) (w 0x16cc34f831f0642 0x98223ac6470b5e 0x18fc4fa839300ca 0x83c0c881f90796)) (q (w 0xc7c2b3808b0766 0x1b3446785490642 0x13b42da86cb0d76 0xfa4173408b88aa) (w 0xc8c22a808b07d6 0xe7c23a86868117 0x2004075839b0746 0x46c1c484c683f3)))) (q (q (q (w 0xb243594261882e 0x1a9c34d826101ae 0x22c33c861b0bfe 0x1b3c36286c316a6) (w 0x195c551847102ee 0x268c213834d068e 0xe6c1d1839f0c8e 0x20042768321063e)) (q (w 0x1a7c2d786a50a92 0x7e422080ed0b66 0x22e23780eb069e 0x1b0c04585af0c9d) (w 0x16bc35284ed0b6a 0x8842e2408b9002 0xe7c1a78b53090e 0x22c075839b0746))) (q (q (w 0x12520fcc3230e56 0x1244209841508a2 0x98408c867e84c3 0x3ac1a8834f0236) (w 0x1824367861b0116 0x1b3446787f907da 0x6aa08cc8010aa6 0x24b40f58255004a)) (q (w 0x46415480f701de 0x12ac1a38657063e 0x1fe436786310ca6 0x154c36688cf00d2) (w 0xb0c22f40f79002 0xe8c1cf86471346 0x1a7c40080eb0736 0x112c21040f781ee))))) (q (q (q (q (w 0x35c16186b28233 0x35e06481190cfe 0x57422484870e55 0x1a7c06b811b01da) (w 0x186c07b8b5303f2 0x19e403485530d9e 0xd34271850d1002 0x191c4d18351069e)) (q (w 0x3ac1cd83a3073e 0x90c2ae40d78116 0x2cf207bc4dd09ae 0xd4c1a780f701ae) (w 0x3ac1cf808b0ac2 0x466161869e81af 0xe7c32382c91345 0x57607583a30736))) (q (q (w 0x3b4361809f0891 0xd3c40081770b6a 0x13c4075808b06a2 0x35c352815d0cf2) (w 0xe7c32389a30232 0x117c075839b0746 0xe6c1d1839f0db2 0x1c5c2ed408b81d6)) (q (w 0x35e2d28682813f 0x1dba08cc5c31001 0x16bc26b81fd09c6 0x151c2a4872b0d4a) (w 0x176c2ec846f08ee 0x2d4c045834f06a6 0xe7c1cd88010402 0x1a92045c0eb0746)))) (q (q (q (w 0x158427184ed01ee 0x3ac1cf834f06a6 0x57640084ed0c0a 0x16d4361887b0115) (w 0x1a0a045c15d1002 0xb742e1415d8c6a 0x12fc10e894882ef 0x8544b841ab96b6)) (q (w 0x22c0bb882083f3 0x3ac1d1839b073e 0x121456741fd9002 0x8562408ace8403) (w 0xdf42cc84610031 0x142c4a7421d8952 0x99416185dd097a 0x12a416283670372))) (q (q (w 0xa7447f84be8487 0x163c2048c3484c3 0x2054150829d0846 0xb92154c061019a) (w 0x216a173caff0816 0xbdc15443478b4a 0x16dc10481a50aae 0xaa62d887750b72)) (q (w 0x78426e84b30ba1 0x12a415489111002 0x16c414e81b70372 0x137a154c1b3059e) (w 0x1d121c4c77517a2 0x20040f083891152 0x20921d9c5b10372 0x30121e5c7e11152))))))) (q (q (q (q (q (q (w 0x163407844158bce 0xa6e1be829a81e3 0xf5e05983d70151 0x1572210c5330971) (w 0xb8c559445583f6 0xa4448881d70412 0x75e2d781071326 0xa461ed83df0881)) (q (w 0x31a22fc069143d 0xdf449d44718b22 0x14245c444758b5e 0xea61d4835e88ef) (w 0x56224ac5e50d6d 0x12fc1b48033006e 0x1fb226fc5d10b1a 0x122c17b44ed8902))) (q (q (w 0x2ec2c284628b23 0x101c44784ed0902 0x107c54b81a701d2 0x10922e1c40d0896) (w 0xfdc46945d986c2 0x92405145ff87fa 0x18d654b86b28c0b 0x294c08581050a85)) (q (w 0x191e00480e88c7f 0x127a327c7f30881 0x434491465787ca 0x166c3d8467d8b66) (w 0x1a6e09288d28d0f 0x1fd2096c12d0d0d 0x107a34ec26d130a 0x1acc27584ed0172)))) (q (q (q (w 0x11d43bd8b610eb2 0x1f9c28485af0952 0x138c203844b09f2 0x110c22d85988d57) (w 0x101c20f80b9017a 0xa6a05ec4a90b5e 0x14cc5d7429b8b5e 0xa6c46986b785ee)) (q (w 0x2d843ac86b3017a 0x140c254877b0f5a 0x1f3c27184f90a12 0x1b8e0be872e8da3) (w 0x11c423146eb820a 0x106c17b848b0256 0x2ecc343412b880e 0x106c09586e28837))) (q (q (w 0x1bac14d84f309fa 0x138c5b087590d66 0x140c3d685090ef6 0x1b443f384f90952) (w 0x11c435587a288e3 0x107c54b8be088e3 0x11d427584ed042a 0xa5227cc5af080e)) (q (w 0x1dcc2cc855d0406 0x2b3c1c1845b09c2 0x18d42d7840700a6 0x13ac2548407017a) (w 0x12343714053880e 0x1e8c029837d087e 0x14e2d7840709f2 0x5f4397810d0599))))) (q (q (q (q (w 0x1ff214ac44b0f46 0x260c1dc84e108aa 0x24b221fc4a9015e 0x10fc1268ae716d6) (w 0x37407186b3011a 0x1234469807d0846 0x1c3c14a84490916 0xd540be81850e5e)) (q (w 0x23643fc86f106de 0x18c446786bb0a9e 0x2a8c36786cd0d96 0x11c4203877b00d2) (w 0x1e8c1f684a90b5e 0xa563d680530896 0x16bc2198ad309b9 0x234a219c50d0952))) (q (q (w 0x8414983a7114e 0x17bc26c8661040a 0x15dc02f805b0a8e 0x1b2c46786bb0726) (w 0x11c4209879b0d9a 0x2d43d683ed0956 0x148c5e381b106de 0x11241be812b0972)) (q (w 0x1cbc08284070b5e 0x112c3d1843302fa 0x14c5b087590d66 0x16d414a850d0952) (w 0x414095402188e2 0x14c435872e80a7 0x12ac22587a30836 0x21ec14d85610986)))) (q (q (q (w 0x75c3cb85b50d86 0x2efc5b087590d66 0x1d3c25480210a16 0xbdc20d405b88e2) (w 0x130c255805b017a 0x1d64359829b0ac2 0x12a4010850b16c2 0x2dfc2cd86d680b7)) (q (w 0x142c2b084a90956 0x1e8a05ac05b0042 0x112c029812b8dc6 0x14d425c82f7017a) (w 0x142c14d84a9016a 0x12ac20d40538042 0x18da05ac5610986 0x19cc334820d13ae))) (q (q (w 0xdec0f681eb0f2e 0xf140e081e10a8e 0xe44426896f09ae 0x1acc01e838300d2) (w 0x233c05a835506ce 0x1b0c366863110f6 0x109c3d485b50d9e 0x142c25485af0986)) (q (w 0x8402d877b00a6 0x16cc224402188e2 0xf843024053821a 0x17442b785ce80b7) (w 0x122c24688d2816b 0x75e08286b2817b 0x1db20f5c5e30d39 0x2302102c26b0126)))))) (q (q (q (q (q (w 0x142c14d42938bc6 0x8d611a85da852b 0x16d214dc3831561 0x38c2a6437b9106) (w 0x75e08581d6878b 0x101c20e83610f9d 0x179c61843e18f5e 0xdfc45d88d28837)) (q (w 0x2f4085844115d2 0x101c1e2817d0e5e 0x191a219c3e1111e 0x2e04231443f8022) (w 0x10cc48b44f9883a 0x120424288d28867 0x1bc42ff8b9a89fb 0x1e8c0ba872f0302))) (q (q (w 0x1e8c09d85c30866 0x2994220454d8866 0x1cbc191886e8a9f 0x1104200810b0f5a) (w 0xe34032836f0de2 0x1b3443d88cf072a 0x127c1f285b50d86 0x10743d3879706aa)) (q (w 0xf1456785af0b66 0x1e8c27e854d0e1e 0x11c444783e10866 0x5aa1f0c4070f5e) (w 0x2344e381d3179a 0xcbc0b841d38216 0x63c3cc82ef0126 0x1e8c3a789f31136)))) (q (q (q (w 0x10ce1e283e10896 0x54c13e815f0151 0x75c0c780770f32 0xf8422587a30866) (w 0x57e3a781d3078a 0x27e4378817d0e5e 0xe341b7839500ae 0x1b34467884d0ef6)) (q (w 0x11c422587a30b6a 0x1e8c48b83e10f5e 0x18520e9c3e10896 0x74a219c3e10896) (w 0x1a6c0b541d393fe 0x57c085808d06fe 0x19437881d3078a 0x1e8c0be872f00ae))) (q (q (w 0x10cc38783e10896 0x1ec53d86b280cb 0x5c40908881138e 0x22ec469809502d6) (w 0x1bc4224827d0b0a 0x634076836f0f32 0x19408d8393031e 0x1b3c30d84070e9e)) (q (w 0x1b340be872f119e 0x1e8c3d784710b6a 0x10cc38783e10896 0x5c418982aa80cb) (w 0x1e9c46981c9012a 0x1e5c2c285af1176 0x1bc407680530892 0x27d40c6811b06de))))) (q (q (q (q (w 0x1c3c032877b00d2 0x101c0be872f0866 0x233c367861b0ca6 0x112c3d185b50d9a) (w 0x1961f087af08e2 0x9e4440807b1425 0x5c41f1812306b2 0x16cc21d843702d6)) (q (w 0x15c055415f812a 0x3b40eb811b00ee 0xaae52c82d683a7 0xdfc359807714ce) (w 0x5ac22481210246 0x1d3c04a815f03a6 0x16d4367861b080e 0x57e1f087af08e2))) (q (q (w 0x30ca0e9c1d302d5 0x24c1e2820900f6 0x22ec2dd81d3011a 0x1d3c0af88d3024a) (w 0x16d4367861b080e 0x1eb41f287af08e2 0x1941f786f107da 0x245c1f0844b0f46)) (q (w 0x1b8c1f0844b0f46 0x1961f0844b0f46 0x1dc61983d711a5 0x32413e81850e1e) (w 0x5f439781d700da 0xf8422587a300ca 0x74e0f885b482bf 0x634378815f0599)))) (q (q (q (w 0x14c3cb81d30f32 0x3b421c817d0e5e 0x11c422587a3080e 0x1a6a0afc3e10f5e) (w 0x74e0b8816d012a 0x220403d82ff02b1 0x1e64397870f03a6 0x1d3c0c7817d030a)) (q (w 0x194064818d0de2 0x57c1f0844b0f46 0x1e64181868680cb 0x57e03e818f02b2) (w 0x4aa0e9c0210f9d 0x1eb2095c3e10896 0x2ba0ebc7a710de 0xc4c0eb83ff0556))) (q (q (w 0x2340b581710246 0x75e03e874f0216 0x21ec0eb83c502bd 0x1e8c23885b50d86) (w 0x1c3c1f087af0896 0x4ac0e980650866 0x63437840658f5e 0xf8422587a300ca)) (q (w 0x112c0be87a280cb 0x2964177412b87c2 0x1d3c1e2807d02b2 0x74e04680ae82bf) (w 0x1f41ff828302be 0xf14177815482bf 0x1d3c046809302ca 0x218417788da83af))))))))) (q (q (q (q (q (q (q (q (w 0x31f42e841f184d6 0x1ac4c182cd0bd2 0x5640b383c5068a 0x7c40eb80a902ae) (w 0x843d341678e9e 0x1ec42d189350f4a 0x2bc1dc81670a96 0x57c3d681d703e2)) (q (w 0x6143cc870f00fa 0x4ac39780bd031e 0x1bc42da86c310f6 0x1942378435031a) (w 0x112c3d787a308e2 0x27ca010c74f07c2 0xb84215406586ce 0x4ae123855c817b))) (q (q (w 0xce01983bf06d1 0x2dc20afc59b102d 0x307a0b3c8610652 0x151c5b541d78382) (w 0x9ae12d89db03da 0x1c6a155c8eb0235 0x1e41e142d781a2 0x167c42d407986c6)) (q (w 0xbfe15e85fc85c3 0xd6625481b71839 0x252c1dfc2470581 0x1b7a1e2c5b103ba) (w 0x103c00884a90eee 0x31414e8c1c87c3 0x102c2c7800b0952 0xf8426c40c5881e)))) (q (q (q (w 0x12a42d880c5056e 0xf860838384818b 0x1b7c26c82c107b6 0x3142cc82e30022) (w 0xfbe2d884a90512 0xbfc06f82a1115d 0x16c406282e507de 0x37c1ac40c58952)) (q (w 0x6dc25d8225054a 0xa2425481dd0412 0xbfe06280170016 0xa8425d85350255) (w 0x2e41e282c10412 0xf6c06280170512 0x12a417f84d90dbe 0x89415243598b62))) (q (q (w 0x25b21f7c1b70976 0x257c42d43ff8b36 0x8241f083c48857 0x13641ed835907de) (w 0x5c06282ff0dbe 0xa2425485b10022 0x824208897c818b 0x22bc29a83a1054a)) (q (w 0x240dc84bb070a 0x22dc63180b485ff 0x1441c083c50aba 0x16c40f086df09b2) (w 0x2d625487490512 0x2d433f80610d2d 0x18643b840b5818a 0x209a1acc19501d6))))) (q (q (q (q (w 0x166c51a43db8b36 0xd643bc43e18586 0x155c1c286de86b3 0xa9445b81dd1296) (w 0x2d400481b9115e 0x10ac05ac2890952 0x8221f0c3e106b2 0xfbc152854505ea)) (q (w 0x12f425d88af06ca 0x7841a781b905fe 0x136426b894b032e 0x31414484a90b62) (w 0x6dc45783ee832f 0x127217fc2890952 0xda425c856f0ae2 0x16642088459073a))) (q (q (w 0xb0422683e105c6 0x78436f8051128e 0x31414484a90b62 0x2d4062815d032e) (w 0x12720aec2ff0412 0x15c42cc800f08b2 0x151416f85510ade 0xd9415283e1089a)) (q (w 0x6e425e84bb115e 0x12a42d8820902ba 0xbfc05a81970512 0x1b7c0288384816b) (w 0x2d40ee8557078a 0x2d60cb82890952 0x2d605a865f06b1 0x102417b84210029)))) (q (q (q (w 0x14416082e30b32 0x82414484d5070a 0x189c254899314f2 0x5762a885b1016a) (w 0x65e0f081b90231 0xd6625e88fd0699 0x7841ac8531032d 0x12a4062815d09ba)) (q (w 0x12e42d880b50c4e 0x13740f0835913ee 0x189c06284a902ba 0xd620aec5b1016a) (w 0x135c0f0834f0372 0x189c06284a909b2 0x1a120cbc5b1016a 0xd640dc83e183fa))) (q (q (w 0x1441e2894687df 0x12a41f781e10dbe 0x2d431380c50512 0x65c0ae81970b62) (w 0x14244668552816b 0x25bc0e080691002 0x6cc0dc8679069e 0x3141ac83ef033a)) (q (w 0x2e9a0aec4a9016a 0x65e0348509155a 0x1dd40cb82c50cf1 0x181c25e836f06aa) (w 0x3140ae800d032a 0x2e720aec5b10952 0x15121acc5b10706 0x12ec00782f50aa2)))))) (q (q (q (q (q (w 0xdc4fb8365054a 0x35a1e2c4a9069a 0x22c33f86850a62 0xf1425e84b90372) (w 0x77417f8209114e 0x16c426e84d70c0e 0xd640ae80c50512 0x151206bc4a9016a)) (q (w 0x16640ee8c010b8e 0x3c453840d0412 0x12ec4578365054a 0xbfc1a781b9097a) (w 0x57406282890b62 0x35c1be84a906b2 0x66c56c40c5816a 0x574062800d032a))) (q (q (w 0x2d625480b506b2 0x2162062c0eb0ee1 0x14ec2de40d78b36 0x14920aec39d05c6) (w 0x167c42b41958542 0xbfe05a850b0337 0x11fa1acc40d1195 0x204a1e2c00f06ca)) (q (w 0xbfe05a850b05fe 0x1c9a1e2c1b90789 0x60c3a282eb02a2 0x19d432e817b0676) (w 0x1e4c12d80690722 0xd54019859f0fc2 0x108661f87e082a3 0x96c1e1807d0de9)))) (q (q (q (w 0x10ce4fa8b8907ca 0x1bba21ac3fd0161 0x23ac1c983f10866 0x1b3431888cf086a) (w 0x139421085b50d9e 0x8242fe8245026a 0xa74150889717a2 0x54425f819d036e)) (q (w 0x14ec037831305c6 0x641618ab30b32 0xf140458107081e 0xa2425485b106b2) (w 0x142c062850d09c6 0xe0c05a84d306de 0xe4a0a8c2ff06fa 0x10ce1f888eb1412))) (q (q (w 0x10cc161818b0fc1 0x10d6070803a8867 0x103c559815d0b31 0x1d3421a808b020e) (w 0x18c40f7819d097e 0x16d40cb86cf06aa 0x1bbc37a806904b6 0x12a403884330e0a)) (q (w 0xdbc28684e30512 0x142c26982c30706 0x16f2038c5b1016a 0x36c2fe8599024e) (w 0x12a42d88107081e 0x166c3f141278512 0xe745e8887282bb 0x2844439443380fa))))) (q (q (q (q (w 0x38415283050866 0x1f4093834f0372 0x31414485b100e2 0xe0c05a84d30a16) (w 0x167c0c44071873a 0x54403882c3024f 0xd9425f407185fe 0x253c25f43658372)) (q (w 0x16d447286cc8867 0x128c1f28189086b 0xc3a21bc5eb060a 0x110c228843702a6) (w 0xde221bc2c30572 0x10d41f28439815a 0x7ec10b80a30312 0x10dc5088153061e))) (q (q (w 0x1664152846108b6 0xd54019802d006e 0x3c25f88a7081a 0xa2425485b10372) (w 0x134c1b7850b09c6 0xb0c1be8383016a 0x12fa051c15100e2 0xda4207821d032a)) (q (w 0x12a42d880a30116 0x1c417f83830512 0x65606d81268147 0xd3c21ac0e1024d) (w 0x12cc4a782a5032a 0xa2403882c30146 0xe0c05a850b018a 0x18841d4407182a2)))) (q (q (q (w 0x27d40128211035a 0x18c4467833b08ee 0x16d436786cd0cba 0x1f44189825b032e) (w 0xa5c08382c31566 0xf140af40a38512 0xfa4330860d08a6 0x233c4fa83a907d6)) (q (w 0x12ac0cb85b50d9a 0xd3c00e87e50952 0x1c43c288150146 0xe0c1be825305fe) (w 0x138c25582a7084e 0xdbc28580c50a1a 0x10ba038c0b509a6 0x941d486670996))) (q (q (w 0x2194467847713ea 0x1b3c36186cd0c62 0x28e12d81970b6a 0xdbc05182c30fa1) (w 0x1e1440a88070fca 0x2d428684e30956 0xc242de415180e2 0x10d415282df024e)) (q (w 0xe84062834f0372 0x10ca0cac051070a 0x10820d6c29d0612 0x65408182118b3e) (w 0xe141d080c10b32 0x142c14484a900a2 0xb0c03885b1016a 0x6b415240c182a2))))))) (q (q (q (q (q (q (w 0xe641b4812701b6 0x6560058011070a 0x86c11380a90e09 0x1f843a283890316) (w 0x16c405a84d30796 0x120c0b542ff8586 0x167c17f442f824a 0x3841a7804d008e)) (q (w 0x5441618195024e 0x314254828900e2 0x2092026c0b50a16 0x16f217fc787032e) (w 0x166417182ff00c2 0xd541b4839d0822 0xdbc070804d097e 0x65409380c10582))) (q (q (w 0x134c03881510586 0x2d4285850d0b62 0x1d12026c4a90512 0x2f442cf81958796) (w 0x49c02682a5060a 0xb0c038850b018a 0x134c06082c102a2 0x13614485b1016a)) (q (w 0x1340db8bd10421 0x54416180c10582 0x142c06284d30512 0x204a026c5b1016a) (w 0x142c02680718336 0x40c1a7404d816a 0x6dc5e882c100a2 0x35a060c2890372)))) (q (q (q (w 0x215c02680d78056 0x142c41180b50a16 0x96c4c74151816a 0x1b0c32e887b0676) (w 0xccc61f85b50d9e 0x9640ca419b8626 0x3b4161836f09c6 0x16c405a84d30582)) (q (w 0x4dc0b741958512 0x40c1a78367035a 0xe641d083dd032a 0xb0421e8051070a) (w 0xa2425482030336 0x16c4026850d09c6 0x2d428580c509a6 0x6520cdc2eb02a2))) (q (q (w 0xe64121834f0206 0xb0414f8051070a 0x134c2d8804d0512 0x142c062819b116e) (w 0x227419d4195816a 0x196c1c841ad8b6a 0x6b43c980690676 0x6b412d8c78835b)) (q (w 0x6dc11284bf06aa 0x65418982db0412 0x12a4175819b11be 0x3141b7850d09c6) (w 0x6560a880b50a16 0x66e015859b0f29 0x12ac0cd8ab90145 0x2d41b7850d09c6))))) (q (q (q (q (w 0x28e0a8804d0826 0x16c416180c10841 0x2d428580c509a6 0xa940728c5e8183) (w 0x65405180c10337 0x2722051c04d0512 0x744002803f0306 0x188c30885690466)) (q (w 0x12fc33086670a46 0x27d40ce80250752 0x233c35d892d1712 0x1b34365861b0c62) (w 0x1a41aa85b50d9e 0x1e1c41282ff04b6 0x130c25582a70146 0x143427182970952))) (q (q (w 0x2d4026841306de 0xcac0ae400582a2 0x104c16180050fc2 0xd842114005809a) (w 0x41c57f821d007f 0x101c5278065069e 0x16c402680050706 0x2d428580c50512)) (q (w 0xfe203803e800b 0xc2c29e82c309c9 0x12340d285bd026a 0x112c01f801907be) (w 0xb9c4a0844908c2 0x2d4285810715fe 0xa242038599000a 0x1a1201fc5b10952)))) (q (q (q (w 0xf7c095404d8116 0x78422484e11566 0x192045c5b1021e 0x37c01f40a381ce) (w 0x101c04580a3009a 0x2d428582890952 0xc1c152403f800a 0x7741df404d836e)) (q (w 0xa242d88209034a 0x1405a850b018a 0x22c02685bc8117 0xa2457f82e708c2) (w 0x12a42d8891101be 0x128c1f2884c8147 0x108c26d8355089e 0x102c2de85eb08b6))) (q (q (w 0x1b3446782df01be 0x16dc5ba80188183 0x1e1c4948632826b 0x2c14480c102a3) (w 0x21ec06282df0412 0x2cfc39940c18d86 0x1b0c43280c10fa6 0x3042da84208183)) (q (w 0x3141048557026a 0xb0c00282bd09c2 0x143401f80a30206 0xb7c05a84e30a16) (w 0xa7425485b11222 0x88c52f80ac8183 0x1bc06081fb042e 0xaf4270805b0016)))))) (q (q (q (q (q (w 0x4400284a90b62 0x28c08182c306f2 0x16e05a850b0a1a 0x28e15284b50845) (w 0x2d4205828900b6 0xe842ae405b81be 0xd340f084e10b7a 0xc14112826104ca)) (q (w 0x7ec0ff81b7054a 0x31414484a90b62 0x16c00280b50a16 0xe5403481508183) (w 0x128c43d88cf07ca 0x113c2da86c30d9a 0x108c20f824306aa 0x8242de839d08b6))) (q (q (w 0xfc062850d09c6 0x16c425482890b32 0x2d428585eb02ba 0x40c16f80a28207) (w 0x12a41448599016a 0xa242cc80c10b62 0x108a051c5b10952 0x694104855705ee)) (q (w 0x28c2db85b9009a 0x1405a850b018a 0x16c425482890b32 0x2dd42ab86d88147) (w 0x13415481a50412 0x12a42d885b70b72 0x1428580c50512 0x40e05a803f104a)))) (q (q (q (w 0xe743a282430711 0x69426885bd02f6 0x4d605a80050b62 0x108440081e10711) (w 0x4d416f82a50372 0x28c3f081030182 0x12a4144859900b6 0x58425140a38b62)) (q (w 0x29a456183788183 0xee4212844f0182 0xc3c2f5894f0e9a 0xf145ba899a8183) (w 0x31414e84bf0182 0x209a060c40905ee 0x1f4a081c59b1152 0x1b0c4328103167e))) (q (q (w 0x4543a141038b6a 0x18c4081872d0e66 0x10842e885b50d9e 0x6e425983510212) (w 0x155c06082a5033a 0x16c40d2808b0412 0x143427182890952 0x1405a850b018a)) (q (w 0x28c2c7805b007e 0xac2cd87468183 0x17d40ae41158e72 0xfc08a817b026b) (w 0xbcc62f41518842 0x1f8414483b3054a 0x30402d803f104a 0x6960c18728832b))))) (q (q (q (q (w 0xac15282f30b36 0x45e2d88116835b 0x6b43c38b691045 0x16c416081c102ba) (w 0x15c2048399078a 0x14340dc83c10076 0x16d43678631007e 0xa2408b835104ca)) (q (w 0x142c06280a300b6 0x2d427183610952 0x28e101855c8077 0x16c427083990a16) (w 0x57605a80050952 0x142c0ae84550181 0x13841618399016a 0x57600284a90b62))) (q (q (w 0x5720d6c1b70a7d 0x6545e8803b057a 0x31416180c102a2 0xd840d680b50a16) (w 0xf0421c403b8952 0xb0c15084bf0772 0x2b9c08480430092 0x78427080a30116)) (q (w 0x16c401d80e70736 0x1405a850b018a 0xd840d6839900b6 0x4d43f0403b8952) (w 0xaa445b819a8147 0x31416180050512 0x2d4285803f104a 0x63c2518832826b)))) (q (q (q (w 0xf5418081350bd6 0xb0c051812b07be 0x142c2718313048e 0x16c40f084e10a8e) (w 0x2d401f80050952 0xc0418e81148147 0x1c2208ac547187e 0x138c08a413582f6)) (q (w 0xfc00284a909c2 0x7840518117016a 0x1cca08ac2890b62 0x4543f085f50206) (w 0x45c05a803f09c6 0xfe14480a30586 0xa9429e82f50181 0x6e413282430586))) (q (q (w 0xec01f83e101ce 0x2d428582890952 0x167c409403b80b6 0x138409582c0807f) (w 0xbcc182808a80b7 0x30601d89608147 0x2bca081c59f0f09 0x4562da86cf0c36)) (q (w 0x45e06d80e107c1 0x31c0db858f0d41 0xa240518121054a 0x31e05a850b018a) (w 0x1082093c1271029 0x30401d8127018e 0xe2421040c78586 0x6e40db83e103c2)))))))) (q (q (q (q (w 0xb0c05a850b0b62 0xa940518188824f 0x30414480c7024e 0x58459540a38586) (w 0x63c382883300ee 0x1d140868bf50316 0x142c0c485eb02f6 0x30416187e10076)) (q (w 0x12fa051c0a3016a 0x15a405585230066 0x45c2a380430092 0xf940ce872709c2) (w 0x2e240c187050382 0x1aec2fb892b04d6 0x46c30b862d0ce2 0x215c12d84a901da))) (q (q (w 0x126064879300d2 0xe64057836903f1 0xe242ae8a5f00f6 0x45c0f0808d09c2) (w 0x1d143938c2f01c2 0x62c0bd81830e0a 0x3043f080a30092 0x138c14484a90b62)) (q (w 0x1405a850d0a16 0x137a024c2c30076 0xe242ae853d0732 0x91c184817b0e8a) (w 0x78427082890582 0x267c0708117024e 0x5ec0c187450e4e 0x142c00284a90b62)))) (q (q (q (w 0x18441282c30fc2 0x2d401d88150092 0x166420781268147 0x22c17a85b9054a) (w 0x12a42d880a3009a 0x205403088250512 0x30fa051c0490076 0x18441280a3021a)) (q (w 0xb0c01d88150fc2 0x221c10440a38092 0xae409984bf0a7a 0x22dc1528117006e) (w 0xf1415e84e10aae 0x43c08683e10372 0xa2425485b106b2 0x1405a850b018a))) (q (q (w 0xc244d540378092 0x208c38d825b08ee 0x306064806101a6 0x1c6408483091229) (w 0x5ec0c186f90e6e 0x32406088130bee 0x1b3c3188289022a 0x1b2c35d86cd119e)) (q (w 0x1843c340c18b6a 0x17d406080c78f0a 0x142c27180370183 0xb0c01d80b50a1a) (w 0x30201bc0a30092 0x142c2718037020e 0xb0c01d80b50a1a 0x1bc0a30092)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,66527433572414),(2,1040457421360128181),(3,13958232730964579545593444893926244356),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940892388331790341),(16,118211795648564),(17,89464532510089730620424200),(19,62871669684270893469147278),(21,139102516093015),(25,14228693133),(27,1040457420286369943),(28,1153060607123431581),(29,1040457422299652277),(31,131955623403632),(36,1135034115059802293),(38,9335083925129450070164),(41,8191322758108935544991),(42,1139536064345866327),(44,1026900988382969977),(45,40878629220687649552298099707510833302),(48,16979255381),(49,10920981455571303825425),(50,1031442526463230085),(56,16107864176),(57,1071984270166769830),(60,8707822583874506072197),(64,76472970819332340091953300),(69,69823915529300741966889110),(78,1157564208629350464),(79,51681207705622),(80,68010157743384189075587206),(81,1040457420286369912),(90,1044962122512392373),(91,1153045214564835473),(94,860284847150874779),(95,139103321989303),(97,116558031536260),(98,1966243),(99,1139528367697362984),(102,139103724535895),(106,1477242805553758249),(107,1080981016678367319),(108,869298644079050780),(117,1335409),(120,1139535514053419196),(122,1657456611449176161),(123,74357793388417197140459718),(124,9335178533710127866013),(126,15033663553),(127,125358687567925),(128,1396163716931985415),(129,116559507824680),(137,7932969247040450379935),(139,1080963426908545158),(140,138548264091780),(142,16980295765),(143,67102467358088673296040078),(149,131957436039359),(150,117659824758836),(151,14362001461),(152,139103523487956),(154,86871888109596),(159,9445746390018349588600),(163,1153060609002528949),(165,9335052420825128099997),(175,138552693170260),(176,8227964015537009361036),(179,477898356109135971996419629198),(187,657599221734514775),(191,140752589619407),(195,123709488275652),(196,12886179960),(200,262470492037476332793527459884),(201,207263780814903),(203,66525151658025),(204,549710363957796167558068674705),(210,138548935098433),(211,810733704968315012),(213,8449626707038511014036),(214,8449626711987857039533),(215,262462633281657466569179332624),(221,810742502202318980),(222,71637304308265030409142420),(223,10469965921),(227,188022595969046),(230,13208337187765825708079),(231,65804249997893968773498326056115322921),(233,7674638255618497020039),(235,9076843046387409870887),(241,819750800968704134),(242,1035923583082487942),(245,9335137994714264248482),(248,58337201673478512206553228),(250,10469965841),(254,80273342496881),(256,74357239914028594649227399),(258,515044718680813029445344657553),(259,15033663608),(260,102266259734690),(265,12886278197),(266,74357239927539943622721671),(272,9076811516241478590662),(278,544997683157803063),(279,210013029539887),(280,508963938336628744),(282,14094960851357212065870),(287,1153027620096827559),(296,15089945617330784911409),(297,7181353014),(299,8486511172590022500448),(303,4169428079253095849992),(305,277330607695589446404865884176),(306,8707894651364685815941),(309,4103740051730515715796663179857884052315250696),(312,869296994543542434),(314,77380587593336481553752226),(316,1085473625552068770),(327,2150098843603716459575852614696964),(328,1076479072627450006),(329,1139543209829318818),(330,1085494519158989007),(332,9335034403677772824780),(333,8523368657784918950023),(337,74357719601440902302318798),(341,1261100264304328724),(343,8449622215536330580174),(345,138549739823144),(346,1013428677306998929),(357,7674561686727914750087),(360,13577312605487772336169),(362,959370085260206213),(363,963856087936049173),(364,1878035133500973082),(366,9334710100518767632471),(368,16912449621),(370,1108009767241474203),(374,869298644079460514),(375,869298643609600157),(379,1031444175731146949),(380,9113547359708362563741),(390,8412697199442136760468),(392,1135011022027219100),(394,1819512527936544812),(395,170428664832031),(403,869299743725289634),(405,9335016377178527531072),(408,77380587521267887567216724),(419,16912416853),(420,1720501509546713150),(421,1491011),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(427,68916630877785510250782868),(428,9335160511064878801074),(429,12214509622),(430,12080291892),(431,11953940565911115702276),(434,8707894651364148945029),(436,116561924366468),(437,125358017388676),(438,125358554259588),(445,25703686248),(450,117661570228358),(451,126457864577158),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(465,986377388634980484),(466,119860593524899),(468,11953940565911451246596),(470,68010121102127861117100116),(474,129661279064764051601522700),(475,1044961022799651021),(482,76473007717344430653874309),(483,125355600846953),(484,1612350795985772631),(486,14228062261),(487,508963388580560913),(489,1153060608667033773),(491,932341889620869256),(493,138552827387990),(496,131951194325124),(503,4868352778273971378819967776604294),(505,207263780839479),(511,1736829),(522,1085491219751510161),(525,1085491219751608513),(532,131952670613609),(533,16913170556),(535,8302021208909404094606),(543,98966516703367),(544,999917878962077846),(547,3121521),(555,1891562427138105370),(559,10920940922625841242148),(564,2150173130585465956269840052797468),(565,14228553849),(566,2515281262251981731506388558430236),(570,8523409190731657134287),(571,1333132013376708644),(583,1130522268155822230),(586,76472970819351584565633204),(588,77380587570805837959577750),(598,911158024905821670478988050469),(599,1139548159779283125),(600,77380587377136758519251089),(610,12101573075742046683204),(612,495453140528119846),(614,7932987261437885997188),(615,131407277514886),(621,118761551470739),(626,9335133494965008072892),(627,1080966726785761424),(629,8449590689239293116622),(630,9076811514592278274198),(636,41542878105493658759592678039093420166),(639,77380587593311188155621533),(652,626473529050466815860102471842),(654,1013428127954018461),(655,1139542110049312935),(656,227056735281246),(659,999917878962077875),(661,309519165997544756919495245870),(662,120411020501140),(663,307042076661112988414421516332),(673,609133602681357510002217107588),(674,1135039063399170220),(677,1139514613868953628),(679,812155769124159868485784698948),(684,131957436235982),(685,131957436235950),(686,131957436039342),(687,131407076245678),(694,1463706163987136516),(698,14227767349),(699,13577348635934931648592),(700,626470506182461410584500281506),(712,69219231389185426411004063),(724,12885885025),(734,138555311210682),(738,954843394345042041),(740,1139528367697477686),(742,227055460081719),(747,9482765956958927716392),(748,1031443076219510932),(750,7084396500551491420308),(751,4169432591650762768422),(759,1751936540138848260),(760,138549069316193),(761,1787965337157812228),(762,1139528366354800704),(763,61151141169389175156961632587841085457),(764,1139533859148005463),(765,1842008532686258180),(768,3837386685926659776550),(769,8412679167448890220630),(772,3514721),(773,3514641),(774,14352044320389790793794),(775,118761551708181),(781,3547417),(782,9445872475962495828130),(783,8043739796121383903364),(786,31433842382078812067364872),(789,3449129),(790,3481897),(792,3547433),(796,1139543212245418147),(797,124809201172684),(798,13245271208860653330440),(799,609136322985817104540134269060),(800,9664659465),(801,500916415587240220985275169935878724730926),(802,80273342496893),(804,2548009),(805,140754468757692),(806,231451358846998),(807,812155769124159868486388817961),(809,3547447),(810,14942340130748496445506),(811,123709958062161),(812,15301804085),(817,2064547),(818,77380587593330982787858601),(823,1139536611148849264),(824,3481929),(825,210014103363639),(827,3187055),(828,756685010740740136),(829,14610298737421724516418),(830,8302034750498370150559),(831,954843394345042004),(832,864771401797632064),(833,1134987379439861884),(836,1535784652907249672),(837,227055460081686),(839,3449175),(841,8892168410377017901201),(843,963850593599782998),(844,1153045214162165905),(847,819735405523927094),(849,210013029670967),(850,1035908187637710950),(851,3383655),(852,495453140528382039),(855,170428463505427),(856,1008886589873487968),(859,72846304058987637320040653),(861,3481969),(862,9445746394417134698655),(864,657604719426961424),(867,3449209),(868,508966136084504593),(873,68009752131199995640766599),(876,119860593524856),(878,8523364128893101547655),(882,235303072489566),(886,4787215711311954991283090314657960),(891,463918594536169494),(895,1026920227353051177),(897,126455917781094),(907,210560637919254),(922,945841504864320034458362323038),(932,9335097462319832539309),(934,138554573168781),(936,508963939410231334),(938,20871757886),(941,227054990139447),(945,170981440626743),(947,76473782543651417588211860),(948,170437120548886),(949,15302557817),(953,7969961830873688367239),(961,138553766936697),(974,16913301625),(981,14647106646730057334788),(998,633901773933556344464017268898),(1006,1008906928287907892),(1012,633901773121796015282944852148),(1013,10957874945921974403120),(1020,12101573076292473487368),(1021,9445872495206566863053),(1024,80273342496888),(1032,981901280825409620),(1040,981902380337037398),(1047,1139540463197888669),(1062,1477237857751433257),(1070,188023401332823),(1071,210013029589023),(1072,869296994543485073),(1074,3383639),(1075,3383607),(1076,154485544902678),(1079,210014305050686),(1080,1787965339640979460),(1081,8043492071200085131404),(1084,138003206545556),(1085,3383679),(1087,12101951383609444933640),(1088,869299742987010207),(1090,227059285286982),(1092,1153060609002873020),(1093,262470492037476332793191841836),(1094,1153060609606557877),(1097,1153060609606459549),(1098,13208364209916567019561),(1100,1153060609002676412),(1101,4401810305995681375456423547379846),(1103,1139532766213980314),(1105,227053513662502),(1106,53332152926263),(1107,9076816018191838306482),(1109,62129319952471),(1110,3449161),(1111,8560320698774942154901),(1112,53330005245983),(1114,76171182117838041390874820),(1115,1139514621721690274),(1116,64079746868077093224218708),(1118,12101532543345400250409),(1119,1139514621251829917),(1122,3514711),(1123,2810167),(1127,3514697),(1128,549700692219197857197899096214),(1130,25637150830),(1131,12101573072442370629640),(1132,1477242806694625321),(1135,851279847053607069),(1139,71333560125763489279221905),(1140,12886179937),(1141,11275468809),(1142,9335097462319832473764),(1144,170427993604127),(1146,2433305),(1147,6653185011820738078370788583153672),(1148,1585329197751713884),(1149,14315123807345938309124),(1150,8560320698775009263749),(1152,125358553669716),(1153,959370085394522259),(1155,7674638263315883761806),(1156,8892267487367984693388),(1161,959367336615452819),(1162,524943402037294886083166781524),(1166,5838921759),(1167,986391683158745236),(1168,999886538451083406),(1169,9076811516241478590614),(1170,13614165527149926465544),(1171,972895731307806868),(1173,1333122667527872550),(1174,1333127615330197542),(1176,12101573076290661130248),(1178,210014305050718),(1179,9445818456959042117839),(1180,846771848238760081),(1182,1013428127954141332),(1183,9076811514592278274246),(1184,972895730301067411),(1187,131957435981998),(1191,1135039063399170237),(1192,13577312604388730921008),(1193,1153045214363582679),(1194,12618586375094706823190),(1195,544992735355519031),(1196,207264250781718),(1197,75564874335441879278280861),(1198,846779544954445972),(1200,16913170553),(1202,9076843046387410083975),(1204,1477242804748230673),(1205,9445872500154570481852),(1206,14228103288),(1207,8892371100950437871782),(1209,139104060334268),(1211,86869472370743),(1212,549700692145365843257385468049),(1213,1080943079768596521),(1216,8855391997672062066729),(1217,792725353370058887),(1218,1139516821281816738),(1220,8855301925678172479529),(1221,1130533264211607716),(1224,139104060145843),(1230,1139531116677685405),(1231,968373436358566035),(1232,15301804117),(1234,869296994543140880),(1235,106115019767862),(1240,8191322747111201710215),(1244,125357211459648),(1245,64987621932496274090868764),(1246,1720435537305067551),(1248,125358687854678),(1249,972894631594729629),(1250,1004420928095117432),(1253,117112081784853),(1254,20804198431),(1255,1153027620096835647),(1256,8412674679793524318365),(1257,968361341193584760),(1258,15301845112),(1259,25635987503),(1260,170428262178854),(1262,18858582120),(1264,475422778704764485921533329460),(1269,8191286718314182787217),(1270,9445872482560035291284),(1273,118211795779732),(1274,1477237857751449641),(1275,108312969494662),(1281,19932323944),(1282,76170185763930494244798588),(1283,67103426624814251014062222),(1286,968391031027835037),(1290,14228062309),(1291,9335115446478148223133),(1292,227053312335894),(1293,292766964819296278),(1294,68010121088617062100770900),(1296,9445818439365111021713),(1297,16912416869),(1300,170980568129567),(1301,72544367733973661022273695),(1302,8301967182756440096913),(1303,1134993975838253151),(1306,15033958520),(1307,6287809447624055307756440889163798),(1309,153941627289608),(1310,14610298741271156064322),(1311,207262103035942),(1312,9076798001593969721415),(1313,70126220933327874010955926),(1314,959366236432547868),(1316,8892267488467496321164),(1317,77380587593335930254393517),(1318,29058588703),(1319,7859209291242790887558),(1320,609136625549358428175966994566),(1322,923341288241266833),(1323,7674638264415529607308),(1324,8892267488468435869836),(1325,6493970066010503446663),(1329,130307430326404),(1331,936845489248256133),(1334,1153060609606951141),(1335,9445872508948314439842),(1336,126455112474729),(1337,626473226191597407327640371359),(1338,120410819035284),(1340,8892375604550803300525),(1343,1062977070912282820),(1347,131957302001805),(1349,123709488275604),(1350,1477242807164370961),(1351,227054990180374),(1352,3837386685927330594824),(1353,188022327394359),(1354,9224480049372071608498),(1355,118761551708293),(1357,56630687752233),(1358,170430141308983),(1359,210014103412791),(1360,1139543212245655740),(1361,25233924209),(1362,170434436251703),(1363,1153054010859307153),(1364,1139543211977195665),(1365,8301967182757513912470),(1367,8892253978219175354504),(1369,7932955736241568268438),(1371,1153060609606557853),(1374,10940022881),(1376,9335137994716411764893),(1377,923324245609709713),(1378,123709488275589),(1379,1139548160047816892),(1380,887312491222302853),(1381,9076770979996205965462),(1382,1720437186975244343),(1383,9076798002144061571207),(1384,8191327264457945768071),(1386,74357461301979076927676551),(1387,9335137996365948010660),(1390,1139543212782297220),(1391,74357129229057803783684231),(1395,131957436039345),(1397,869294244422172820),(1398,8855504633849214902420),(1400,77380587593332633128935592),(1404,936828446616649777),(1405,1139543212715155613),(1408,981889732597473426),(1409,131956831363177),(1412,227055661408311),(1413,188022998622230),(1414,170981642264638),(1416,62568921720526025079791752),(1417,1585329197751697495),(1418,138003005079700),(1419,1008872294812803159),(1420,999917878961578119),(1421,626473226191561373581543989405),(1422,74357498236005668643004591),(1423,9335137996365679403184),(1425,1153060607526084765),(1426,1153060606586691772),(1427,123158187737117),(1428,188023401275411),(1429,1153045214564892884),(1431,1261055728110698504),(1432,188022797295635),(1433,188023401275414),(1434,16913301628),(1435,2064612),(1436,210014103412795),(1440,125359358943328),(1441,15302656096),(1442,138553498476640),(1446,124808865546388),(1450,262470492037476332790507159556),(1453,130303739011220),(1455,74357498236005668642668679),(1457,210014304714799),(1458,1022421581635739802),(1463,117661570228361),(1465,210013029621815),(1467,89464975227449398050234376),(1468,24764162152),(1470,116561924366485),(1476,1333122667527872548),(1482,126457663250575),(1485,1013428127954239647),(1487,9335083949869669654692),(1488,59847953106111429574983815),(1491,25233924137),(1492,1157564208629153856),(1498,111225344855152482161532969),(1501,1135026966690889852),(1504,981897982156013608),(1505,111225344864159681416372293),(1506,59243416400319521383055493),(1509,6494042131301458346120),(1511,76470978287233507569860753),(1512,860288145685758111),(1513,1261055728110870548),(1515,9445872513896116764834),(1518,9298172442926566744188),(1519,76470978332271153245298836),(1521,1008912431550562358),(1527,1139543211977195727),(1528,1157557610485874752),(1529,77380144655278989490208930),(1530,824246153117728888),(1532,85769960726549),(1533,13577744987886713684072),(1536,74357830281905344559308966),(1537,1013429776952729720),(1539,1013432525396369528),(1540,1139543211977072799),(1541,1153051811836051661),(1543,53332152950839),(1544,9664659553),(1545,74357719601440902302277839),(1546,1139548160853319905),(1549,609139043400997663483308130470),(1555,9664659521),(1556,5866771765802279403640),(1558,9298240007364928577684),(1559,8523220018653901873302),(1560,1153054010859258061),(1561,986375740105851020),(1565,13577348635934797389872),(1566,72241841050086835198615702),(1567,10604183617),(1569,77378373745322217581068447),(1570,6862963503626974257287),(1575,8412724196295184293984),(1576,74357793388417197140197542),(1583,10469965889),(1584,139104060399804),(1586,67102135271651103913197710),(1587,9445872502350774812829),(1593,100066027642934),(1595,123156577132584),(1597,9445872508947844579485),(1598,1130507972356915350),(1599,15033368641),(1601,508963386433019926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7046178a2b09c1 0x24b439b880907ca 0x96c0bd818f04d6 0x167c2d8881300d2) (w 0x1b3c3188289089a 0x17d42da86cb0d76 0x2c940d640c1818e 0x12140458019060e)) (q (w 0x112422885b9092e 0xd6420789410b32 0xb0c05180370182 0x142c28680050076) (w 0xa2402480b509c6 0x16a063c5b10952 0xd641e283e103c2 0xb0c05180370182))) (q (q (w 0x142c28680050076 0xa2402480b509c6 0x16e06385b10952 0xb02069c1b7173d) (w 0xa242a384d111aa 0x16d4361887b0b62 0x28c05a84e3006e 0x7b44bd8988822b)) (q (w 0xfdc056412780d2 0x62c37740ad812a 0x4cc05681270efe 0x45c017802905d2) (w 0xa9415b808b050a 0xf842e881b90a7a 0x7040ee81e1116e 0x1b3c318811509c2)))) (q (q (q (w 0x1214224858f0b6a 0xdc0608359018a 0x1401d82c30146 0x2d4271850b0a1a) (w 0x16c425482890092 0x2f5a014c05b018e 0x123c14884e103ba 0x16c01485ed08a2)) (q (w 0x28c01b80c1018a 0x1434002803b0586 0x12405a84e30a16 0x12e2002c5b10952) (w 0x169c42d402985ee 0x20540308824806f 0x1d742bc876a8077 0x12606680610056))) (q (q (w 0x139c143823b140d 0x22e2a083d280b7 0x19ba051c12302dd 0x18e406240ad81d6) (w 0x306243867c816b 0x1f32063c40d0429 0x178c27f40ad815a 0x4561fb83ac81d7)) (q (w 0x18fa093c5850a31 0x13dc45e41338b5e 0x57627783c882a3 0x117a0cac5e315e1) (w 0x13bc548419b89ee 0x776072835683a3 0x17da0e7c507039d 0x13cc42441f983ce))))) (q (q (q (q (w 0x84624184a28407 0xf8210ac50310b1 0x4940908217801e 0x88e2848794843b) (w 0x89640d80611015 0x1ba119c30902b1 0x55a005c00b0022 0xcbc44082ef00f6)) (q (w 0x8ee2f085d28023 0x2922121c4870941 0xac40642598802 0x254c08a426180c2) (w 0x1474381426b894e 0x91c2ad4285901a 0x42c1bf817107c6 0x45c03b8232850f))) (q (q (w 0x127a148c99f07c2 0x211a14ec3f7090a 0xa12154c81d04c2 0xa1642382a90b3e) (w 0xaa63ca802b0f09 0xaf61c983a90721 0xac216dc3190ded 0xaf2158c92d0c92)) (q (w 0x13c44a842e38ada 0xba61b3893c85cf 0x217a17ac18d0e0d 0xb8217fc747145e) (w 0xd8c21243018b4a 0xc3e13d8692860f 0x242218ec50913e9 0x100424f433b80f6)))) (q (q (q (w 0x1e7c010812c86af 0x2fca010c7af06ba 0x83c0d7412d8bc6 0x2e520d7c5670ad6) (w 0x167c403420f87ba 0xbb6176802086b3 0x16041ec84e10a25 0x208412383f517de)) (q (w 0x16dc136823f025a 0x29bc0a385370b0a 0x174c25788890c96 0x51e16482fd0ebe) (w 0x821aec2c90041 0x37c502437985fa 0xe4e16187ca8713 0x521d4ca030335))) (q (q (w 0x20d2100c0c70402 0x1a43ca42f585ea 0x216421388f6875b 0x16d41d686cd119e) (w 0x1ca407288350446 0x1fe41aa8a0c8767 0x1ca41d683b3104e 0x16d436688cf10b2)) (q (w 0x2c21d6c8350446 0x135c02580450ae6 0x12a42d7896f14a2 0x267c2f843b38a16) (w 0x741d983830d06 0x8be1178262803b 0x21241d48b770342 0xa9c429805d003a)))))) (q (q (q (q (q (w 0x2dcc3678631014a 0x1b0c2e6882710f6 0x1e542b082230b6a 0x2ddc106822e803b) (w 0x1a45b988530752 0xf9c33b823480bb 0xdbc15e831d0cc2 0x1a402e88490766)) (q (w 0x104c2e68827003a 0x18c42b080a5054e 0x233c361887b0d9e 0x1e5411185b50d9a) (w 0x6e447e401d8956 0x142c1d983830d06 0x2764131405d8952 0x2ddc10681cd045f))) (q (q (w 0x17442481c90752 0x28bc413899f00d2 0x1a9c3ce801d08e6 0x1b3c36186530c62) (w 0x158414183450b6a 0xcdc17a80a5075a 0x20d406c82a710a6 0x1e541c982230e52)) (q (w 0x1de444082fe803b 0x12a42858a7880bb 0x63449c8706814b 0x16d4361887b00ba) (w 0x88c1c98835003a 0x7639480e501b2 0x16d41898193104d 0x155c125405d8a3a)))) (q (q (q (w 0x1f4047801503be 0x7e413287070d06 0x18c43ca81dd0952 0x1aec36688cf0d9e) (w 0x240c11185b50d96 0x1d3442c8155024a 0x218410480e502b2 0x21240fc870700f6)) (q (w 0x5643bc88591906 0x1b3c318805d01f6 0x1b2c35d86cd119e 0x77409182230b6a) (w 0x209c48e874702aa 0x3943ca83930a3a 0x23e06c8729003a 0x48c0478bf117e5))) (q (q (w 0x1de419b891d0e8e 0x147441380e502aa 0x364394801d00ba 0x254a00ec3930446) (w 0x5d43a3405d8896 0x2a6c413408f803a 0x21644ac8aa28327 0x1adc3c141cd81f6)) (q (w 0xff4251846f039a 0x64c42488271776 0x8d624480b68327 0x740c08707011e) (w 0x2f4c4e5839484c7 0x1b3c366861b119e 0x128c1f285b500d2 0x98c0c984090906))))) (q (q (q (q (w 0xe4c1118827011e 0x740c087070f2a 0x88e18f82d88327 0x88c0e781010be5) (w 0x32c067813d0286 0x194c30d86bb17a6 0x1b14365847b08f2 0x2e9c0e688590d9e)) (q (w 0x200c42981930bce 0x209c00e87950726 0x7360c288348327 0x12820c9c01d0326) (w 0x16bc10781710682 0x121c22589230882 0x1a0c1c482e884c7 0x1e0c13181050216))) (q (q (w 0x740478193039a 0x53452c401d90b6 0x202a047c09302de 0x12720c9c02b0b3e) (w 0x1b4c05841cd8bc2 0x2204051426387ee 0x1a02051c86104ee 0xc0215ec4db152e)) (q (w 0x3741f042d980c2 0x21c451e40dd81c6 0xbd651489cc85d3 0xbfe01580611025) (w 0x82180c2c30041 0xbfc42c43898b42 0xb0e161838885ff 0x20321c9c59f0e31)))) (q (q (q (w 0xbbc4ae43958b3e 0x202213cc26d04f2 0x98440e42ef8b3e 0xea62fc881884c3) (w 0x5c20c9c1931035 0x5ec39d43ad80a2 0xb5448181fc8767 0x9743f5806283fb)) (q (w 0xa6e085829a877f 0xf1638c80610e35 0x24021e4c6ff0041 0x237c0ac43cb8b4a) (w 0x1c6407088b887a7 0xa3406f82a487b3 0xf7e43d8a9e87bb 0x2b9c2ae8249015d))) (q (q (w 0x165c20c81bc87cf 0x102612d8a1a837b 0x2c405582190111 0x2ae00a82168113) (w 0x2aa10bc6031031 0x1dc20240ab8032 0x26004821d02a6 0xd3210cca4d0dcd)) (q (w 0x107454b84630176 0x103e30688fa843b 0x1046396817b0efd 0x10662db84f9083d) (w 0x16f2210c2fb0041 0xca44ad42df85be 0x26f217dc2fb0516 0x166c3c942198432))))))) (q (q (q (q (q (q (w 0x166c2cf82a88867 0x1f44c181fc8553 0x10de1548786886b 0x10e65388295078d) (w 0x241c0548047070d 0xe22054c20f00f6 0x30cc1864387949e 0x1dc4f9806506c6)) (q (w 0x40e0818792861b 0x821b1c3df0d85 0x39401043898a3a 0x7361fd81cc87bf) (w 0x2f0208fc08d023d 0xa34010443b891a 0x39607283d2851b 0xcd42f5897300a5))) (q (q (w 0x2fec4094335889a 0x179402484a5068a 0x11bc18985d50752 0x3ec21682ad1616) (w 0x194c2cf8427089a 0x1aec36188650d9e 0x11ac17e85b50d96 0xb2406642fd8056)) (q (w 0xdd427989568593 0x1f452c88be87a7 0x302410888111132 0x10f63ae84010bc2) (w 0x9dc48381630021 0x150419a40119102 0x2bc0238239017a 0x45c0b181230596)))) (q (q (q (w 0x84184823302ae 0x125c03e875d0022 0x1428b8a428023 0xf8c36e8c3d03c2) (w 0xa441bf810b050e 0x444088095089a 0x126c24b85750042 0x23408581710bca)) (q (w 0x267408a82910946 0x2872008c43d090e 0x4422640bd87fa 0x45c48a40118042) (w 0x128c243844c83c3 0x20542d080108473 0x1459787b88023 0x1cc36785170c36))) (q (q (w 0x1ac5b780451546 0x78406482cb00ae 0x203406683090466 0x1f41f388151156) (w 0x121c05e80ab100e 0x10f4409846f0906 0x203213bc011056a 0x4ac3dc84e107a6)) (q (w 0x5bc5398051009e 0x31840468a87085e 0x8418481e102ae 0x16dc15a843d0eba) (w 0x16244ce8807102a 0x2f4092889f0b26 0x168413b8011093e 0xc140104011902a))))) (q (q (q (q (w 0x786152802080a3 0x82074c29701d1 0x36c01040e181c2 0x37e06f802081b7) (w 0x8213bc29f0041 0xa8401040e781ce 0xa7e1628020850f 0x82144c2890041)) (q (w 0xbcc010428b8516 0x6ce0d980208543 0x820dbc1b70041 0xa5c16641b98372) (w 0x6ee14b81ba854b 0x8215ac3090041 0x237c01042c59126 0xbce14b8310859b))) (q (q (w 0x82182c9a70041 0x267c01043099386 0xf9e50680208623 0x82217c5dd0041) (w 0x136c010443d93a2 0x36606c80208887 0x82226c9ed0041 0x291401044538a3e)) (q (w 0x11664dd802088ab 0x8222dcaeb0041 0x2b04010445f911a 0x118e591802088c3) (w 0x8201cc0390041 0x3e4010446b949e 0x11c65f1802081f3 0x82040c0810041)))) (q (q (q (w 0xa5c06644738e92 0x11fe30e8020819b 0x1bb224ac2970929 0xa5c3f4449d852e) (w 0x7760ee8020894b 0x69a132c2650041 0xd9401041a7852e 0xfbe1f7802086cb)) (q (w 0x820d6c1ad0041 0x45c010404d809a 0xa5e14b843e822f 0x82069c0d30041) (w 0x8cc0104005800a 0xa4614880208467 0x8215ec2bd0041 0xf6401043dd87ba))) (q (q (w 0x7600e802087b3 0x820a3c1470041 0x6f401040a5814a 0x85e10b8020837b) (w 0x8213ac2750041 0x39401042fb85f6 0x87c14681e08043 0xcfc4408b01015e)) (q (w 0x396516809502d6 0x2aa21fc14707b5 0x129e2f2896b02fe 0x12be01580610e6d) (w 0x132e39b80610e71 0x134614582a103c1 0x1f82102c20505d9 0x15241b144d382f6)))))) (q (q (q (q (q (w 0x136e2f386bc89ab 0x16d226ec12107c1 0x137e0e484f5147e 0x12640680491029) (w 0x204c28282c90f09 0xbf440688150092 0x1264038815101a 0xb261bc85e31111)) (q (w 0x61a273c4f30b69 0x8ee11d8ac515ba 0xac2e480bf0655 0x1f2a278c4270bf2) (w 0x20d43a388270182 0x30419544f3902e 0x13d605f87d10e66 0x254c0bf8b250c3d))) (q (q (w 0x61c56289850bca 0x1eec3a987b30896 0x1ef227ac4f50f72 0x13cc27a87d50586) (w 0x205c2d0801c8587 0x13c43e587e3058e 0x184170401d8586 0xc842cf801c8587)) (q (w 0x76115831b064a 0x61c56584ed05ed 0x26e2170c4070896 0x11d4240841d05ee) (w 0xc6e3f084070896 0xc6c56785a10579 0x1f842d784070896 0x8e0cf80228637)))) (q (q (q (w 0xf7c3b3858f0879 0x2704412419f856a 0x10f61bc83da864b 0x220405284df1039) (w 0x206410b82f50e72 0x137e18987870ebe 0x10fe412843f1045 0x4bc3dd882309be)) (q (w 0x7ac1ed44df904a 0x85c3af843d068a 0x4bc41284df087e 0x166c383412f9046) (w 0x77e0ef8c0083d7 0x17ea10bc3010fc1 0x14ec01b43db9662 0x10e435b8bc0887b))) (q (q (w 0x150a1e3ca71078e 0x120454b841f0172 0xf1c2d784ed018e 0x101c3a58a710852) (w 0xd5c15540b98896 0x39a1e3c60f06af 0x41c33c83070b42 0x2f0442f877d021e)) (q (w 0x11bc24384850e5a 0x16d4361887b0896 0x112c1ab41078172 0x1b3c30d80ed0c1e) (w 0x112c20380b90b6a 0x12041e34107820e 0x112c20380ed020e 0x2e42da86cf0c36))))) (q (q (q (q (w 0xd5432b838c820f 0xc1e220836f083a 0x1b34467844b080e 0xd5e08380b90b6a) (w 0xe4447584150821 0x16cc42f877c871b 0xd541c6836f088a 0x11bc243872d083a)) (q (w 0x112c203810706ae 0x1b3446786c310f6 0x1c32083c0b90b6a 0x250433c80e302ea) (w 0xe0c1c343578ee6 0x1df41ab89350f1a 0x21ec225874b10be 0x1e4405c85b50d86))) (q (q (w 0x10cc3ca4357820e 0x11bc20884a10bca 0x56e225815b06ae 0x8741aa810b0a9d) (w 0x8762038585083a 0x2b3c23584190565 0xff4055821d0442 0x1d2c1558b9b07ca)) (q (w 0x121c064844b080e 0x8740768306843b 0x8762258407090e 0x186c10e815b0e59) (w 0x16d436688cf0d9e 0x101c20f81070172 0xa74377415b8896 0x56c0c38355151a)))) (q (q (q (w 0x1b3446781070f22 0x10dc22580b90b6a 0x41e245843a8173 0x31da0adc30305a9) (w 0x175c01c421d8172 0x166c3ca8aa30b42 0x226c08389b0853b 0x77439686ef06c2)) (q (w 0xd04214817d151a 0xf9c2f185d706aa 0x101c3a583090072 0xaa43c380b90f12) (w 0x166c3ca877f0606 0x87414e86cd119e 0x6143c441078b42 0x1e4c083870d0172))) (q (q (w 0x3840ac40b98206 0xfb42bb410380ee 0x7760dc844c820f 0xbea10ec1b903c1) (w 0xad42e9429d8b72 0xfdc05842a98bc2 0x14ec19f82450156 0x174c258847f0b6e)) (q (w 0xde406285e508be 0xb5c0158726848b 0x17940bf40d181a2 0xaae0c0870482ff) (w 0x1d1460384a31806 0xe841cc872702ea 0x742159c5a10bca 0x215c1f28c030c82)))))))) (q (q (q (q (q (q (q (w 0x211c3a280eb027e 0x209407d80cd123a 0xe6415985a10eea 0x5fc22585e50742) (w 0x2e20bfc5a1079a 0x172c42b8847024e 0x22c27d84e90a02 0x129436c883f14c6)) (q (w 0x2b1422589530eea 0x16841e685e5030e 0x334423412782fe 0x215c41284ef0567) (w 0x65216ac5a1024e 0x138c2f2803b0cca 0x20fc27482b2832b 0x49c16a8195104a))) (q (q (w 0x2052093c17f0b42 0xbdc24e419580c2 0x30542c6858f0b6e 0x65402a85311542) (w 0x19620cac17f104a 0x6542f2803b0cca 0x133c24c419582fe 0x1fec29b8b1f0afe)) (q (w 0x9b436c8297034e 0xa4c4a9841f0606 0x2b14203844b0476 0x5fc2f28775079a) (w 0x1d120cac5a1032a 0x15448e82711886 0x173c29d85b9104a 0x16840ca80c50ba6)))) (q (q (q (w 0x1902045c5e50116 0x184c251811b1806 0xdd44558a8f08de 0x33442b80d1108e) (w 0x16840ca85e501f6 0x20940458303073a 0x1014251408b8b42 0x22ac3a2846f0126)) (q (w 0xcf42ac824b02ea 0xdd430081c110ae 0x2a6c05c8271108e 0x3340938727108e) (w 0xbc455b85a1104a 0x2ac2db85cf130a 0x3142f2817f0116 0x129424a408b832a))) (q (q (w 0x1794045844b12a6 0x174a045c3cd02fe 0x168404540d19816 0x1241e9803a8117) (w 0xd7405c4049900e 0x9120bfc509024f 0x16e429881390016 0x116c040846316b6)) (q (w 0x1c6437c845f0ba6 0x179439b817502f2 0x1a408d80c906f2 0xefc37c400b8172) (w 0x6741f283f71026 0x11342518c090a46 0xde406888110ba6 0x2c24385e50662))))) (q (q (q (q (w 0x2e4034811b0192 0x27741ae881502fe 0x22c024881502fe 0x4e60bf85b48017) (w 0xd1413a8a4b1101 0x2e240cd824d101a 0xd7405c817f0eba 0xfd409c86cf0c62)) (q (w 0xde424380d11022 0x2c07987370662 0x22c02488150bca 0x15fc13a8512832b) (w 0x220419f85390b06 0x7b2122c35d0bca 0x4b412682d3051e 0x6a40d18245068a))) (q (q (w 0xfd4164880b032a 0x1d7440782a70696 0xcc440880ef02fe 0x18c41ae80b900d2) (w 0x121c06881390d9e 0x2c079873706f2 0x17940458049102a 0x18c256880a81df)) (q (w 0x26040fc896907e2 0x4da096c8130df2 0x394490816b0652 0x4405e8095145a) (w 0x233c35d80ef025a 0x1b3c36686cb0c62 0x34405c88110272 0x1cdc243833106ba)))) (q (q (q (w 0x5fc00580ed01e6 0x17943ae8049102a 0x304a005c08b06f2 0x154192404987aa) (w 0xd742e9853d017b 0x16dc1bc84a70896 0x3462f2808b08be 0x1224055853b0179)) (q (w 0x22041a284b100b6 0x314253844b01a2 0x16dc1bc85d30072 0x22c1ae85e508be) (w 0x2a8402a814680b7 0x17941ae805b0476 0x4ba02dc08b06f2 0x8ec550835d00aa))) (q (q (w 0x22c1bc82a70ac2 0xd7202ac00b0bca 0x5d439c40bd8116 0x22c2f280390e36) (w 0xac4bb40d180b6 0x16e005805b01a2 0x2c9422182010699 0x16c0c38ac50896)) (q (w 0x16142c78055018a 0xde42f2800b08be 0x23d4496400b8116 0xa1407681c90236) (w 0xf541e884e10892 0x215c242825d0946 0x16142c7823f0156 0x319c230864b0a76)))))) (q (q (q (q (q (w 0x179441782c508c6 0x22c034877506f2 0x26840fa80bd0172 0x21a02ac00b0e0a) (w 0x20bc1e0822703ba 0x1540648bf90466 0x22c00589a10bca 0x179424280b680ab)) (q (w 0x14ec055405580aa 0x117c2e98aa10b6e 0x22c1bc85e500aa 0x2c2cf800b1342) (w 0x15408e800a80ab 0xe401581888017 0x156098800b064a 0xac3f0819f18bd))) (q (q (w 0x1542f08131064a 0x2c3454e40558016 0x2a9a02dc8570632 0x62c218870508de) (w 0x178454e8651118a 0x211c07d837500b6 0x1f8402a80ff019a 0x15602a85a10016)) (q (w 0x1be40c180110789 0xac0bd818b0996 0x16e00580610656 0x2002030c0fb05b5) (w 0x22e05c806d00d6 0x2aca05bc0e30619 0x2f608781db0666 0x1ee2068c29f0171)))) (q (q (q (w 0x2b433240e38b3e 0x2fc3dd40ad94da 0x1d5415640e58016 0x12e025817081df) (w 0x1bec351846f1551 0x16d4361818b10f6 0x270405680b90a12 0x3943e985e10f76)) (q (w 0x3fe0d980b8815b 0x7242718a7f108d 0x1702087c1e903de 0x234614411d8db6) (w 0x2d8a096c17102da 0x140c423401d803a 0x60c09a412f89de 0x4d60c783b28263))) (q (q (w 0x1be209cc59f0e6d 0xf620a3c7050b3e 0x656084817f8b3e 0x1bf20d1c0450595) (w 0xff400441a9831e 0x1dc533825907ee 0xe4a0d9c09301c2 0xe4a0eec71b0056)) (q (w 0x166c62f40c18182 0x1ca406081dc83d3 0x317c0c180fd03d2 0x7a629c82a88183) (w 0x151c04d837f07c5 0x15a4055811707ca 0x148c2a08b5b176a 0x145a04dc99d04b6))))) (q (q (q (q (w 0x21bc14284d9000a 0xadc15d8313053e 0x14c4a3837b0b1a 0x7a424381fb0b1e) (w 0xa7c05c85050182 0x17445bc809a8403 0xa7c05c85050402 0x30424381e9056a)) (q (w 0x241c10d83348137 0x127c165808d008e 0x300c148807b0946 0xe244ce809b0e0a) (w 0xad40c58337090e 0x3040f481ff03f6 0xec1ef8bce808f 0x1340cf409b8e0a))) (q (q (w 0x167c008404d87be 0x26e04d81470023 0x1340fd818b008e 0x1c414480c103d2) (w 0xa2406081e9009a 0x121c0258ab2808f 0x20408b809b0212 0x12e0f481fb0512)) (q (w 0x6dc2c6851511d9 0x11c0258b1b000a 0xa240fd81e9009a 0x11e060818b053e) (w 0x460a380110075 0x76c0558c7d158d 0xf7c48f8bdf1556 0x2f4408482b50022)))) (q (q (q (w 0x12c0cf80108097 0x55401884dc8023 0xad408b8233085e 0x121c05e88d08097) (w 0xa2402581090022 0xd3c24380528023 0x3c14c8019002a 0x163c2db85370072)) (q (w 0x3e415485e11812 0xa7c19b80470022 0x2aa2008c0c10316 0xb74360875f090e) (w 0x3400980c50eea 0x460c58011002e 0x3840cc807b02a5 0x43409283a30142))) (q (q (w 0x40a023c4870622 0x12e096897900a2 0xb3408181a31001 0x12c603807d14b2) (w 0x12e20082890582 0x1ec19d816302ad 0x10041998bd1059a 0x1f452c8208809b)) (q (w 0x12c603833b05f2 0x20045fa812d011a 0x12e02684010206 0x24c12c807d180d) (w 0x1c620082cd011e 0x20609080db02a9 0x1c1402680710096 0x65404681688097))))))) (q (q (q (q (q (q (w 0x4ec0aa83df02fe 0x5fc0a481d2809b 0x52038c13b07be 0x19fa04dc109145a) (w 0xd341a8859f0846 0x1c40ac807d0136 0x1340928123061e 0x13604081030802)) (q (w 0x9ec0ac807102ad 0x10040268bd100f6 0xd4415f8598809b 0x18ec16f81690032) (w 0x120c0a6807d002a 0x24c12c81b30912 0xb345e8826f011e 0x1c6200828900a2))) (q (q (w 0x23e0b782b902d5 0x12c00880710099 0x82026c0c10316 0x1c61998bd10106) (w 0x304025804d03d5 0x4433180110316 0x108c17b8b368097 0x2bc11b82c10b12)) (q (w 0x1c4010816102ca 0x844055807d1586 0xf7c06282890946 0x442f580c1046a) (w 0x23a026c04b066e 0xf840928483011a 0x1341fe80090156 0x3041ef8913046a)))) (q (q (q (w 0xcdc008804b0bd6 0x23c04680468013 0x11e09284831656 0x2ac34c83fd0471) (w 0x30411a80c5008e 0xcdc008804b0bd6 0x7ac38240098012 0x260c580110012)) (q (w 0x4641580051681 0x148c5a282b509c9 0x2441983370182 0x30ec0084047831e) (w 0x2a8c36586bb008e 0xa7c05c883104b6 0x460c780091066 0x1344166830f0e69))) (q (q (w 0x24ac0ce81c103c2 0x1b0c318887b08ee 0xa241ef8ba70d9e 0x20cc3b0829f0172) (w 0x62c0d480c105de 0x440c780091066 0x11c19c8002808f 0xe0c780091066)) (q (w 0x9ec1148287179d 0x6640fd853900f6 0x1d8441982b50752 0x304001846f168a) (w 0x24419818b0352 0x95a001c011031e 0x20cc0018c4f000a 0xe14f818f0012))))) (q (q (q (q (w 0x26001859b187d 0x12bc39c83890271 0x30fc0bd80090e8e 0xe00181350262) (w 0x263dd802b0b91 0xe92008c98b0ba1 0xb3a023c481090a 0x11c220811109b6)) (q (w 0x12e153844b06c2 0x462026c3ab08d1 0x27dc1a983e115ae 0xf94025869e80e3) (w 0x233c110884d0b66 0x139c0cb86cd06de 0x138c1aa8361008e 0x142c28880b90d4a))) (q (q (w 0xf84400834d00e2 0x2fc005869e808f 0x200402385c48097 0x1de42f08c30808f) (w 0xdb41b5844b0c8a 0x11e1a683e1008e 0x11c34b81770ee9 0x1643ba4047869a)) (q (w 0x2bec3404071869a 0x11c358818f157a 0x1c41f087790a62 0x11e400859b069a) (w 0x1a0c02380b500b1 0x61435840598eea 0x6e00d86830096 0x178c00d85a10071)))) (q (q (q (w 0xe7c36c868307c2 0x6e02c839b0746 0xe7c1d1802b0db1 0x12e34180590736) (w 0x1a040c3818f0d61 0x12c34b80470036 0x11e22a83d88037 0x1ada025c48d15a1)) (q (w 0x13a435440598732 0x23e06283ee80e3 0x81204bc09704c5 0x9cc05c409b8842) (w 0x2d613e80b88143 0x2e205ec27f0171 0x143405c40c18a22 0x36e28780b8818b))) (q (q (w 0x2e2070c2c70171 0x9a405c40f98502 0x45e13380b88223 0x2e2036c06d0171) (w 0x7cc05c406b80d6 0x4960ea80b88233 0x2e2096c1d90171 0x6d405c41318362)) (q (w 0x2e60fb80b8826b 0x79209cc1e703c5 0x79c0dd414783ce 0x54e0f382ce829b) (w 0x1ba0b0c1e70a29 0x79c109406f83ce 0x5960f382a482c7 0x30a0b5c56103f1)))))) (q (q (q (q (q (w 0x3fc25e401b8036 0x5be06084bc8187 0x6a0bbc0c10185 0x1c0f6401b8c8a) (w 0x1e153834b003e 0x109c2fa82fd04c1 0x88c22b81ce803f 0x50c09e80cb0be6)) (q (w 0x5fe153834b019e 0x6563fc83af08d9 0x16e213805b0751 0x13020cfc09d1111) (w 0x160a0d1c53306c2 0x3fa0d4c0bd0bce 0x142427181a30b42 0x6c406b88228363))) (q (q (w 0x35e1b081870a06 0x141c29d803701fd 0x12a442b84b9097a 0xd84271839d00b2) (w 0x91c0b941b181ae 0x157c05d84970492 0x3a40d3857d0b06 0x1d14382807d01f2)) (q (w 0xe643f084d30316 0x2d340d480bb87f6 0xf0c09a80ff0052 0x215c1fd81a30a66) (w 0x6c4423812f09ee 0xe741cc84e301ae 0x3042c140d786c2 0xda074c0bd0bce)))) (q (q (q (w 0xda0b9c58d0b96 0x190449841a38bca 0x68c0b941a98e0a 0xf041ce83990052) (w 0x1c14320863c8363 0xf040b941b382ba 0x5cc08c84be82e7 0x68c0d883c106c2)) (q (w 0xff421e83c28233 0x3843e4417386c2 0x211c0e880fb01c3 0x211c1ba81b28347) (w 0xfec29980e88363 0xf0c08c812681d3 0x300c0d8411986c2 0x209406b839d0232))) (q (q (w 0x3a442b8361030e 0x19041f881a28233 0x37c21141a38e0a 0x1b4035801b0816) (w 0x68c05a81730166 0x4641dc853b0e9a 0x61c41280e910ae 0x2a6c18240e986c2)) (q (w 0x7c40e94119908e 0x1f2421e830082e7 0x209442380e91536 0x18a0d1c361030e) (w 0x19d42608631033a 0x1c142b081a902c2 0xc40a683008363 0x5245b28bf28063))))) (q (q (q (q (w 0x2d340178085029e 0x179c1938031097e 0xbc04181f4805f 0x6c442b83fb0786) (w 0xdd43ba80d70e0a 0x211c0748a9b0f92 0x68c1b08187104a 0xb041798146805f)) (q (w 0xc040d38345052e 0x16545a685e70506 0x130425f81610b0e 0x53408c4031817e) (w 0x1f403f83270062 0xbc1fe80790786 0x3a454d87c90346 0xd840c388250eea))) (q (q (w 0x1f462f402f908e 0x1f841b083c30063 0xb8a03cc3fd005e 0x24ac0f781cb004a) (w 0xdd4347862b1652 0x211a03fc15100d2 0x1fa041c85705ce 0x1ae4041407f915a)) (q (w 0x14cc42b825b00fe 0x12ac20980790a46 0xbc3f087ff01ae 0xd840c38825108e) (w 0x1e601787e1184e 0x2d3409a80bb01fd 0x3041e180290982 0xe741cc83fb0a66)))) (q (q (q (w 0x20e03c802f06c2 0xc60c580310e09 0x1f8205dc0d10f91 0x309a018c02f0062) (w 0xc41e140e99806 0xd8401787e101d2 0x3b44bc4031873a 0x56208cc7c908de)) (q (w 0x464599414787be 0xdd43ba8a9310ba 0x8408b8a568233 0x30fc0c587050b4e) (w 0x14ec3a6885b18be 0x1dd41ce80e90062 0xbc04180790fc2 0xa421e80c28043))) (q (q (w 0xda014c399018a 0x904270402f819a 0x2bc2c48b6f0492 0xbb41a184230166) (w 0x104057403184ee 0xbc41240418166 0xbe0108361030e 0x12a41ce83610051)) (q (w 0x244c0b9801a8053 0x11bc0d083da80f3 0x5c40e1888b072e 0x2e241698231038e) (w 0x9344d28043125a 0x10404682cb1102 0x219431687050e8a 0xf43f0818102ea))))))))) (q (q (q (q (q (q (q (q (w 0x317c39386130c2e 0x37c1ef8bd30036 0x1ffc3ba884f0192 0x1c9a041c0fb00d2) (w 0x54c21080310556 0x1dd4211859703c2 0x20e07380828063 0x5d438282cb0e89)) (q (w 0x309c3f040e98302 0x56443984210596 0x6c4b280e90e4e 0x162420581b90966) (w 0x1d3404184230062 0x20941d383990a76 0xa41ce805910ae 0x1f2425481ad01ae))) (q (q (w 0x61c010802f000a 0x447d403186c2 0x2a3411582310c1a 0x233c10481c7014e) (w 0x18bc17d88650c16 0x18c3f087450c52 0x62c12e83f102f2 0xf7c03e8b150e0a)) (q (w 0x213c2558413074e 0x16442b87ff0eea 0x35c0148069073a 0x143e480fb035a) (w 0x6740c38825005e 0x1d401084a9097e 0x61b080310786 0x10c2708ae70161)))) (q (q (q (w 0xdbc2378171009e 0x23407d8a93085a 0x18e0a2817e809f 0x1a3c30d86bb17a6) (w 0x13c34a868d0d22 0x16242058351007a 0xf41438422807b 0x5d43a288810462)) (q (w 0x317c39380850fc2 0x1dd442783990002 0xe7402c8857104a 0x6b406b802900d2) (w 0xd940c380050f92 0xc425f83c3005e 0x61b080210952 0x1f843938421028d))) (q (q (w 0xeec382818b0302 0xe7401780011806 0x8602180b08003 0x249a014c31b0fb1) (w 0x3cc077402f86ce 0x83c0b840318646 0x3114400403d8882 0x5b40b881210246)) (q (w 0x15ac1f5852e809f 0x1662a484f705ce 0x27ca03ac06b14b5 0x494600408385ee) (w 0x1a9c44a408581b6 0x6400d40a78d86 0x1ee2007c00f002a 0x563e8800b017e))))) (q (q (q (q (w 0x6606080ff0981 0x35e4248a9b0f95 0x90a06dcc31001d 0x17406d40e98896) (w 0x8a202ec44b126e 0x36e098807b0142 0x3be29e81310975 0x2aa098c251072d)) (q (w 0x104058807d0122 0xff41fb80aa8123 0x25400740ab8122 0x34009801a828f) (w 0x14f406d400d802e 0x8a41dc84028027 0x5e03d80b307ae 0x4b4035810b1741))) (q (q (w 0xef44a740b38706 0x52614588a681b7 0xad40db853d11cd 0x2024228864e829b) (w 0x5460858ade829f 0x1ae035806d07c1 0x3c00d807d00e9 0x30405c406d816e)) (q (w 0x2cc0fe40b781fe 0x4b60968b5e8167 0x2c2029c0a900a5 0x3a054caaf028e) (w 0x3e455780a907f2 0xcec2468c64828f 0x3408683f9012a 0x15541db800e82c3)))) (q (q (q (w 0x5b62c1857b0b1a 0x16420b9c0c50975 0xc2c0094179891a 0x6c01a80168027) (w 0x55c03a812100d6 0x28418581fb179e 0x66200bc00d00f6 0x34206848b00a6)) (q (w 0xfdc1fe800e806b 0x1d62f0805c80a7 0x30fc5cd899d0229 0x2860c58705102a) (w 0x7344a98937001d 0x14c40b641158bc2 0x34075412194da 0x1b9446788d882af))) (q (q (w 0x5fe08b8bca82db 0xd120ccc1850e31 0x5f43a241a1865e 0x374032801a8347) (w 0x2204588806c834f 0x267405a806b002e 0x5e00683031206 0x37400d8ac913e5)) (q (w 0x3042db812080db 0x27414980bd14da 0x27ac36c409d801a 0x2674196810d138a) (w 0x2f62d78ad4816b 0x48600580bf0f91 0x6b62408485055d 0x3a0d8c121006d)))))) (q (q (q (q (q (w 0x318450b858d163a 0x6ce00685af0ba2 0x1b408580171821 0x152410c87451206) (w 0x20cc1818857108e 0x1d140598704802f 0x215c00b817d031a 0xf3407088330606)) (q (w 0x196200bc037040e 0x5c01b8337013a 0xa9c0b24017946a 0x1e41dc899080db) (w 0x2d421a807d0226 0x2340b3806d0f92 0x1c140ad81fd13a6 0xc0c0be818d0e8a))) (q (q (w 0xdc00680171066 0x1f841e6820710ae 0x68a00bc833031e 0x81c01b800d01d6) (w 0x63c3f08833002e 0xc0c44440179066 0x1f840d8801680db 0x276006820880f3)) (q (w 0xb32059c00d1101 0x3444d40b5801a 0x3ae006886081c3 0x31ea089c00d08d5) (w 0x345ef415b801a 0x6d6006897882cb 0x13320ddc00d179d 0x3409941cb801a)))) (q (q (q (w 0x59e00681668267 0x28a0e6c00d04f1 0x3404d40a3801a 0x36006804e8137) (w 0x1e2027cc5f00f1 0x13c2d680170142 0x6b408a4017806e 0x2494168404f8896)) (q (w 0x1e628385490392 0x7b2033c06704ba 0x105a050c1c513ae 0x9ec0da41158d12) (w 0xe1201ac48b006a 0x4ac2ae8249075a 0x12602482a301ee 0x205207bc1b11065))) (q (q (w 0x2c5c423412b85b2 0x5c41280cd0242 0x13ac00086d88363 0x216c0d887e0838b) (w 0x46462f41b190ae 0xc54356820b118a 0x2094427886f02ba 0x4d45e2415d802e)) (q (w 0x4245fa80dd06ce 0x6d206ec91300d6 0x1c12009c0dd0026 0x2ce409883cf02ba) (w 0x11f43a281b10a92 0x215c455847b0caa 0x209442d80cd108e 0x3763ff884f002e))))) (q (q (q (q (w 0x22b40d4801318bd 0x11bc1ba80dd0dc2 0xec09780610f92 0x22ac23e87450362) (w 0x216c066884710ae 0x18a2009c017104a 0x82c01181b5110a 0x1ae402c82e718be)) (q (w 0x96c12f807f0e0a 0xdd416187ff00d2 0x1843e4847b08de 0x22ac23e8745025e) (w 0x209442d80cd108e 0x215c0d88013002e 0x2f0c2624013907e 0x1ab435388cf0d6a))) (q (q (w 0x152400984c707d6 0x334423812f06ea 0x5c412885710b6 0x11e445540138b56) (w 0x216c06688470026 0x4e00b882510ae 0x3ec19081c30561 0x169c0094023849e)) (q (w 0x16600085d88027 0x81a03fc4a902e5 0x1f84009812102ae 0xfd409f4037806e) (w 0x4ac41240dd8732 0x3dc01b81a28213 0x22c0a340378fc2 0x3de63f80368117)))) (q (q (q (w 0x3dc2378aa9184d 0x4be42d80370026 0x1b62098cc5f006d 0x20fa09acc070296) (w 0x15fc060854700e2 0x4d429b8b1f07f6 0x4c40ad80dd0222 0x4c07b85e10076)) (q (w 0x209442d80cd108e 0xdc61f812f002e 0x169c01b833702c6 0x2cc19e89388027) (w 0x36059800c802f 0xde42d81210fc1 0xee536858d15ad 0x1c63a3891d0f95))) (q (q (w 0x1fe2009c5a10025 0x2122012c05f004a 0xac38d405f84c2 0xfa418e40cd8e52) (w 0x2e6c3a340dd86e2 0x2fc13586f281ef 0x44622584130bca 0x61c08883551519)) (q (w 0x2a7c00587da8223 0x4be28d825310a6 0x24fa098c0e50fa5 0xf945ee831d06de) (w 0x1b0c43d801c826b 0x5600a8816803b 0xe42098c131104d 0x51e207867b0f56))))))) (q (q (q (q (q (q (w 0x159c2b483e515f1 0x2c05f87c68297 0x57605e801a82b7 0x61c56281cb05c1) (w 0x243e541638b66 0x20a405f88408013 0x4c60988818817f 0x27aa00ac0151011)) (q (w 0x54400d4173891a 0x101c17b806502f2 0x4be097882c80cb 0x247c0a8ca55001d) (w 0x152405385b48347 0x4c15a85d0814f 0x52600981488353 0x5dc17b81b1813a))) (q (q (w 0x12a40528295010a 0x20a042c0130b5e 0x4340028161006a 0x142404240358026) (w 0x692042c2150406 0x63c41a88270712 0xa84066410d8026 0x3240c1809d03c2)) (q (w 0x135c59781250b16 0x2a4c1b7838b00e6 0x19443b188c50a8e 0x1d6c36182ad0b6a) (w 0xf4c02f84a9014a 0x21a407f84270182 0x4c08680fb0632 0x15241b185b480bf)))) (q (q (q (w 0x17c116885882c3 0xfcc5d3405f821a 0x2202fc05f021a 0xc004417781a2) (w 0x434213805f034b 0x4c093405f8026 0x17c09387e2821b 0x63411741b58026)) (q (w 0x2840e4865310a6 0x66c10686c310f6 0x1b3c318806916ee 0x2fc407440a1974e) (w 0x23c43a380a1106a 0x1b3c32985610392 0xf7c0d140a1974e 0x1d1c39480d90e0e))) (q (q (w 0x4c17a8185031a 0x20d45f8805c81d3 0x284424829501d2 0x209c02f87e3010a) (w 0x14140534085836a 0x306a053c8590143 0x6c0d08a670272 0x25418880bd0146)) (q (w 0x1d1c39480d9091a 0xbd40c280e90bd2 0x16bc15384070922 0x5d407b40d98026) (w 0xe2422581350e52 0x5ac38380d9106a 0x29c42485af0952 0x1b2c31888cf0d76))))) (q (q (q (q (w 0x14142da86cf0d9a 0x17c3f1808510b2 0x21600981b5104e 0x1f8c04283010f95) (w 0xd12042c01300be 0x29e0098421039a 0x3340c08aa70e0d 0x11bc0648bf1014e)) (q (w 0x1a2c5e980b3106a 0x1b0c30d80711612 0x35c5d380a50d9e 0xc043e580fb024e) (w 0x21402f87e3084e 0x6140ca40a78026 0x37403485051626 0x28b4051802081af))) (q (q (w 0x5c5ee8489012a 0x108448f81a303fa 0x18c06640178026 0x71c06b8835002e) (w 0x214c401841300e2 0x1aec30486c70d8a 0x1b0c43281010d96 0x1b3446780dd0ca6)) (q (w 0x1b3c30d8bd30192 0x3ec09385050b6a 0x4c21383010f96 0x233c35d816b0e0e) (w 0x1b3c36686cb0c62 0x29c42c85050b6a 0x17c3f18085024e 0x171c54a40178026)))) (q (q (q (w 0x152a010c28d07ba 0x6a402780fd164e 0x2b5c2c685d106f2 0x4c07f85310182) (w 0x17b401c871c80bf 0x135439040718026 0x11c39287090536 0x1c454583890896)) (q (w 0x194c0c18317031e 0x101c20985b50d9e 0x82042c013066e 0x4b404740218026) (w 0x16bc254807f0042 0x101c07f84e31606 0x17c04280218026 0xe4474408f802e))) (q (q (w 0x28e00984910bda 0x1f52053c013024e 0x2e6a066c013024e 0x7439981af07ca) (w 0x152454680310ce6 0x61c01487df06aa 0x29c09780cd0016 0x233c361887b0056)) (q (w 0x16d436586bb0d9a 0x23c00b805f0042 0x8600980d0803b 0x63c3de838918e5) (w 0x49c3d9405f8026 0x4c00e802100be 0x23e093832a803b 0x17441bc80fd0be9)))))) (q (q (q (q (q (w 0x113c2c685930612 0x2b429880c115ae 0x5c015801d01fe 0x782053c013054e) (w 0xf7c15a83090b2e 0x26405840ad8026 0x2b4035849b022e 0xe40dd890303fa)) (q (w 0x77437d83df056a 0xac41181830316 0x1ce40c788190026 0x1b3c32980ff062e) (w 0x4c01588231546 0x5c20980a7011e 0x740bb8013003a 0xcdc0a9401d8026))) (q (q (w 0x19204cc2a7011f 0xf7c1f381e10b16 0x29e00983dd133a 0xd2c64182e90a41) (w 0x5e40ae40b1854e 0x5ca066c40706ce 0xc440d381a30216 0xa068c01307be)) (q (w 0xb9409b40d78026 0x54a06cc1690916 0x4c16480dd854e 0x4c1ef803481d3) (w 0x1bd40be873311d2 0xd607487b3031a 0xb22074c3790ba5 0x63c01a40f78026)))) (q (q (q (w 0xd600b801d01ee 0x29c1aa87f90e85 0x2c2053c01307ce 0x1fe401281070762) (w 0x67405387250a92 0x18c436180690336 0x152c17a86cd119e 0x3d40c286cf031e)) (q (w 0x14242da86cb0d76 0xd541f340258026 0x4c42287210ff2 0x87c25b81b28163) (w 0x5640538361096a 0x29e00983df07ce 0x112406cc08d01b1 0x27cc06f8459008e))) (q (q (w 0xdbc1aa80d30166 0x1c2437488d90ff2 0x12a40c680a70e4a 0x152c01280b10b5e) (w 0xbd40c2818f01ba 0x233c03484070826 0x4c28485b50d9a 0xf9c43f87c6804b)) (q (w 0x1c42023c0130602 0x11c0c280130602 0x233c03480250146 0xd428485b50d9a) (w 0x3a2012c01d002e 0x14c404c87d51752 0x35c3ee40358026 0x9402780350f7a))))) (q (q (q (q (w 0xd60098017003a 0x46c3578563000d 0x1cec07983230062 0x5ac06a86fd01a2) (w 0x1c4418834106aa 0xe2415a803907ce 0x194c03484130276 0x233c36786310c36)) (q (w 0x16d436586bb0d9a 0x52a003c0130a12 0x1ccc046884d0aca 0x2c641aa854916ee) (w 0x5d437a81ad057a 0x5ac22581870052 0x101c3ef87d50e26 0x233c367863100d2))) (q (q (w 0x16d436586bb0d9a 0xa600980070a12 0x3340cb81051481 0x16bc203835502f2) (w 0x3b406c80bc808f 0x37c073811b0036 0x4c2d784070192 0x11c06980b313e6)) (q (w 0x1cec050882b0952 0x1c740b581750dfa 0x1c014800b1062 0x186c03480170132) (w 0x1b3446786cf0c62 0x14242da86cb0d76 0x4c01a8025003a 0x4c001805e800f)))) (q (q (q (w 0x1ecc0b187d48053 0x4c23840298052 0x11c088815a808f 0x1b3446780070052) (w 0x7428485b5004a 0x54a003c035002e 0x61439c871b02ae 0x9601582a705ea)) (q (w 0xcaa014c8790351 0x94004818f0602 0x1c00b8413003a 0xf7c21240258026) (w 0x1fe40c283550e36 0x233c248844f00d2 0x208c28285b50d9a 0xac003801d004a))) (q (q (w 0x72012c013002e 0x9440c80e501ba 0x69400b802b000e 0xac00380250262) (w 0x216c003c013002e 0x76073802e802f 0x49c012c0070b51 0x2c0c4402f8026)) (q (w 0x1f2401788330712 0x4c00b80070042 0x20cc1c48c5e805f 0x4c00387e1004a) (w 0xde419b819e804b 0x4c18040358026 0x53405980d0808f 0x93438287270e8a)))))))) (q (q (q (q (q (q (w 0x1e4033818502fa 0x20cc0348379108e 0x11c3e488570242 0x5c012802f006a) (w 0x192017c013000e 0xf7c1f38311133a 0x5f43a281850e4e 0x484419802f0b5e)) (q (w 0x4c0038017004a 0x1784060803a802f 0x2ea012c01301fe 0xbe009884700c2) (w 0x68c0b2806b012d 0x2b448180e102aa 0x317c1ef8013056a 0x24740c587450e0a))) (q (q (w 0x3143e480c308e6 0x9401784a9000a 0x5c412818f1066 0x4c07f800710b6) (w 0xa2002c0070fc2 0x1092014c01307be 0xad420f81a9037a 0x54a017c01307be)) (q (w 0x1c3f0800501ae 0xf7c43c802e800b 0x20cc22781bf0026 0x1c42d80050242) (w 0x1e2cd8005802e 0x5e00984210345 0x31403f80db0979 0x4c07f80050b7e)))) (q (q (q (w 0x4c0dc88fc805f 0x76009801c806b 0x12a403f802f1859 0xf7c07f80050b7e) (w 0x49c3f0402f8026 0x190407c80b68077 0x31fa027c01300ae 0x4343f04057800e)) (q (w 0x62202bc00700ae 0x209402b8389021a 0xf202bc013000e 0xc8c3a2848713a6) (w 0x303c02b405f8626 0x1c01d80071066 0x247c04540658026 0x19e00983df07ba))) (q (q (w 0x14415688c70231 0x1c1461f8c5f00ce 0x15c00980fb0316 0x4c00380ff0632) (w 0x1704026838e80a3 0xdbc50c86d50cd6 0x2d4092804f00e6 0x2a9c033856f05d6)) (q (w 0x62c62f81830e0a 0x11bc23d84790e8a 0x148c1aa809f123a 0x211c254807f02de) (w 0x104c060831900a2 0x3fc153834b000a 0x1c02b80fb109e 0x13600980650922))))) (q (q (q (q (w 0x317c0178061108d 0xec0038057009a 0x6a017c013000e 0x524094809d03be) (w 0xf7c210808302aa 0x12a42858035014a 0xee00985af052a 0x1ec1f185570139)) (q (w 0xfdc04a81230702 0x116c0fe81590912 0x4c1ef8421002e 0x13e04c802e809b) (w 0xcec53389d30019 0x5c4e2809507f2 0x634382828314aa 0x20cc1ef88b10e8a))) (q (q (w 0x72439384210712 0xec423400d8026 0xbc02787e1001a 0x31fa006c0070e4e) (w 0x4c00387270712 0x9344e784c8802f 0x16fc03c85490bd2 0x724210850700d2)) (q (w 0x20cc01780050026 0x1f8400688570712 0x4c0038727002e 0xc4406683e6801b) (w 0xe24419817d0e8a 0x1c00688470e4e 0x20940c2800d8026 0x179c02e4017800e)))) (q (q (q (w 0xec3a888568077 0x112c0c187e100be 0xbc27b81c90986 0x20cc225801d001a) (w 0x360038825002e 0x107c0638113127d 0x211c2d78475038a 0x5c419844b001a)) (q (w 0x4c0038825080e 0x1141c08072801b 0xfe4054401780de 0x1d140c687050506) (w 0x5c607891d0fc2 0x12a42858551006a 0x3c0178a9b108e 0x124422785d90a5a))) (q (q (w 0xf7c003800d084e 0xbec4d240178026 0xc4c210858f068a 0x17a43f0818d083e) (w 0xf7c2df8c0f114a 0x1d142138491089e 0x34002801702fa 0x3a00bc013000e)) (q (w 0x2a9c2c0845d0aa2 0x56404382830802 0x1f842f3842108b6 0x2942858035009e) (w 0x3454d88470952 0x5c4198059005e 0x7600983df000e 0x102460182eb123d)))))) (q (q (q (q (w 0x17ac0c5813f0e0a 0xcdc1ef80fb0b7e 0x4c42b817b0e8a 0xab40e381908077) (w 0x19ac294865310ca 0xd5442686c90cea 0x21c1f8820b0356 0x8c43a2804d0e0a)) (q (w 0x213c153834b123a 0x215c28380fb00d2 0x10840ac874d04ca 0xf7c02c803b0fc2) (w 0x16fc00e80171066 0x2a6c42384a9000a 0x4c003802f001a 0x100404d8a20802f))) (q (q (w 0x20cc2f381810e0a 0x24743a280b3030a 0x1c9c0c187e1014a 0x3454d8847002e) (w 0x760098007005e 0x1f8400e80010835 0x1c9c0c288330306 0x28da00ec007002e)) (q (w 0x47201dc2a70696 0x11629483eb076a 0x219408081c716a9 0x136153834b10ce) (w 0x17045c485651099 0x13436a86290cd6 0x5040a28143008a 0x8c407d80cb019e)))) (q (q (q (w 0xea022c50700d2 0x19c40e3884d07d6 0x185c12a886710ca 0x1145e986250c26) (w 0x141c034823101f6 0x200402480408077 0x7841ee821b0b16 0x12ec3a6894f0a8a)) (q (w 0x604382803b033a 0x16fc01a88b506aa 0x211c2548427109e 0x1d1402c8c071536) (w 0x140c2883302ea 0x5c393801d10ae 0x4c003802f001a 0x6441058026806b))) (q (q (w 0x200415680eb011a 0x12d40f083dd0516 0x213c153834b06ce 0x71c43380350462) (w 0x26c1f5861310ca 0x1a40ba874507ca 0x1c1407d81830fc2 0x19c428386bb02d6)) (q (w 0x20cc02c86170c5a 0x1c9c00e8857030a 0x1c017800d002e 0x934013403b8026) (w 0x404031811a804f 0x22b4329861b0d7e 0x3ec33a866d119e 0x10628380690462))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8449622214986440482936),(1,12281454644),(2,15369674876),(3,15369674873),(4,963870384137904182),(5,139103321989175),(6,125908376272951),(7,14631420108),(8,9335115476716328812708),(9,53),(10,954831297166606400),(11,125908376854583),(12,8892393618947298459688),(13,9798992004),(14,132506520821815),(15,76469022671121575190200375),(16,1499176),(17,508954590340046889),(18,1139543212245655592),(19,62871669666247698128420913),(20,1139540462594072733),(21,139102516093015),(23,125908376018984),(24,7382425631),(25,14228693133),(26,1044961021926735927),(27,123703380607040),(28,1153060607123234868),(29,84935488396088490955776055),(30,69521425955105634350522518),(31,131955623403632),(32,99438318104893300926652445),(35,1581239),(37,972895730904850567),(41,123709689569425),(42,1139536065151549495),(44,8449622212786879889528),(45,1139477232621379639),(53,1080944184649654312),(54,9445872508951535820957),(58,1139543211977138389),(60,34155954870271861999345672),(64,846764151657357364),(66,626470203360638581792609673271),(68,62871669594184056575164548),(71,12214345769),(72,594277112988789783760586473607),(78,12483674284),(85,594279228977908990835833241735),(89,106115691282591),(92,8560081975006121230376),(95,8412584592953274302560),(96,132506789388328),(97,8560320698773867495464),(98,128108608659496),(106,1477242805553758249),(107,1499201),(111,117107988783156),(113,116560447348790),(115,117107988668468),(119,9335097462319832473640),(120,1139535514053419196),(127,125905154768936),(129,846763051340308532),(132,14363033720),(134,1581096),(135,49186223059744128876992497575864336392),(138,31435465893739874455027720),(143,549703412597462411641160343687),(144,139103321989240),(146,127005338427432),(147,12952436776),(149,14228062295),(153,8523395679932774604932),(163,29961965646353113760892043998733627161628708503556),(166,76473007492139706985095220),(167,6653185014238663792827059491471401),(168,8043708261025233141905),(169,12886392873),(175,138552693170260),(176,4464621029777121746999),(179,58337201659966613343051918),(181,911223011752752159998190362641),(182,4169428084752600580137),(185,7933032301282249064593),(191,6457076577863084343336),(200,262470492037476332793527459884),(201,1139536064412590180),(204,116558702321748),(216,9076816018191838199980),(219,125905692565556),(220,125905155432500),(223,10469965921),(227,188022595969046),(235,9076843046387409870887),(240,846774597487591476),(267,100613367529524),(270,8449455560355388366900),(274,1139536064413335652),(280,508963938336628744),(323,11074183220),(325,12550823988),(334,9334921798840124416052),(346,139100905775156),(353,8322211925),(356,1139543212245393460),(375,123159530381408),(378,6510010399),(383,1080932088410931287),(392,968361341596360756),(402,15302574166),(419,16912416853),(420,1720501509546713150),(421,1491011),(428,117661972242518),(429,12214509622),(431,11953940565911115702276),(433,207265324343351),(436,116561924366468),(444,139101174472756),(458,126458065264742),(484,1026874047126208553),(485,15302557821),(511,1736829),(533,16913170556),(547,3121521),(553,1139542110049198132),(555,1891562427138105370),(583,1130522268155822230),(656,227056735281246),(659,999917878962077875),(661,309519165997544756919495245870),(674,1135039063399170220),(724,12885885025),(751,4169432591650762768422),(759,1751936540138848260),(772,3514721),(781,3547417),(790,3481897),(801,500916415587240220985275169935878724730926),(806,231451358846998),(809,3547447),(824,3481929),(825,210014103363639),(839,3449175),(861,3481969),(876,119860593524856),(907,210560637919254),(934,138554573168781),(948,170437120548886),(949,15302557817),(1024,80273342496888),(1074,3383639),(1075,3383607),(1085,3383679),(1105,227053513662502),(1111,8560320698774942154901),(1127,3514697),(1131,12101573072442370629640),(1144,170427993604127),(1148,1585329197751713884),(1194,12618586375094706823190),(1200,16913170553),(1206,14228103288),(1230,1139531116677685405),(1234,869296994543140880),(1250,1004420928095117432),(1257,968361341193584760),(1258,15301845112),(1264,475422778704764485921533329460),(1274,1477237857751449641),(1290,14228062309),(1297,16912416869),(1309,153941627289608),(1338,120410819035284),(1350,1477242807164370961),(1355,118761551708293),(1357,56630687752233),(1361,25233924209),(1362,170434436251703),(1379,1139548160047816892),(1382,1720437186975244343),(1387,9335137996365948010660),(1398,8855504633849214902420),(1409,131956831363177),(1412,227055661408311),(1417,1585329197751697495),(1434,16913301628),(1440,125359358943328),(1441,15302656096),(1470,116561924366485),(1513,1261055728110870548),(1537,1013429776952729720),(1539,1013432525396369528),(1576,74357793388417197140197542),(1583,10469965889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x14a42e084470acd 0x50c2f7866106be 0x11606580cf028a 0x1aec0e386730c85) (w 0x184c30b886510f6 0xf8c2a3804517a6 0x29d4601800f012a 0x27d41aa836f06ee)) (q (w 0xa9c1a5841301aa 0x1a4118802301f6 0x6043828c070a0e 0x71c3478456808b) (w 0x33c09e8145028e 0x9c08740498196 0x4c0ce81b70966 0x151410d80ae804f))) (q (q (w 0x25401384bf0e9a 0xec3168a75001e 0xfac0248bd30c2e 0x1c14020804507ca) (w 0x12ac02c80350302 0xa9c1a585bf0826 0x2a6c42384a9109e 0x20cc3a285070462)) (q (w 0x215c0348175030a 0x1c9c0178005003a 0x1c00680fb002e 0x41fe8954804f) (w 0x159c2ea842c8003 0xd2c156831f0a56 0x1a41188023054e 0x8e07d81c70a0e)))) (q (q (q (w 0x224021876902e1 0x4603802307ca 0x1aec0b58705011a 0x219c432862d0ce2) (w 0x2f4c40086130c2e 0x9c06480df01ce 0x5d43a281851066 0x1400e88570a0e)) (q (w 0x3ec00b8727005e 0x60098007001a 0x1c00080030f91 0x1c3e482170026) (w 0xffc000c0130002 0x1600089608007 0x57a003c00112d9 0x1f4400980010592))) (q (q (w 0x360c7859f0002 0x5cc2478ac7001d 0x59c0a680b308a2 0x44ce810b0706) (w 0x204081801b011a 0x201a007c01306f2 0x1484406800f003e 0x12440c684930df2)) (q (w 0x16d436182f50e6e 0x14409810d0a0a 0x63c0cc80010fa2 0xa7200bc001001a) (w 0x87400d401d8026 0x149c076810b1476 0x235c237836f029e 0xc44228806911f2))))) (q (q (q (q (w 0x4c00088130922 0x201c0cc801306f2 0x182400280171626 0x1b3c366861b119e) (w 0x1cdc08685050b6a 0x440987d105ea 0x38c2cf800d031e 0x2df40f0400d8002)) (q (w 0x2b5c00c859501e2 0x1c42d8531056a 0x215c00080ff0182 0x5e006808f0026) (w 0x3400083471029 0x642f1806c8033 0x3442b80170fc2 0x16a200bc00d037e))) (q (q (w 0x4c0938019801a 0x9541b98190803f 0x72403c816d0bbe 0x124c382800f108e) (w 0x20542328467031a 0x1d142838069109e 0x8e000849102fa 0x4c0b8810313a5)) (q (w 0x271429d8010804f 0x12c0a84011804e 0x440dc82870036 0x534059809d0126) (w 0x45438289a506aa 0x1a440a8023031a 0x2674188801d0a0e 0x41bc817d0e8a)))) (q (q (q (w 0xf2008c01307da 0x3c4e980b3138a 0x1c1403b807b00fa 0x5f43a2818d02b2) (w 0x209400880c906f2 0x114442d88150586 0x6fc00984910002 0x1f241a5801f0032)) (q (w 0x34003800d002e 0x3600981e0800f 0xde2007c0130515 0x4c15a40118026) (w 0x660098310802f 0xf2200ec01308a5 0x4c01c401f8026 0x9e00989e08047))) (q (q (w 0x30a017c0130205 0x4c07f40358026 0x1c00082ee8027 0x216a01cc0071066) (w 0x1601c8025000a 0x9618c80f30c99 0xe04780030009 0x163a3800b0e65)) (q (w 0x56000859f0029 0xc2cd803b800e 0x1f840058346807b 0x401e88150006) (w 0x401f80038072 0x1ee2001c00310ae 0xc01ec00106b6 0x2c56687e08007)))))) (q (q (q (q (q (w 0x584001403f90b6 0xc2b08b030076 0xee00083950b36 0x1f8418c83490005) (w 0xec01c885b0016 0x6c08f80aa8083 0x640178aa500d6 0x121c0058017133a)) (q (w 0x1c14012874518be 0x1b9c37086530316 0x2c3f083190082 0xc01d856110b6) (w 0xec40a85a50072 0x3c00640258002 0x75c478400d813a 0x70445140318062))) (q (q (w 0xd8c2d7854709b2 0x3c013403b8d86 0x1bd4077817f013a 0xc401d80050fc6) (w 0x1b3432988cf151a 0x16bc2818aa30d9e 0xcc1aa810d115e 0x12ec1de8369005a)) (q (w 0xc01c80010026 0x9425480c5006a 0x4940d886d8800b 0x16bc26b84d906fa) (w 0x74092800c801f 0x314411e80b8801b 0x216c077800f001a 0xb445785af000a)))) (q (q (q (w 0x4c25d83bd06d2 0xd400185610002 0xffc01284a9018a 0x2c3f040038002) (w 0x23c001400590b6 0x1400380150007 0x166c001c0390006 0xe001800112da)) (q (w 0x2582002c00106b2 0x1c000800500b6 0xe00180010212 0x6c085811f0121) (w 0x267400b8053005e 0x16243801900d6 0x35c001c0030079 0x402387d0800f))) (q (q (w 0x1f82000c0070006 0x1c001859f008e 0x16743f040018002 0x167440a40038fae) (w 0x362cd89d4800f 0x44ea400f8002 0x40c780028027 0x7c08680011686)) (q (w 0x45a080010007 0x540018832802b 0x459a40038002 0x1f8401587e2802b) (w 0x89200bc003031e 0xb0c00b842b000e 0x3c0008003084e 0x5e2f18022800f))))) (q (q (q (q (w 0x2602380090f91 0x540158017037d 0x5c17f8856802f 0x40068003000e) (w 0x66000876a802f 0x5e00180170256 0x441f81931081 0x7608680068037)) (q (w 0x1c9c0648aed0051 0x2c24309818517a6 0x54008802b089e 0x109c00e80170ac2) (w 0x240008003000e 0x340038003084e 0x6440a40078002 0xf2c00380030586))) (q (q (w 0x45a18001000e 0xc03a881a8007 0x20f441f876b0002 0x1e00088410002) (w 0x166c00384270035 0x1674003c001107e 0x121c54b81328013 0x1a008c44b080e)) (q (w 0xc42d8075142a 0x168c00488250012 0x2442b4015800e 0x168c0034015802a) (w 0x6602a87c8802f 0x216a00ec0010042 0x54213801d002e 0x5604780090006)))) (q (q (q (w 0x543f081211445 0x1e00480070006 0x1c02380d70fc1 0x2143b540078012) (w 0x15843df88410a06 0x262ce8001000e 0xc0798717007d 0x5600387c90632)) (q (w 0x543a2800518bd 0xcdc2b0818b0e0a 0x16003800310b6 0x5ec3a280111429) (w 0x144238003107e 0xcdc0a980010012 0x14009859b000b 0x16000832501ae))) (q (q (w 0x1f5c05f800b0f7d 0x1e00084911082 0xc003859d006d 0x4c2cd8005800a) (w 0x167400d4005800a 0x1e2cd8005084e 0x1c00284270031 0x216a002c0010006)) (q (w 0x160038005001e 0x1400180d7006d 0x800d000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h12 h16 h28 h36 h44 h58 h59 h63 h64 h92 h110 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2694931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4098 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),Z2057,Z3335⟩,⟨Z290,Z1227,Z2409,Z3670⟩,⟨Z532,Z1541,(R u36 Z2663 36),Z3911⟩,⟨(R u16 (R u12 Z788 12) 16),Z1810,Z2910,Z4020⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R Z2167 u122 122),Z3495⟩,⟨(R Z349 u69 69),(R u92 Z1328 92),(R (R Z2484 u80 80) u110 110),Z3758⟩,⟨Z645,(R u63 Z1571 63),(R u101 (R u85 Z2746 85) 101),Z3954⟩,⟨Z895,(R u101 Z1895 101),(R u58 (R u57 Z2950 57) 58),Z4040⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),Z2218,Z3563⟩,⟨(R u65 Z447 65),Z1393,(R Z2593 u122 122),Z3854⟩,⟨(R u16 Z682 16),(R u92 Z1639 92),Z2799,Z3975⟩,⟨Z936,(R u101 Z1941 101),(R (R Z3182 u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u36 Z157 36),Z1203,(R u101 Z2322 101),Z3632⟩,⟨Z502,(R u85 Z1487 85),Z2646,Z3883⟩,⟨Z763,Z1755,Z2859,Z4000⟩,⟨Z982,(R u101 Z2000 101),Z3304,(R Z4076 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),Z3384⟩,⟨(R Z298 u69 69),(R u121 Z1265 121),Z2417,Z3708⟩,⟨Z555,Z1545,(R u36 Z2667 36),Z3940⟩,⟨(R u16 Z793 16),(R u36 Z1822 36),(R u121 Z2937 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4133,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,Z2188,Z3508⟩,⟨(R Z400 u80 80),Z1358,(R u121 Z2516 121),Z3787⟩,⟨Z651,Z1582,Z2767,Z3959⟩,⟨Z899,(R u37 Z1906 37),(R u58 (R u57 Z2954 57) 58),Z4044⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),Z2222,Z3572⟩,⟨Z459,(R u92 Z1431 92),(R (R Z2616 u49 49) u59 59),Z3861⟩,⟨Z702,(R u37 (R u1 Z1666 1) 37),(R u63 Z2811 63),Z3981⟩,⟨Z945,(R u37 Z1961 37),Z3199,(R Z4062 u124 124)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1215,Z2351,Z3645⟩,⟨(R Z506 u76 76),Z1496,(R u36 Z2650 36),Z3896⟩,⟨(R Z771 u80 80),(R Z1760 u100 100),(R Z2881 u64 64),Z4004⟩,⟨(R Z1010 u28 28),(R u36 Z2017 36),(R (R Z3311 u124 124) u127 127),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),Z2112,Z3420⟩,⟨Z333,(R u121 Z1277 121),Z2435,Z3721⟩,⟨(R Z559 u76 76),Z1551,Z2686,Z3945⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1842 36) u44 44),(R u121 Z2941 121),Z4030⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4137,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨(R Z404 u80 80),(R (R Z1366 u28 28) u59 59),Z2579,Z3818⟩,⟨(R Z665 u69 69),Z1591,Z2790,Z3965⟩,⟨Z922,(R u37 Z1911 37),(R u121 Z3040 121),Z4048⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4157 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3578⟩,⟨(R u12 Z471 12),(R (R u92 (R Z1446 u76 76) 92) u124 124),Z2627,Z3866⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1703 65) 101),Z2838,Z3985⟩,⟨Z962,(R u101 Z1985 101),(R (R Z3209 u110 110) u122 122),Z4068⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1219,(R u63 Z2385 63),Z3656⟩,⟨(R u12 Z516 12),Z1530,Z2654,Z3901⟩,⟨(R Z775 u80 80),(R u36 Z1770 36),Z2888,Z4010⟩,⟨(R u92 Z1029 92),(R u36 Z2030 36),Z3318,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),Z2152,Z3437⟩,⟨Z343,(R (R Z1309 u25 25) u28 28),Z2469,Z3742⟩,⟨(R u16 (R u12 Z576 12) 16),(R u63 Z1560 63),(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R (R u121 Z2945 121) u122 122),Z4035⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2205,Z3524⟩,⟨(R u65 Z434 65),(R u92 Z1373 92),(R Z2588 u122 122),Z3828⟩,⟨(R Z670 u69 69),(R u16 Z1614 16),Z2794,Z3971⟩,⟨Z929,(R u101 Z1934 101),(R u121 Z3138 121),Z4054⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4163,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1199,(R u101 Z2313 101),Z3614⟩,⟨Z484,(R (R Z1470 u25 25) u61 61),Z2642,Z3875⟩,⟨(R (R Z723 u80 80) u110 110),(R u36 Z1724 36),(R Z2853 u127 127),Z3991⟩,⟨Z972,(R u101 Z1995 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4072⟩⟩,⟨⟨Z286,Z1223,(R u63 Z2394 63),Z3663⟩,⟨(R u12 Z521 12),Z1537,Z2658,Z3907⟩,⟨(R u16 (R u12 Z782 12) 16),Z1785,Z2906,Z4014⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2047,Z3325,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4099,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1066 85),(R Z2058 u100 100),Z3337⟩,⟨Z293,Z1228,Z2412,Z3677⟩,⟨Z550,Z1542,(R u36 Z2664 36),Z3914⟩,⟨(R u16 (R u12 Z789 12) 16),Z1811,Z2911,Z4021⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4129,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R (R Z2168 u110 110) u122 122),Z3498⟩,⟨(R Z352 u69 69),Z1331,(R (R Z2485 u80 80) u110 110),Z3762⟩,⟨Z647,(R u63 Z1572 63),Z2753,Z3956⟩,⟨Z896,(R u101 Z1898 101),(R u58 (R u57 Z2951 57) 58),Z4041⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),Z2219,Z3564⟩,⟨(R u65 Z449 65),(R u92 Z1421 92),Z2594,Z3858⟩,⟨(R u16 Z683 16),(R u92 Z1643 92),Z2802,Z3977⟩,⟨Z941,(R Z1957 u110 110),Z3186,Z4059⟩⟩,⟨⟨(R u12 Z158 12),Z1206,(R Z2325 u110 110),Z3635⟩,⟨Z503,(R u85 Z1488 85),Z2647,Z3884⟩,⟨Z764,Z1756,Z2869,Z4001⟩,⟨Z983,Z2009,Z3305,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u121 Z2100 121),Z3397⟩,⟨(R Z326 u5 5),(R u121 Z1268 121),Z2421,Z3716⟩,⟨Z556,Z1546,Z2674,Z3942⟩,⟨(R u16 (R u12 Z794 12) 16),(R u36 Z1828 36),(R u121 Z2938 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3510⟩,⟨(R Z401 u80 80),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2541,Z3789⟩,⟨Z657,Z1584,Z2768,Z3962⟩,⟨Z906,(R u37 Z1907 37),(R u58 (R u57 Z2955 57) 58),Z4045⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2250,Z3574⟩,⟨(R u12 Z460 12),(R (R u92 (R Z1443 u76 76) 92) u124 124),(R (R Z2618 u49 49) u59 59),Z3862⟩,⟨Z703,(R u37 (R u1 Z1672 1) 37),(R u63 Z2814 63),Z3982⟩,⟨Z946,(R u37 Z1969 37),(R (R Z3205 u110 110) u122 122),Z4063⟩⟩,⟨⟨Z173,Z1216,Z2353,Z3652⟩,⟨(R Z507 u76 76),Z1500,Z2651,Z3897⟩,⟨(R Z772 u80 80),(R Z1761 u100 100),(R Z2884 u64 64),Z4007⟩,⟨(R Z1013 u28 28),(R u36 Z2023 36),(R (R Z3312 u124 124) u127 127),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),Z2117,Z3432⟩,⟨Z334,(R u121 Z1280 121),(R u16 Z2439 16),Z3722⟩,⟨(R Z562 u76 76),Z1553,(R (R Z2697 u100 100) u124 124),Z3946⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1843 36) u44 44),(R u121 Z2942 121),(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4138 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),Z2201,Z3517⟩,⟨(R Z405 u80 80),(R u92 Z1369 92),Z2580,Z3823⟩,⟨(R Z666 u69 69),Z1596,Z2791,Z3966⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z3041 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1193,Z2276,Z3579⟩,⟨(R u12 Z472 12),Z1447,Z2630,Z3868⟩,⟨(R (R Z719 u80 80) u110 110),(R u101 (R u65 Z1704 65) 101),Z2839,Z3986⟩,⟨Z968,(R u101 Z1986 101),(R (R Z3210 u110 110) u122 122),Z4069⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1220,(R u63 Z2388 63),Z3658⟩,⟨(R u12 Z518 12),Z1532,(R u36 Z2655 36),Z3902⟩,⟨Z776,(R u36 Z1771 36),Z2893,(R Z4011 u124 124)⟩,⟨(R u92 Z1030 92),Z2035,Z3321,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4125,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),Z2158,Z3439⟩,⟨Z344,(R u92 Z1317 92),Z2478,Z3746⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u63 Z1562 63),(R u37 (R u21 Z2716 21) 37),Z3951⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R u58 (R u57 Z2947 57) 58),Z4036⟩⟩,⟨⟨⟨Z87,Z4143,Z87,Z87⟩,(R u85 Z1158 85),Z2206,Z3525⟩,⟨(R u65 Z437 65),(R u92 Z1374 92),(R Z2589 u122 122),Z3829⟩,⟨Z671,(R (R Z1628 u28 28) u64 64),Z2796,Z3972⟩,⟨Z930,(R u101 Z1935 101),(R u121 Z3150 121),Z4055⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4165 u124 124),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1200,(R u101 Z2316 101),Z3616⟩,⟨Z491,(R u85 Z1475 85),Z2643,Z3878⟩,⟨Z724,(R u36 Z1727 36),(R Z2854 u127 127),Z3992⟩,⟨Z979,(R u101 Z1996 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4073⟩⟩,⟨⟨Z287,Z1224,(R u63 Z2399 63),Z3665⟩,⟨(R u12 Z522 12),Z1538,(R u36 Z2659 36),Z3908⟩,⟨(R u16 (R u12 Z783 12) 16),Z1791,Z2907,Z4017⟩,⟨(R u85 Z1060 85),Z2051,Z3327,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4100,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1068 85),(R Z2060 u100 100),Z3339⟩,⟨(R Z294 u69 69),Z1230,Z2413,Z3680⟩,⟨Z551,Z1543,Z2665,(R Z3915 u124 124)⟩,⟨(R u16 (R u12 Z790 12) 16),(R Z1813 u100 100),(R u121 Z2935 121),Z4023⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),(R (R Z2169 u110 110) u122 122),Z3501⟩,⟨Z353,(R Z1339 u122 122),(R Z2486 u80 80),Z3763⟩,⟨Z648,(R u63 Z1573 63),Z2765,Z3957⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2952 57) 58),Z4042⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),Z2220,Z3569⟩,⟨(R u65 Z450 65),(R u92 Z1422 92),Z2613,Z3859⟩,⟨(R u16 Z684 16),(R Z1656 u80 80),Z2803,(R Z3978 u124 124)⟩,⟨Z943,(R u37 Z1959 37),Z3188,Z4060⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1213,Z2330,Z3639⟩,⟨Z504,(R u85 Z1490 85),Z2648,Z3885⟩,⟨Z765,Z1757,Z2875,Z4002⟩,⟨Z985,Z2011,Z3306,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4117,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R u121 Z2102 121),Z3408⟩,⟨Z331,(R u121 Z1271 121),Z2426,Z3718⟩,⟨Z557,Z1547,Z2677,Z3943⟩,⟨(R u16 (R u12 Z795 12) 16),(R (R u36 Z1839 36) u44 44),(R u121 Z2939 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3512⟩,⟨Z402,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2560,Z3791⟩,⟨Z660,Z1585,Z2769,Z3963⟩,⟨Z908,(R u37 Z1908 37),(R u58 (R u57 Z2956 57) 58),Z4046⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3575⟩,⟨(R u12 Z462 12),(R (R u92 (R Z1444 u76 76) 92) u124 124),(R Z2619 u59 59),Z3863⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R u63 Z2815 63),Z3983⟩,⟨Z954,(R u37 Z1971 37),(R Z3206 u122 122),Z4065⟩⟩,⟨⟨Z179,Z1217,Z2354,Z3653⟩,⟨Z512,Z1527,Z2652,Z3899⟩,⟨(R Z773 u80 80),(R Z1762 u100 100),(R Z2885 u64 64),Z4008⟩,⟨(R Z1014 u28 28),(R u36 Z2028 36),(R (R Z3315 u124 124) u127 127),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4121 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),Z2135,Z3433⟩,⟨Z335,Z1282,(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R u16 (R u12 Z566 12) 16),(R u63 Z1557 63),(R (R Z2698 u100 100) u124 124),Z3947⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1844 36) u44 44),(R u121 Z2943 121),Z4032⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),Z2203,Z3519⟩,⟨Z406,(R u92 Z1370 92),Z2583,Z3826⟩,⟨(R Z668 u69 69),(R Z1601 u127 127),Z2792,Z3968⟩,⟨Z925,Z1931,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4051⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,Z1195,(R u37 Z2278 37),Z3591⟩,⟨(R u12 Z473 12),(R u21 Z1449 21),Z2639,Z3873⟩,⟨(R (R Z720 u80 80) u110 110),Z1712,Z2842,Z3987⟩,⟨Z969,(R u101 Z1987 101),(R u63 Z3231 63),Z4070⟩⟩,⟨⟨Z247,Z1221,(R u63 Z2390 63),Z3660⟩,⟨(R u12 Z519 12),Z1533,Z2656,Z3903⟩,⟨(R u16 (R u12 Z778 12) 16),(R u36 Z1773 36),Z2897,(R Z4012 u124 124)⟩,⟨(R u92 Z1035 92),Z2045,Z3322,Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4126,Z35,Z35⟩,(R u85 Z1107 85),(R (R Z2164 u110 110) u122 122),Z3446⟩,⟨Z345,(R u92 Z1325 92),(R Z2482 u110 110),Z3752⟩,⟨Z618,(R u63 Z1563 63),(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨Z883,(R u101 Z1891 101),(R u58 (R u57 Z2948 57) 58),Z4037⟩⟩,⟨⟨⟨Z88,Z4144,Z88,Z88⟩,(R u85 Z1159 85),Z2214,Z3545⟩,⟨(R u65 Z440 65),(R u92 Z1375 92),(R Z2591 u122 122),Z3830⟩,⟨(R u16 Z672 16),(R u92 Z1633 92),Z2797,Z3973⟩,⟨Z932,(R u101 Z1937 101),(R Z3155 u127 127),Z4056⟩⟩,⟨⟨(R u12 Z155 12),Z1201,(R u101 Z2317 101),Z3619⟩,⟨Z492,(R u85 Z1481 85),Z2644,Z3880⟩,⟨(R u16 Z730 16),(R u36 Z1728 36),(R Z2856 u127 127),Z3996⟩,⟨Z980,(R u101 Z1997 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4074⟩⟩,⟨⟨Z288,Z1225,(R u63 Z2401 63),Z3666⟩,⟨Z528,Z1539,(R u36 Z2661 36),Z3909⟩,⟨(R u16 (R u12 Z784 12) 16),Z1808,Z2908,Z4018⟩,⟨(R u85 Z1061 85),Z2052,Z3328,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),(R u121 Z2093 121),Z3341⟩,⟨(R Z296 u69 69),Z1231,Z2415,Z3690⟩,⟨Z554,Z1544,(R u36 Z2666 36),Z3916⟩,⟨(R u16 Z792 16),(R Z1814 u100 100),(R u121 Z2936 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),Z2170,Z3505⟩,⟨Z376,Z1341,(R (R Z2487 u80 80) u110 110),Z3784⟩,⟨Z650,Z1580,Z2766,(R Z3958 u124 124)⟩,⟨Z898,Z1905,(R u58 (R u57 Z2953 57) 58),Z4043⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4151 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2221,Z3570⟩,⟨Z455,(R u92 Z1425 92),(R (R Z2615 u49 49) u59 59),Z3860⟩,⟨(R u16 Z687 16),Z1659,Z2806,Z3979⟩,⟨Z944,(R u37 Z1960 37),Z3193,Z4061⟩⟩,⟨⟨(R u36 Z160 36),Z1214,Z2340,Z3641⟩,⟨Z505,(R u85 Z1493 85),Z2649,Z3886⟩,⟨Z766,Z1758,(R Z2880 u64 64),Z4003⟩,⟨Z989,(R u36 Z2016 36),Z3310,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),(R u121 Z2106 121),Z3417⟩,⟨Z332,(R u121 Z1274 121),(R Z2429 u127 127),Z3719⟩,⟨Z558,Z1550,Z2680,Z3944⟩,⟨(R u16 (R u12 Z796 12) 16),(R (R u36 Z1840 36) u44 44),(R u121 Z2940 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4136,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3514⟩,⟨(R Z403 u80 80),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2573,Z3816⟩,⟨Z663,Z1587,Z2778,Z3964⟩,⟨Z921,(R u37 Z1910 37),(R u121 Z3039 121),(R Z4047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3577⟩,⟨(R u12 Z470 12),(R (R u92 (R Z1445 u76 76) 92) u124 124),Z2626,Z3864⟩,⟨Z714,(R u101 (R u65 Z1698 65) 101),Z2829,Z3984⟩,⟨Z959,Z1983,(R (R Z3207 u110 110) u122 122),Z4066⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1218,Z2382,Z3654⟩,⟨(R u12 Z515 12),Z1529,(R u36 Z2653 36),Z3900⟩,⟨(R Z774 u80 80),Z1765,Z2887,Z4009⟩,⟨(R Z1015 u28 28),(R u36 Z2029 36),Z3317,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R (R Z2139 u41 41) u44 44),Z3436⟩,⟨Z336,Z1288,Z2467,Z3737⟩,⟨(R u16 (R u12 Z570 12) 16),Z1559,(R (R Z2699 u100 100) u124 124),Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z4034⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4141,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2204,Z3521⟩,⟨(R (R Z429 u25 25) u41 41),(R u92 Z1372 92),Z2586,Z3827⟩,⟨(R Z669 u69 69),Z1606,Z2793,Z3970⟩,⟨Z927,(R u101 Z1932 101),(R u121 Z3137 121),Z4052⟩⟩,⟨⟨⟨Z141,(R Z4162 u124 124),Z141,Z141⟩,Z1197,(R (R Z2299 u41 41) u61 61),Z3613⟩,⟨(R u12 Z475 12),(R u21 Z1455 21),Z2641,Z3874⟩,⟨(R (R Z721 u80 80) u110 110),(R u36 Z1723 36),Z2851,Z3988⟩,⟨Z971,(R u101 Z1988 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4071⟩⟩,⟨⟨Z284,Z1222,(R u63 Z2392 63),Z3661⟩,⟨(R u12 Z520 12),Z1536,(R u36 Z2657 36),Z3905⟩,⟨(R u16 Z781 16),(R u36 Z1774 36),Z2901,Z4013⟩,⟨Z1038,Z2046,Z3323,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4127,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R (R Z2166 u110 110) u122 122),Z3488⟩,⟨Z346,(R u92 Z1326 92),(R (R Z2483 u80 80) u110 110),Z3756⟩,⟨(R Z642 u5 5),(R u63 Z1566 63),(R u101 (R u85 Z2742 85) 101),Z3953⟩,⟨Z894,(R u101 Z1894 101),(R u58 (R u57 Z2949 57) 58),Z4039⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4145 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2217,Z3546⟩,⟨(R u65 Z443 65),(R u92 Z1377 92),(R Z2592 u122 122),Z3831⟩,⟨(R u16 Z674 16),(R u92 Z1637 92),Z2798,Z3974⟩,⟨Z934,(R u101 Z1938 101),Z3158,Z4057⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1202,(R u101 Z2320 101),Z3620⟩,⟨Z495,(R u85 Z1482 85),Z2645,Z3881⟩,⟨Z761,Z1737,(R Z2858 u127 127),Z3998⟩,⟨Z981,(R u101 Z1998 101),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4075⟩⟩,⟨⟨Z289,Z1226,Z2404,Z3668⟩,⟨Z531,Z1540,Z2662,Z3910⟩,⟨(R u16 Z786 16),Z1809,Z2909,Z4019⟩,⟨(R u85 Z1062 85),Z2053,Z3333,(R Z4097 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
