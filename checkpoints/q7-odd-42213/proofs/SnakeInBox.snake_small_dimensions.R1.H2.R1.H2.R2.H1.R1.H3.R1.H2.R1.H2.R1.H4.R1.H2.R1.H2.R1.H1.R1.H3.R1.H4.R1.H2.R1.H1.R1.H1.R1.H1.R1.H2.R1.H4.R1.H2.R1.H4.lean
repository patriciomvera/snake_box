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
private def s2695528 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3424615)) (node (lf 792713258540826760) (lf 139100906021021) (lf 132506789388457) (lf 123155906297886)) (node (lf 86322065875085) (lf 963883583311200390) (lf 1024101) (lf 117659958689846)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 3424537) (lf 16108052592))) (node (node (lf 11074084997) (lf 12685058213) (lf 140752589668560) (lf 3416479)) (node (lf 3556941843) (lf 4362592303) (lf 132507057823917) (lf 1597603)) (node (lf 8191210140077751713934) (lf 1925325) (lf 2105577) (lf 15772155968)) (node (lf 1925293) (lf 52232641372183) (lf 3309867) (lf 1925293))) (node (node (lf 11208351879) (lf 1499317) (lf 1612349146718330950) (lf 117657408552976)) (node (lf 1237015) (lf 12953559217) (lf 132507192058031) (lf 16912769148)) (node (lf 1466531) (lf 1062963875027648652) (lf 25636487262) (lf 16107724912)) (node (lf 15906349229) (lf 9076798001593970114710) (lf 3522881) (lf 15906349229))) (node (node (lf 92368171745412) (lf 16845856923) (lf 7047274597) (lf 117658213859356)) (node (lf 118209782210711) (lf 117111747289221) (lf 9445818464107210014896) (lf 105565196386356)) (node (lf 30239724216359) (lf 7583965263) (lf 3187075) (lf 131955757547606)) (node (lf 62125695688745) (lf 68725987057749) (lf 3539285) (lf 62125695688745)))) (node (node (node (lf 1597573) (lf 8855301943827497320616) (lf 123710025162911) (lf 3309933)) (node (lf 936845489248256136) (lf 139101174472877) (lf 893035) (lf 131951999451166)) (node (lf 103364630364308) (lf 1477237857751449668) (lf 827445) (lf 12214689846)) (node (lf 10920940888539839889416) (lf 8043744303020015894674) (lf 3244315) (lf 10920940888539839889416))) (node (node (lf 11074183301) (lf 1499191) (lf 8634112179769926238370) (lf 3473791)) (node (lf 3556941829) (lf 4228309023) (lf 139104127590605) (lf 14362632278)) (node (lf 794655) (lf 1794243) (lf 16980599003) (lf 14228676692)) (node (lf 1532067) (lf 1540282755446259734) (lf 3522869) (lf 1532067))) (node (node (lf 13356032135) (lf 1482921) (lf 131407277777095) (lf 15771762704)) (node (lf 5838725143) (lf 581699) (lf 1076488969238724782) (lf 11274838056)) (node (lf 29139809902597) (lf 14027448519) (lf 210014103650366) (lf 123159530176596)) (node (lf 3288719399) (lf 15101272277) (lf 3375433) (lf 3288719399))) (node (node (lf 112711552966797) (lf 68723839311931) (lf 7047274537) (lf 10469859356)) (node (lf 188437) (lf 1026932878448541828) (lf 9445818463007429755056) (lf 117659824472116)) (node (lf 56627600613383) (lf 62128917192721) (lf 3260675) (lf 15033262176)) (node (lf 62126769446953) (lf 105181121531399715726917660) (lf 3490135) (lf 62126769446953)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 1008928926708973774) (lf 3441009)) (node (lf 12013707411) (lf 139100905971869) (lf 2056427) (lf 12080021539)) (node (lf 105014032031887) (lf 1477237857751449608) (lf 2023607) (lf 12885450816)) (node (lf 11879653543) (lf 119311307530437) (lf 3375401) (lf 11879653543))) (node (node (lf 1543577607) (lf 1396149973036613654) (lf 130307766132901) (lf 86871082516496)) (node (lf 99516339626131) (lf 105015911309471) (lf 9298240007368015970476) (lf 15302156388)) (node (lf 6510092317) (lf 6241755205) (lf 2072701) (lf 15033983072)) (node (lf 7315267629) (lf 119311441649815) (lf 3506487) (lf 7315267629))) (node (node (lf 2751537157) (lf 1414164371881811994) (lf 9076870068535266394310) (lf 10940022812)) (node (lf 47832446984211) (lf 1859779) (lf 13577312605488510992464) (lf 123156577386536)) (node (lf 125906229469349) (lf 14966972615) (lf 141304224686305) (lf 15772319828)) (node (lf 16040468655) (lf 16846151899) (lf 3490121) (lf 16040468655))) (node (node (lf 113810124972175) (lf 68723839311917) (lf 7584161833) (lf 92369580261406)) (node (lf 87421711769747) (lf 6912860231) (lf 2023603) (lf 12080472116)) (node (lf 96218610196615) (lf 132506252353741) (lf 3449251) (lf 126459138850916)) (node (lf 132503030849705) (lf 53332690001951) (lf 3318163) (lf 132503030849705)))) (node (node (node (lf 1409359877) (lf 1387141674136010772) (lf 123710025179345) (lf 3539313)) (node (lf 12013756563) (lf 1564735) (lf 68727060930605) (lf 12885426211)) (node (lf 999886538786652302) (lf 12175328519692063703106) (lf 2105591) (lf 123158187999296)) (node (lf 10994736881380318609442) (lf 972894631594852500) (lf 3506473) (lf 10994736881380318609442))) (node (node (lf 9597689991) (lf 12282388631) (lf 1044961022799544484) (lf 105562780467216)) (node (lf 117108525670533) (lf 864796144030826654) (lf 62129856897071) (lf 1925283)) (node (lf 303139) (lf 14027432077) (lf 1153060609606910140) (lf 15436636262)) (node (lf 15906250925) (lf 8191327264458147414166) (lf 3375425) (lf 15906250925))) (node (node (lf 2751602697) (lf 16845873339) (lf 9076870068535266164902) (lf 105563585773596)) (node (lf 118208171532435) (lf 6778691653) (lf 141303419363565) (lf 15771959336)) (node (lf 6641602578041397330052) (lf 16040714383) (lf 17248952513) (lf 125358687682646)) (node (lf 16040583343) (lf 1126021967331868826) (lf 3293515) (lf 16040583343))) (node (node (lf 927837191354310790) (lf 106115557187741) (lf 16175145191) (lf 10603749406)) (node (lf 120407194820755) (lf 56630687883271) (lf 1859795) (lf 105565330604086)) (node (lf 100617059360903) (lf 1080987069898670284) (lf 3383707) (lf 138553766936676)) (node (lf 97318390276241) (lf 6376087583) (lf 3490145) (lf 97318390276241))))) (node (node (node (node (lf 1106053) (lf 132503030800529) (lf 123710025195735) (lf 3457383)) (node (lf 936828446616682632) (lf 106115557138589) (lf 15638241449) (lf 125354929586206)) (node (lf 103914386186381) (lf 1035941177349128326) (lf 1024085) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 14698602707) (lf 3473689) (lf 16912449643))) (node (node (lf 13221568645) (lf 12685058197) (lf 1153045214564909264) (lf 3359103)) (node (lf 5704425491) (lf 4362592287) (lf 139104396091597) (lf 14227767331)) (node (lf 253981) (lf 1695939) (lf 2105561) (lf 131954281152576)) (node (lf 1433763) (lf 188022797295686) (lf 3375413) (lf 1433763))) (node (node (lf 13355835527) (lf 1581239) (lf 1612349146718330918) (lf 123154966773776)) (node (lf 3691175955) (lf 1153027620231151792) (lf 132507191861423) (lf 98967321215016)) (node (lf 1859747) (lf 1695823) (lf 25636487230) (lf 16912449603)) (node (lf 15906218125) (lf 123709622509781) (lf 3547567) (lf 15906218125))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 57731273498665) (lf 123155772080156)) (node (lf 118209782145159) (lf 125907840311429) (lf 8892402629997261095088) (lf 12080144436)) (node (lf 56628003282983) (lf 7583965261) (lf 3195139) (lf 138552827412566)) (node (lf 62126769446959) (lf 53332555767837) (lf 3359063) (lf 62126769446959)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 123710025097375) (lf 3285391)) (node (lf 936845489248239752) (lf 139101174472861) (lf 1941739) (lf 138549069316126)) (node (lf 103364630364300) (lf 1477224662940811272) (lf 696373) (lf 15772074038)) (node (lf 10920940892388331929608) (lf 1744981) (lf 3178789) (lf 10920940892388331929608))) (node (node (lf 13221666949) (lf 170428463505446) (lf 1876069) (lf 3506559)) (node (lf 5704425477) (lf 106115691405471) (lf 139104127590573) (lf 15033172003)) (node (lf 6510092319) (lf 1053962173398220994) (lf 16980598971) (lf 14362001475)) (node (lf 1925307) (lf 1540282755446259734) (lf 3359031) (lf 1925307))) (node (node (lf 7305658333200028598407) (lf 1581225) (lf 128108608413863) (lf 131951059927056)) (node (lf 3691175943) (lf 1614019) (lf 1974385) (lf 13087604776)) (node (lf 55528894308389) (lf 14966989007) (lf 17249050865) (lf 125358553464916)) (node (lf 11879702695) (lf 123159866687700) (lf 3408201) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 33539064504349) (lf 7584161893) (lf 131951865233436)) (node (lf 172041) (lf 1026937276495052932) (lf 2056439) (lf 123157382692916)) (node (lf 56628540137479) (lf 132506252353743) (lf 3293443) (lf 15772418144)) (node (lf 62125695639569) (lf 1826911) (lf 3539287) (lf 62125695639569)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 1008928926708908190) (lf 3457393)) (node (lf 10403111059) (lf 139100905906333) (lf 1941613) (lf 12080930868)) (node (lf 122608365592731) (lf 1477237857751433224) (lf 16577781975) (lf 13087801408)) (node (lf 97318121824393) (lf 117112149942421) (lf 3408169) (lf 97318121824393))) (node (node (lf 4764803079) (lf 1396149973036613654) (lf 130307497435301) (lf 10939924496)) (node (lf 117108525670547) (lf 105015642808479) (lf 9298226494919463764140) (lf 15435874339)) (node (lf 532497) (lf 7315628109) (lf 141304224768237) (lf 15301640259)) (node (lf 4094009381) (lf 118211661586583) (lf 3522871) (lf 4094009381))) (node (node (lf 73733) (lf 12819341499) (lf 9076870068535266394278) (lf 92369446043676)) (node (lf 47832447049751) (lf 1613893) (lf 13577312605488510992432) (lf 125355600674856)) (node (lf 125905424130181) (lf 16040714439) (lf 141304224686273) (lf 131955623329876)) (node (lf 12819226791) (lf 14967070875) (lf 3539273) (lf 12819226791))) (node (node (lf 113810124955783) (lf 68723839311901) (lf 132506789404901) (lf 98966650126366)) (node (lf 102815008792731) (lf 6912925767) (lf 2056419) (lf 15772057652)) (node (lf 127005338443943) (lf 123709085556881) (lf 3482023) (lf 15301697636)) (node (lf 106114751783057) (lf 6510338127) (lf 3375457) (lf 106114751783057)))) (node (node (node (lf 2483200005) (lf 12685058227) (lf 1153045214564909264) (lf 3252619)) (node (lf 14161240211) (lf 4362592315) (lf 110016824868412175078228012) (lf 12886237248)) (node (lf 999903581552459926) (lf 1695949) (lf 2023657) (lf 125357211287616)) (node (lf 1433773) (lf 117112082825364) (lf 3522857) (lf 1433773))) (node (node (lf 10134560903) (lf 12819292327) (lf 1062975421309026468) (lf 9664225296)) (node (lf 117110136348821) (lf 1581121) (lf 7584211023) (lf 16107044899)) (node (lf 319523) (lf 15906480325) (lf 140754468946108) (lf 876611)) (node (lf 12684992677) (lf 9076798002144061571222) (lf 3440961) (lf 12684992677))) (node (node (lf 335881) (lf 12819325083) (lf 9076870067985174806694) (lf 10469531676)) (node (lf 118209782145171) (lf 5704818693) (lf 141303419363537) (lf 131952670539816)) (node (lf 8412526040113757855906) (lf 8781650092566125265038) (lf 17248821441) (lf 126458199326806)) (node (lf 16040452239) (lf 53332555817045) (lf 3342667) (lf 16040452239))) (node (node (lf 114910844559503) (lf 139101174472891) (lf 132506789404841) (lf 13087522846)) (node (lf 981886983818403986) (lf 127008023109831) (lf 1859763) (lf 12214362166)) (node (lf 127005875364007) (lf 1080978823360118928) (lf 3277077) (lf 15772467302)) (node (lf 132503030833321) (lf 6376054863) (lf 3514795) (lf 132503030833321))))) (node (node (node (node (lf 1204357) (lf 132504104607889) (lf 123710025195679) (lf 3506535)) (node (lf 7674638247921714299016) (lf 139101174472885) (lf 16175145129) (lf 126454441230366)) (node (lf 103914386137229) (lf 1035945575395639430) (lf 1024053) (lf 125356540198966)) (node (lf 1384489) (lf 14430134419) (lf 3490073) (lf 16913358972))) (node (node (lf 11074117765) (lf 12148056213) (lf 140752589619408) (lf 3383707)) (node (lf 3557007381) (lf 4228341815) (lf 139104396091565) (lf 14228414548)) (node (lf 253969) (lf 1794255) (lf 1908953) (lf 138551351017536)) (node (lf 1532079) (lf 188022797295638) (lf 3391797) (lf 1532079))) (node (node (lf 11208417415) (lf 1499305) (lf 1612345848116068390) (lf 125353990062096)) (node (lf 5838659603) (lf 1597507) (lf 131407143362735) (lf 100066832859176)) (node (lf 1351717) (lf 5302181903) (lf 25636356158) (lf 16913031292)) (node (lf 8707709976289488437388) (lf 14564384981) (lf 3178821) (lf 8707709976289488437388))) (node (node (lf 95118293082253) (lf 1548349) (lf 7584161895) (lf 125354795368476)) (node (lf 819742003734659206) (lf 125908377182341) (lf 9445818464107209818288) (lf 13087703092)) (node (lf 30239321546759) (lf 7584096337) (lf 3227907) (lf 125359358771296)) (node (lf 62125695672361) (lf 68725987057741) (lf 3424599) (lf 62125695672361)))) (node (node (node (lf 1335431) (lf 12148170899) (lf 122610245099679) (lf 3375473)) (node (lf 10134659219) (lf 103915996946589) (lf 1958123) (lf 11274616867)) (node (lf 103364630315148) (lf 12101532530699875680264) (lf 2023655) (lf 131953610063926)) (node (lf 10920940892388331913224) (lf 6241820741) (lf 3211559) (lf 10920940892388331913224))) (node (node (lf 13221798021) (lf 170428463505430) (lf 130307497681061) (lf 3539327)) (node (lf 5704687637) (lf 106115691372703) (lf 139104127393965) (lf 15033720928)) (node (lf 532509) (lf 1679437) (lf 16846119099) (lf 14362894422)) (node (lf 1053944579064430754) (lf 119311441748167) (lf 3424567) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 105565331554472) (lf 127008828350631) (lf 138548129792016)) (node (lf 5838659591) (lf 1630403) (lf 62129856913457) (lf 116559507521576)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 17249050849) (lf 126458065109076)) (node (lf 12819243183) (lf 1794139) (lf 3424585) (lf 12819243183))) (node (node (lf 87420906365063) (lf 35738221977645) (lf 62129454227497) (lf 138548935098396)) (node (lf 153933104447496) (lf 1630279) (lf 2023651) (lf 125356405981236)) (node (lf 88859811084653856798556166) (lf 123709085573265) (lf 3326211) (lf 131956428636256)) (node (lf 62126769446929) (lf 6510338139) (lf 3277149) (lf 62126769446929)))) (node (node (node (lf 873787397950718084) (lf 6863008549520194945170) (lf 1843297) (lf 3482023)) (node (lf 12013723795) (lf 7084401006900703232156) (lf 68727060930661) (lf 12214255651)) (node (lf 122606218043535) (lf 647235) (lf 16577781943) (lf 116561118134336)) (node (lf 15637815465) (lf 118761551708356) (lf 3424553) (lf 15637815465))) (node (node (lf 2617434119) (lf 12819292339) (lf 1062977070778040516) (lf 92368640737296)) (node (lf 117110136283283) (lf 864796144299327662) (lf 1957999) (lf 15436374118)) (node (lf 794641) (lf 14027432133) (lf 141304224653501) (lf 15302418532)) (node (lf 11879686309) (lf 122609976533143) (lf 3391803) (lf 11879686309))) (node (node (lf 2751602697) (lf 12685107379) (lf 8781695141208057757862) (lf 98966515908636)) (node (lf 47832446984199) (lf 5704884293) (lf 13577312605488242360368) (lf 126455112319016)) (node (lf 125906229502117) (lf 13893165199) (lf 141304224555201) (lf 138552693194836)) (node (lf 11745419407) (lf 14698569883) (lf 3244363) (lf 11745419407))) (node (node (lf 113811198828687) (lf 33538661785629) (lf 15638257893) (lf 100066161770526)) (node (lf 120407194837147) (lf 5839052807) (lf 2056403) (lf 131953475846196)) (node (lf 127005875314855) (lf 132505178579089) (lf 3514795) (lf 15772450916)) (node (lf 132504104607919) (lf 6510338079) (lf 3408225) (lf 132504104607919)))) (node (node (node (lf 4630683653) (lf 12148170917) (lf 123709958062288) (lf 3449251)) (node (lf 7748434236364146507923) (lf 35738356211743) (lf 139104396091621) (lf 548899)) (node (lf 999903581552459918) (lf 1679555) (lf 2023641) (lf 126456722931776)) (node (lf 1417379) (lf 118761551593620) (lf 3195179) (lf 1417379))) (node (node (lf 11208302727) (lf 12282290327) (lf 1892455) (lf 13087408144)) (node (lf 117110136283269) (lf 4362592317) (lf 7584210991) (lf 16107462768)) (node (lf 1351843) (lf 13758931085) (lf 139105000063164) (lf 1925187)) (node (lf 11611185293) (lf 9076770979996205891734) (lf 3473729) (lf 11611185293))) (node (node (lf 92918464454791) (lf 16845889723) (lf 1908841) (lf 13087506460)) (node (lf 100615985488007) (lf 97926681115943859833552900) (lf 132507057856721) (lf 138549740404776)) (node (lf 8412490009117514285188) (lf 1712209) (lf 1157563658807279808) (lf 14362173526)) (node (lf 8781505959783715618958) (lf 68725987057755) (lf 3359055) (lf 8781505959783715618958))) (node (node (lf 114908697043081) (lf 103916399665309) (lf 15638257833) (lf 116558836432926)) (node (lf 981886983952621714) (lf 127007486173319) (lf 1728691) (lf 13087719478)) (node (lf 127005338427527) (lf 14430150867) (lf 3375385) (lf 131956831289446)) (node (lf 106114751766673) (lf 6376054815) (lf 3539297) (lf 106114751766673))))) (node (node (node (node (lf 1335429) (lf 7084346957107568115856) (lf 123710025162959) (lf 3539303)) (node (lf 936845489248256140) (lf 106115557073053) (lf 1080992019110461608) (lf 15771877406)) (node (lf 86321998758028) (lf 5436383241) (lf 827477) (lf 126456051843126)) (node (lf 10920940892388331929636) (lf 14698569875) (lf 3522841) (lf 138554572243056))) (node (node (lf 13221601413) (lf 846776247694688404) (lf 15504023779) (lf 3441023)) (node (lf 5704491029) (lf 4228309039) (lf 132507057627309) (lf 14362001443)) (node (lf 532511) (lf 1925327) (lf 140753999036632) (lf 14227767363)) (node (lf 1925295) (lf 188022327394326) (lf 3473717) (lf 1925295))) (node (node (lf 13355901063) (lf 1581237) (lf 13208364209916567142438) (lf 126453501706256)) (node (lf 3691241495) (lf 565315) (lf 1080995317913600174) (lf 105564391079976)) (node (lf 29140078370853) (lf 100949364644900102929432590) (lf 210014103650366) (lf 117661971955796)) (node (lf 1433647) (lf 15101272279) (lf 3227973) (lf 1433647))) (node (node (lf 112710479126669) (lf 35738222026805) (lf 62129454243881) (lf 126454307012636)) (node (lf 963870385950048390) (lf 954875284410613892) (lf 9445818464106941382832) (lf 116560312827956)) (node (lf 56628540153895) (lf 7583965201) (lf 3252619) (lf 126458870415456)) (node (lf 35737416572945) (lf 68725987057693) (lf 3473751) (lf 35737416572945)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 122609976598687) (lf 3408241)) (node (lf 10403094675) (lf 139100905971885) (lf 1925347) (lf 11275624488)) (node (lf 122606218076311) (lf 1477237857080344584) (lf 2023639) (lf 138550679928886)) (node (lf 11342766245) (lf 1531274456545656852) (lf 3309863) (lf 11342766245))) (node (node (lf 1105927) (lf 170427993604118) (lf 130307766132933) (lf 85771570872336)) (node (lf 83418980840616371454885892) (lf 106115691307167) (lf 8855504637150434525356) (lf 15301640227)) (node (lf 794653) (lf 5436448837) (lf 1135045110511911098) (lf 15033172035)) (node (lf 1417261) (lf 122610110881991) (lf 3473719) (lf 1417261))) (node (node (lf 73735) (lf 4228358203) (lf 131407143297191) (lf 86871887822876)) (node (lf 5838921751) (lf 1728707) (lf 62129856716849) (lf 117659019165736)) (node (lf 125905692598437) (lf 14027448463) (lf 17249050817) (lf 14227955796)) (node (lf 11879702671) (lf 6376104027) (lf 3457353) (lf 11879702671))) (node (node (lf 96217938927759) (lf 68723839311925) (lf 7047258153) (lf 10940039198)) (node (lf 10404368998033204142098) (lf 5839118407) (lf 2023635) (lf 126455917625396)) (node (lf 88859811120685952352403462) (lf 132505178595473) (lf 3350935) (lf 138553498501216)) (node (lf 97318524493969) (lf 6510338135) (lf 3211615) (lf 97318524493969)))) (node (node (node (lf 1089541) (lf 1482805) (lf 1585320401457348688) (lf 3506545)) (node (lf 14161207443) (lf 9298023808194401632412) (lf 68727060930637) (lf 12215148598)) (node (lf 855771350710796430) (lf 745539) (lf 16577650871) (lf 117660629778496)) (node (lf 8560081976655523119240) (lf 118761551708308) (lf 3457321) (lf 8560081976655523119240))) (node (node (lf 4765048839) (lf 12282388647) (lf 1062977070778040484) (lf 98965710602256)) (node (lf 99516339626117) (lf 864796144299327646) (lf 7584211047) (lf 1335403)) (node (lf 794689) (lf 15906513101) (lf 140754468946156) (lf 15435874371)) (node (lf 12685025453) (lf 9076798002144061571270) (lf 3309885) (lf 12685025453))) (node (node (lf 139273) (lf 12685107355) (lf 9076843046387410583718) (lf 100066027552796)) (node (lf 100615985488019) (lf 6778626117) (lf 13577312604388730732592) (lf 11275165736)) (node (lf 125906229436549) (lf 16040845519) (lf 17248952545) (lf 123159664394326)) (node (lf 16040452263) (lf 16846119067) (lf 3260747) (lf 16040452263))) (node (node (lf 927837190414786694) (lf 95509714830349899516968988) (lf 128108608659625) (lf 105563719991326)) (node (lf 120407060603027) (lf 6912794631) (lf 2056371) (lf 138550545711156)) (node (lf 127004935774343) (lf 132506252353681) (lf 3547567) (lf 131956697071716)) (node (lf 132503030849681) (lf 6376087639) (lf 3440993) (lf 132503030849681)))) (node (node (node (lf 4630814725) (lf 12148170901) (lf 140752589668568) (lf 3219847)) (node (lf 1220629) (lf 4362592311) (lf 132507057823949) (lf 1335363)) (node (lf 999903581552427150) (lf 1794253) (lf 17248887001) (lf 12885778496)) (node (lf 1532077) (lf 1761367) (lf 3244331) (lf 1532077))) (node (node (lf 13355786375) (lf 9076653868811560468630) (lf 61029808136231) (lf 116557896908816)) (node (lf 810733704834072708) (lf 1441187619047702576) (lf 132507192058063) (lf 16912449571)) (node (lf 1368227) (lf 15906480269) (lf 140754468831420) (lf 16107044931)) (node (lf 15906218149) (lf 9076798002144061472918) (lf 3506497) (lf 15906218149))) (node (node (lf 92918464454789) (lf 12550824091) (lf 62129454243941) (lf 116558702215196)) (node (lf 118208171532423) (lf 125908377247941) (lf 9445818464107210014928) (lf 100067638165556)) (node (lf 1368103) (lf 6510223439) (lf 3162371) (lf 15772336214)) (node (lf 1450033) (lf 53332555767885) (lf 3391829) (lf 1450033))) (node (node (lf 114910844559501) (lf 139100906021045) (lf 16175145189) (lf 117658348077086)) (node (lf 1286173) (lf 127008023044231) (lf 1126035161941164210) (lf 116560447045686)) (node (lf 127005875298439) (lf 14698586323) (lf 3408153) (lf 138553901154406)) (node (lf 132504104607917) (lf 6375989279) (lf 3359079) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15123c4c2f30745 0x11c1ad478b8552 0x74407e840b023e 0x1aa3c6c1a5039a) (w 0xfc41d4406b867a 0x1e3e31285e287e3 0x180c22247918b92 0xea42b9c5e70ae6)) (q (w 0x1e4e179846902ce 0x15f43cac6250b55 0x1e2a3ccc22d0f2f 0x584115479b87ea) (w 0x5340cc879d854e 0x15842b3858b0b3e 0x536000855f0aca 0x162e27884fb08a5))) (q (q (w 0xba23cfc4b70a85 0xe541cb849d0056 0x1e861bf85290a6e 0x15123d1c78f0af9) (w 0x1e962f285710c4e 0x1e9e20584050655 0xe5c01580b30029 0x13d41cb47a9872a)) (q (w 0x34c11647ab8a6e 0xeec28983028f5b 0x189431147af8772 0x1ece3d283a48f63) (w 0xefa3dac0d307fa 0xfc21dcc3b909de 0x127437643bf8192 0x1d2a1f8c6f50dee)))) (q (q (q (w 0x1ede3a98755093a 0x1ee62a7854d0e31 0x1ee43b7855b0e49 0x1ef627585368f77) (w 0xaae15582af0359 0x1efe2bc86230a89 0x1f0630186150bcd 0x18042b886270a91)) (q (w 0x15c631085de8a93 0xeea2fcc5fb0bf1 0xa7c2a247c38812 0x1f1e31285b88f8b) (w 0x18323e4c5ab0455 0x1f362ff87cb8c4a 0x17623e7c49d0a7d 0x66418c85a10be2))) (q (q (w 0x1f4e05a80148fa3 0xe5a1a2c3450745 0xa4429d47d586fa 0x1f6629581ac8faf) (w 0x16923edc4b70a8d 0x128c29f45a58c42 0x1f1e3e386228fbb 0x17fa3efc4090771)) (q (w 0x14a41ec47e18c4a 0x16862d081988fc7 0x150c311c7cb0c45 0xe1c07b83d88f97) (w 0x15e42ff844081ef 0x178c1d247e5896e 0x19ec00a47e78af2 0x69410a466f8cde))))) (q (q (q (q (w 0x4fc12582470302 0x1f4e05e87d28cf7 0x69c0d283d10a5d 0x1f262bc87c88fd3) (w 0x16ac3f5c29f0455 0xf4c20847ed8af2 0x104608f811706a2 0x16cc1d585770bd5)) (q (w 0x1fc629684fe8fdf 0x523f9c3ef0745 0xe5c1dd802b011a 0xdf41e887f5872a) (w 0x19ec04883968fef 0x1fe61be8237049a 0x4fc0c081a50a5d 0xc041be87a88ff7))) (q (q (w 0x1ff6024813f059a 0x16c42ba85e90745 0x1ffe14f83ef0456 0x189c2f2c61d0bc9) (w 0x17321d1c3a31003 0x20162fb88038c3a 0x16b6313861d0b59 0x12c2403c5450456)) (q (w 0x202621a8439037e 0x1652147c28f0359 0x202e30885958c3a 0x172a147c27f051d) (w 0x17222efc5df0c42 0x3d41ec47c98f92 0x203e2548436901b 0x6b4109852b09fd)))) (q (q (q (w 0x10dc171814f002a 0x6b2408c4a9086a 0xd02140c2810526 0x6b400a84ad0056) (w 0x3d4079808f0656 0x12b6140810d0216 0xcac00a852901ed 0x12b6256806700c6)) (q (w 0x6b400a80290389 0x434085852b011e 0xcdc19c807b0a7a 0x1e414084ad06f2) (w 0x1de09f81d500ee 0x47c08c825b0569 0x1ee3ca85c880f3 0x6b20e2c56f0ad9))) (q (q (w 0x83c27f43398376 0x15b615d855c895b 0x15be31585f9082d 0x16c42f4c5fb0bd1) (w 0x87411b824c8bf3 0x205604980e69027 0x19c00a80b70219 0x103408b832b01e2)) (q (w 0x206629484fe902f 0x206e1fa82a9100d 0x13841a484a70655 0x137a253c2cd09ce) (w 0x149a40ec4e70372 0x6440c0481f878a 0x4dc38b48218396 0x4fc0c0824b1047)))))) (q (q (q (q (q (w 0x20941218822904b 0x1d640a586e8904b 0x51438b8437048e 0x16640c5818903d2) (w 0xd9418885d10aea 0x1d84258805b08e2 0x72c0b984e70d9e 0xc6c1a488250336)) (q (w 0xbb4166875f0602 0x1134227804902be 0x19d2412c44b0a62 0xea406080cf0822) (w 0x17242bc85e3077e 0xd9402d84710622 0x8ba413c41505da 0x33c1d488298bf2))) (q (q (w 0x20b641386c49057 0x20be17683ef1056 0x1c34418c3ef1055 0xc041a484e71067) (w 0x7540e981cb105e 0xbb416682430302 0x20d6024815f027e 0x139c38687ff0e45)) (q (w 0xbb416683010692 0x209e41386c6906f 0x20dc41387ff1059 0x6040ea81d30396) (w 0x1240af813f05da 0x104433b482787de 0xc041aa84150252 0x8f4416c137059a)))) (q (q (q (w 0x20d402488270476 0x20d6225844f104a 0x166441bc5fb0ba1 0x62c41dc3111073) (w 0x20f60f4847106ca 0x1ffe3ff85050dbd 0x1ffc41fc82b0df1 0x5d4124824b07de)) (q (w 0x57c1768825106a 0x209609b87148fff 0x1b9a2c3c5770b0d 0x4dc38a82470a0a) (w 0x112c28687ff103e 0x11bc41d81888fff 0x20ee0538654906b 0x15962b385650001))) (q (q (w 0x159e0e981cb0585 0x138427383370965 0x20f602d883c9083 0x210e369871b0eee) (w 0x46a422c46f061d 0x140c3ff484781e6 0x1fc61c187f08fff 0x166a422c05b1089)) (q (w 0x15dc2d9459b8aee 0x1f2614f87c88b67 0xc42424c1730359 0x16c425c36508e2) (w 0x15de2bb85a8909b 0x6622d4c3650611 0x16c187459f8b3e 0x21462378776909f))))) (q (q (q (q (w 0x214e02d884b061e 0x6b22eac5d50631 0x184a13ec28d04fa 0x141c3bc46138c2a) (w 0xb64235830890ab 0x60429584ac90af 0x20740e58191035a 0x56240ec13f09ce)) (q (w 0xb429f82210376 0x63c4094859886a 0x216e25488589027 0x57c25185071085) (w 0x6ec0ad485d8576 0x217442fc53f0442 0x14a4248832b10b6 0xb3415d881309fe))) (q (q (w 0x216e0c7813f05da 0x90c0ad819b0301 0x56e0c7813f048e 0x63c09f885910bd) (w 0x2176283871a90b3 0x1433d415b82b6 0x8dc10e881302b2 0x12a4195852909fe)) (q (w 0x216424581bf02b6 0x12409f82cd10b6 0x143429383ad031e 0x56e17d844d0896) (w 0x19ee2e9859b0311 0x212a409c85308de 0x1c8c02d84710cf6 0x142c361467b8d8e)))) (q (q (q (w 0x216e41b830890b3 0x152c0c781370cf5 0x57c0a2815b0a9e 0x84030415b85da) (w 0x210c16c881290bf 0x142c37a481380b6 0x141c28586ec90c3 0x219628586e090c7)) (q (w 0x14ac27f825f07b1 0x129425181ad0656 0xeb40c884e10916 0x21842a58527075e) (w 0xbec0b9813f059a 0x1434225844f089a 0x1dc03c48678492 0x4a439086590cee))) (q (q (w 0x1de20a8137025e 0x160c434c6150b9d 0x20ee056883a90d7 0x1b7a436c0990429) (w 0x97c0d6486f8a16 0x14cc25583d909fe 0x122c40884370656 0x1ec1174811886e)) (q (w 0x1be438d836510ae 0x1ebc0608811026e 0x1da408c2ed059a 0xecc16680490996) (w 0x1240af813f1022 0x5d417d844d0896 0x4a433b481182e6 0x1034438c13710af))))))) (q (q (q (q (q (q (w 0x10dc407848b0656 0x924291881110c6 0x56c17d844d059a 0x219c286844b0496) (w 0xebc1d880769023 0x219c26588110a4e 0xb340ba81730496 0xbec22580490a1a)) (q (w 0x47c060822e80ef 0x15e42d581290cee 0x1b1c02d884b0b92 0x1b12408c2ed026e) (w 0x1962433c6f9107a 0x21d609b8873825e 0x6040ea81d31021 0x57c024813f0452))) (q (q (w 0x19dc14888169023 0x7ac31c8129049a 0x21d4408818b076a 0x60443381d503a6) (w 0x1240af813f059a 0x15d42cc84710e42 0x1b1c02d884b0ba2 0xde404543b585da)) (q (w 0x203c1738023004e 0x77c31c88430872 0x19ec0c581350296 0x132c1c58415059a) (w 0x17442ba859908e2 0xbb4363805b1096 0x19ec12086e08cf7 0x112c0af8137076a)))) (q (q (q (w 0x1dc0ad82fb089a 0x47c145864e876b 0x74c09781290ace 0xec4121818103aa) (w 0xed42a78527075e 0x112c024813f0a1a 0x12ac21b43b580ee 0x204606382308cf7)) (q (w 0x128c25381b70a7d 0x210c0a58812894f 0x129c36d86f51027 0x14ac19581ad101e) (w 0x8dc27f84910a52 0xb3429182430482 0x1ebc0af813f05da 0x112c024850d059a))) (q (q (w 0x5ec17d844d089e 0xcac4078812894f 0x9043c086db0dea 0xeb4293854f0a96) (w 0x205e17682cd0706 0x13fc29984371025 0x90411b86db0dea 0x57c293854f0a96)) (q (w 0xebc1d884a69027 0x143417688171026 0xbec226844b02be 0x204e09b8722894f) (w 0x218240bc1490299 0xf62430c813048e 0x6040d2824710da 0x219e2948049027e))))) (q (q (q (q (w 0x219c126821b0a75 0x128c195852909fe 0xebc291886109c2 0xbec227850d059a) (w 0x4fc0c081cb034e 0x1dc1da84a70092 0x2186225844d02b6 0x149c2a7854b1025)) (q (w 0xed4225850d10c2 0xb643e4885290c3 0x210c391870d0db6 0x149c407854f0a96) (w 0x21841c183ad0656 0xed42538181034e 0xbb4166815b00ee 0x1240af813f0a1a))) (q (q (w 0x1de17d844d0896 0x56e2b0855f0001 0x9041dac50b0ded 0x157e1218724894f) (w 0x4a43454561826e 0x210e15488108f93 0xed240bc14b102d 0x4dc3924853848e)) (q (w 0x1de281807710a6 0x33c429c829074d 0x57c176870f10c3 0x219e03b87630482) (w 0x1c3a2cbc6150b2d 0x219c1da48779062 0x33c11748678a06 0xfbc0af883e90f3)))) (q (q (q (w 0x219c2a780770e2e 0x904432487b85da 0x219e433854f10f6 0x160243dc0f50655) (w 0x4dc43345818c3a 0x208609f882090cf 0x21f624584910a6d 0x219c43fc3cb0a4d)) (q (w 0xe2c03b844b0a1a 0x90c3804077882a 0x20fa440c71710cf 0x1c5a441c71707de) (w 0x221638a83c5104e 0x1d82443c2cd0601 0x139c41ec6cf107a 0x2226176834905f6))) (q (q (w 0x2212413c39f104d 0x113c0b9817b026e 0x112c286852700ee 0x20b61cf882c9117) (w 0x222c0c0823b047a 0xc02445c049027e 0x223616684e70692 0xe7c44682ed1065)) (q (w 0x20fe09b883e9067 0x222c0ba82ed07de 0x1dc412488b82be 0x223c1e28822911f) (w 0x112c28685271116 0x20cc44687609117 0xa940f288169067 0x62c0c480c30196)))))) (q (q (q (q (q (w 0x16ac2cc822f0456 0x17242e885790aea 0x15d602d84711096 0x1d7436787010dd2) (w 0x20cc417872b0d4e 0x15e629382ed078a 0xd743db814b1069 0x15d43a9881d09c2)) (q (w 0x20c43a383ad00b6 0x1d3c36686ff0dce 0x74c2bc86a30e4e 0x20840c081a703aa) (w 0x222c12582470486 0x4fc28682ed0a4e 0x113c225804902be 0x15e62988077089a))) (q (q (w 0x1dc2bc854f1049 0x20761f78822902f 0xb341e2837d0fe9 0x2074024813f0a1a) (w 0x1c5a3fac3eb0a9e 0x57c176881d907a 0xbec1be87ae9043 0x124166823d1042)) (q (w 0x148c2bc47af82ea 0xd443fe88749043 0x153c024882d0f5e 0x8f42bc88170a96) (w 0x1c1211dc8210476 0x142438d47af8a12 0x20b62a788749043 0x20b43d4837d1045)))) (q (q (q (w 0x153c024813f059a 0x1fd40af82ed107e 0x15e42a7823b102e 0xf1409b88828feb) (w 0x57c176823b0fea 0x8ee40b85790a9e 0x6022bcc3c50fa9 0x4dc36347f58482)) (q (w 0x20b628086d2902f 0xc04192823b0a5d 0x10e2417c049059a 0x209c40e483185ca) (w 0x20c425984e30aba 0x20bc27f8381002a 0xbb4123821b0442 0x113c225815f0a1a))) (q (q (w 0x8ec124813f089a 0x72c0d2819b082a 0xc041a4831b02f6 0x12ce02481a7059a) (w 0xdf43d48247052d 0x4fc16684b3078a 0x6940cd823b0092 0x1243e98578852f)) (q (w 0x2222259c2cd027e 0x57c2918885104e 0xc0403b844f0896 0x52227c049059a) (w 0x13f41c08227005a 0x113c3e98397073a 0x924166813f0092 0x12cc14b817b0396))))) (q (q (q (q (w 0x4fc12487f5048e 0x14043a542978092 0x4dc1238714889f 0x1d5214bc077052e) (w 0x1b9c11d84b38a0a 0x62203bc077052e 0x1e1a271c14b08de 0x92c2ac86dd0aea)) (q (w 0x1e0c35f87430e4a 0x15d60af82ed0a0a 0x1fe427f87f70ff5 0x15d438586f90496) (w 0xf14024813f059a 0x1414387457586fa 0x143409b85748f53 0x1dc14b823b089a))) (q (q (w 0x15d643b8762889b 0x221a3e9c0f10211 0x13404447f58092 0x113428285748fef) (w 0x113611d815f05da 0x1fd63fa83c50ff9 0x8ec3fcc5050abd 0xb941ce47fb889a)) (q (w 0x207628487788ffb 0x1b3a413c1370ff5 0x3c404e482f87de 0x47c33948338166) (w 0xea41df82990182 0x185431385e70a8a 0x21342e685cf0c3a 0x1b0c2ac86f507de)))) (q (q (q (w 0x4dc3fd86e90dc2 0xd541a8829705da 0x205408f43bf85f6 0x4a414c8673023a) (w 0x33c1f783a90f4a 0x5d422686e90dbe 0xa5c02482ed077e 0x5d617d835506a2)) (q (w 0x1ffc2b0815f0ae9 0x8ec17682fb02ea 0xb3440f830082eb 0xc0609786548477) (w 0x8ec14b88270fea 0x124225807702ea 0x18942e440778a1a 0xa5e285875482eb))) (q (q (w 0x173c30a85e70fe5 0x112e284874a877f 0x16ac226c6250b21 0x15d62a584e68ac3) (w 0x1ed22d5c381072d 0x142c38a45cf8552 0x1fd628586fe8f6b 0x4223fdc50b0e8d)) (q (w 0x97c27f47ff81ea 0x17e41d3481584c2 0x140c37342338466 0x209e31184d28bf3) (w 0x47c08d835510f5 0x10da3d3c2cd0f4e 0x20f621c88358676 0x62a41fc839061d)))))))) (q (q (q (q (q (q (q (w 0x47c34048779016 0x220e1be839890f7 0x22161fe82a30a89 0x62a444c2fb0795) (w 0x2236238888b80b6 0xea23e5c7cb09a5 0x195a447c2f307fa 0x1bc0444891814e)) (q (w 0x225625b85409127 0x115a44bc61d0c4d 0x22662868475084e 0xeda2efc5df0625) (w 0x100c1db489b880e 0x11342f1489d8706 0x227e2fd86048bc7 0x9e613c82870359))) (q (q (w 0x1f0622387c1074d 0x131a2e8c89f0ba1 0x1f34220489f86a6 0x1e4418747cd89a6) (w 0x228e21384529143 0x134c452c61d0c21 0x183426a48a78c02 0x125445384429153)) (q (w 0xff43c548a7896e 0x22ae25b84408f17 0x110a456c4b709a5 0x225c30045498a92) (w 0x180e30a8602912f 0x108a30ac36b0845 0x101c21148af8812 0x100c20f48b186d6)))) (q (q (q (w 0x113622685fe9167 0x135c2e6c8a50b99 0x229602c83670626 0x115a45ac06f03b9) (w 0x3cc13148b785da 0x22ee40083a49173 0x14e245ec0f30211 0x12dc3a648bf893a)) (q (w 0x12dc22148c18ea6 0xff445d878a9187 0x22ee01f84568f17 0x2462c3370849) (w 0x144c22b41c5838a 0x8ca463c42708e6 0x1bc08f48c985e6 0x13542e683109197))) (q (q (w 0x192a466c367096e 0x17020f3c1e903ce 0xbcc22245c18b86 0x233e0da82088b87) (w 0x1f0625b82f30f81 0x234632681eb0f0d 0x234e31f81eb0ea5 0x5d62ff8175061d)) (q (w 0x107a2ffc61d0c01 0x9ec0d6460187d6 0x109c228461d8512 0x235e3c8831091ab) (w 0x236631c81eb0e45 0x10ea46dc42f0a6d 0x237e29b88dd89e6 0x57216cc2d90ef1))))) (q (q (q (q (w 0x1aa470c025037a 0x4f4470406b804e 0x8560a0821491c3 0x1322297c4910a5d) (w 0xb3418144c9891a 0x10a616884288607 0xb9a1c4c2cf0711 0xb2c17442e78596)) (q (w 0xbae16582ea85d3 0x60a0c0c13f0301 0xb341824183827e 0x131e24684c6860b) (w 0x12c2257c48b095d 0x4f40ae44b18916 0x56609e815882bb 0x21b240fc50f103d))) (q (q (w 0x123444f486d84be 0x126e244849a913f 0x5b20b7c13b02dd 0xb1c16e416d8276) (w 0x238e23085c285bb 0x229a447c0c9111d 0xca43d048a788be 0xd161fd83448f43)) (q (w 0x1f02452c1eb1149 0x73c3c647c188ca 0x1e3623288cc839f 0x20a6c1390299) (w 0x158c000456b8ad6 0x62b480008ac7 0x9420ccc59d0331 0x175c18c42518b6a)))) (q (q (q (w 0x16762ec83188ad3 0xd1a18cc5db0631 0x9421a3c6250bba 0x17ec2c242518c42) (w 0x158e30f85628b0b 0x171a0ccc61f0331 0x182c00045b58c36 0x15a630585688003)) (q (w 0x16722b5c5f10ad5 0xc8c00a459d8be2 0xb3e16780148647 0x52165c2cb0029) (w 0xb3400a42c5858a 0xb461688014859b 0x5218ec31d0029 0x1b2c00a43298652))) (q (q (w 0x175e39a80148b8f 0x522ecc7290029 0x1d1400a45db8e26 0x17c63a080148bbb) (w 0x522fdc72d0029 0x1ce400a460b8dfa 0x187e39880148c37 0x52310c6e50029)) (q (w 0x197400a46258c7a 0x4e009832a802b 0xcaa31ec6a10655 0x3c19540098012) (w 0xcae35c863c801f 0x21b2214c1430851 0x1a7c162463d8282 0xb460a182d0858b)))))) (q (q (q (q (q (w 0x175a2e3c68f0b8d 0x1a942ec45d78d62 0x176e34d85da8bb3 0x17c22eec6c10bb9) (w 0x1aa42fd45f18d7a 0x182e34b860a8bf7 0x187a30dc6b50c35 0x1a4c310461f8d5a)) (q (w 0x189631986248c43 0x1e8200ac6510029 0x11c44524633863e 0x73e00581ce8cbb) (w 0x18b4350c5b30459 0x12bc0e0853a8d73 0xe7419d84f50d97 0x1eb2372c7ab072e))) (q (q (w 0xbcc37746fd8552 0x1bd425b86ee8e27 0x9bc13986548e53 0x1b2e36585368e5b) (w 0xda40c6880b09ad 0x150a02ac1eb00aa 0x23840864369896a 0x1cd61b283128e63)) (q (w 0x1f6239cc1bf095d 0x6e629f853b0372 0x7f60fe81f30359 0x110a3a0c0c30ac9) (w 0x1e8625b874582ce 0x89c25784f70a79 0x434470806500ce 0x202e27a83bc8fb3)))) (q (q (q (w 0x61a267c4cf0a85 0x2032436c13b0272 0x2296294840d0706 0x23361c280d90139) (w 0x238605880f1041a 0x126e2ce86090935 0x14ea2cec0c30459 0x1c404346098a56)) (q (w 0x239e036811e91cb 0x1112000c0010af5 0xfd42a3457b82ce 0x2f416248e98552) (w 0xa7c38848eb816a 0x23be05d839691db 0x176a478c0bd072d 0x23ce004800f0026))) (q (q (w 0x20247ac49309a1 0x1d02040c06d00ca 0x38433b47418196 0x23e6063822c91ef) (w 0x23ee06382a90459 0xba247ec2990585 0x4341cd833d004e 0xacc45a48ff8176)) (q (w 0x4ec09c8188916b 0x600080ae9203 0x14ea057c05b0311 0xe6a481c22709ee) (w 0x16c188490586fa 0x242601682ca920f 0x175a485c17b047d 0x24360048013001e))))) (q (q (q (q (w 0x8fa484c13d1211 0x1c84479490f81c2 0x1c41b7808691e7 0x13040bd84529223) (w 0x2400785fa9227 0xe5a48ac75f0026 0x1e541164917816a 0x11340c549198b72)) (q (w 0x24760b381889237 0x150248fc2050585 0x75c0d64921896a 0x13cc295845708a2) (w 0x248e29f853b094a 0x14e23cdc5ad0f35 0x130422c49258a56 0x24a62818778924f))) (q (q (w 0xc3a495c5070dfd 0x217438a492d85a6 0x24c612086f8925f 0x1c3a499c00905d1) (w 0x8b249ac7050a02 0x16cc3034937853e 0x24ee31685429273 0x24f60c487ed0b21)) (q (w 0x24fe1be83c50729 0x25062a582910fb9 0x118c0b3891b0889 0x214623888509237) (w 0x6b24a1c5070ea5 0x15e20ffc1ff03ea 0x141c38a49458176 0x4dc43a871b128a)))) (q (q (q (w 0x2ec05e8014928b 0x25161238944928f 0x1c124a4c5070cc9 0x253637f894b8a0e) (w 0x1c924a7c5b311f5 0x251a4a8c71b0a02 0x14042ee4947816a 0x50440c832a92a7)) (q (w 0x6024aac2d1059a 0x255e22b845103ae 0x1dda4acc5010f09 0x16cc3f549439286) (w 0x59c3d0860712b7 0x25761c282ce8f43 0x257e0fb806f010d 0x208a4b0c5010eb1))) (q (q (w 0x14043b14963928a 0x89a4b2c9450eb2 0x88c1cb496789fa 0x149c27584ef0a76) (w 0x25ae2b0818892d3 0x131a4b6c24712c5 0xa74116496f869a 0xcec174429d818e)) (q (w 0xb24163830892e3 0x11241a9830292e7 0xadc0d282b88893 0xae624a87ca856f) (w 0x1e323e5c49d0a6d 0xf445d497585e6 0x25de30188aa9177 0x25e61dd83510605))))))) (q (q (q (q (q (q (w 0x25ee2878385077a 0xe6a4bec4271175 0x55421b497f86fe 0x1dc22944a18942) (w 0x109c21b498188a2 0x11d421384349307 0xef24c3c493130b 0x2d42e3498986fa)) (q (w 0x225c22140b5817a 0x11d421389809317 0x33c1d2498d8a1a 0x31406681c4931f) (w 0xd1a4c8c319074a 0x1e3c25d82ef068a 0xd1e31184d0868b 0x25d2311c4b7112a))) (q (q (w 0xf0c3ea499380ae 0x26563c783a68fab 0x150a4cbc5c90621 0x38c4c44999912e) (w 0x267606783a69337 0xddc18580570c75 0x267e16382c906ba 0x1cca4d0c42709fd)) (q (w 0xc0c4d089a38a12 0x85c31e83d7064a 0x143c1ea83d3076e 0x15342828742934b) (w 0x26a62818726934f 0xf144d5c50b0e4d 0x48c33c49a5934a 0xf5c07b80f90cb6)))) (q (q (q (w 0x109c39b40f987a6 0x26b62ad841e87af 0x26be1ca802b072d 0x3d44d8c12d0cb5) (w 0xf4c1ea83bb01ca 0x3e412387110a1e 0x1d0a07cc9a50dc6 0x4dc39749b38a06)) (q (w 0x1c4407c83c7136b 0x3e64d286e3048e 0x91c4d2c50b0dc5 0x26e612486c8936f) (w 0x3d433c49bb8dc6 0x92437149bd8cb6 0x2706097865a937f 0x26f6094812f1379))) (q (q (w 0xe5a4e1c5010e65 0xc2a475c3c911d6 0x16c20e89c586ba 0xf4c16382490d92) (w 0xb244ce85e710d2 0x16c4e28420938f 0xb2412485230d92 0x21a41e989c7058e)) (q (w 0x1cbc164899d0bce 0x271e1e48396938b 0x26aa4e4c9ad11d9 0x8b44e489cb8792) (w 0x26f439789c50dc6 0xb244ce85eb0b66 0x26f639580cf07a6 0x27161fe87a50755))))) (q (q (q (q (w 0x272605383e3071d 0x27361f7829f0f49 0xb244ce854f0e22 0x1cdc2bd86c8939f) (w 0xd9439f8479090a 0xb1c164845d0612 0x1b8a4e8c60310d2 0x3e44de49d38a0a)) (q (w 0x12d44c640f98df6 0x2756164899c937b 0x1caa4ebc6a10bd5 0xddc21049d9933a) (w 0x1d408f49db8aa2 0x1fcc1f787a480eb 0x1c4414f89dd8592 0x2786172893293bf))) (q (q (w 0x271606982c91389 0x278e00980090589 0xd3c08f49e586d6 0x144c1de49e78846) (w 0x27ae0df815893d3 0x196a4f6c28b0a7d 0xb242bd49ef81e2 0x27c6145853a8af7)) (q (w 0xe6a4f2c37113c9 0x102c03a49f38866 0x23c05c82c480eb 0x12dc4cc844093eb) (w 0x27e606789d693ef 0x26ba4f7c9ef0cf1 0x27f61e289fb86fa 0xa7c16289dd0e56)))) (q (q (q (w 0x102c19b89e093ff 0x27d420f8425073a 0x14dc12b80fd01f6 0xf244d784f50a76) (w 0x2786162873d0a9a 0x1cba500c5090dc5 0x258a4f0c9e113fe 0x2dc11389dd02ae)) (q (w 0x2776388829f0522 0x1cca4e0c9c1134a 0x270416249ff8a0e 0x3e438889e10e4e) (w 0xcdc00449c18df6 0x2692501c4250816 0x281612b80fb0522 0x2752501ca03083d))) (q (q (w 0xf1c39580cf13ae 0x14ac14f80fd1406 0x153439e853f0a76 0x1c9c4e0872f140a) (w 0xb1407c86fb13c2 0x15343eb49c18e22 0x10e4013810c93c3 0x273c10e852112c6)) (q (w 0x278439780b709f6 0x3ec27b82910fae 0x1bec4e0863d04be 0xe6a12fc2c501f2) (w 0x26ac4fa810d004e 0x153c162853b09ea 0x97c12386e30516 0x27061b6842292c7)))))) (q (q (q (q (q (w 0x9844e7c54f0a75 0x97c4b180fb04ae 0xd441de425f81f2 0xf141dd49638776) (w 0x15e44d549f58a1e 0x152c21687389407 0x1b8c113853b0a7a 0x23c28784ff1406)) (q (w 0x196a04cc0990136 0x1cbc20980f10262 0xeec18d853b0a9a 0x148c049809b0a1e) (w 0x26638880990a76 0x10b639985070e4d 0x4c44f74a058952 0x4c24f7c12b0263))) (q (q (w 0x14ec2a6872f138a 0x33c3504131853e 0x28262a6853a940f 0x1c4404c81310e55) (w 0x271433c4099939e 0xa7c096865b01e2 0x15e4502853e8263 0xf1c1dd84070026)) (q (w 0x1cf42a681310e56 0x24e049809b011e 0x24e04989ef0e5d 0x1cbc4e583971355) (w 0x91c098c6e3025e 0x1f0e1e387c29357 0x1c4404d89ab0cb5 0x26ae04784eb0126)))) (q (q (q (w 0xeac2f585b30f59 0x280c39580d307fa 0x26ac07886790552 0x24c38882470dc6) (w 0x23c164809909d6 0x26628685268127 0x27224d5c4751345 0x49c33c45718ae2)) (q (w 0x26c64d880f1138b 0xa2c14281310cb5 0x26c04989b10e22 0x3e437d825f011e) (w 0x24e1238710811f 0x1c44098c24713a5 0x23c3a189b504bf 0x26d609b87109363))) (q (q (w 0x27924e4c4690af5 0xb244fb49cb8e7a 0x181441b8844939f 0x18a43e2825e93cb) (w 0x9244e9425f8c06 0x97c2bd89ef8d92 0xf244d449f787d6 0x143423c85271407)) (q (w 0x27de2ab89f70e6e 0x28162bd805b02e9 0x1434505c4790a4d 0x283e2ab841a941b) (w 0x27de4e589f71406 0x262501ca030e85 0x4c43a14a1188ea 0x284e23a89c28263))))) (q (q (q (q (w 0x285628687430a4e 0x26a250bc9c30e85 0x3c416281571062 0x9cc093865b0cf2) (w 0xb1614f85c1057e 0x47c200839f01cd 0x66433c80f10bde 0x9c413481270cb6)) (q (w 0x1a7418a82bf04e6 0x23c3a183170e76 0x2232073c9b1082a 0x74c07385bb0b2a) (w 0x114c0af818103aa 0x1f142a184b5097a 0x285c21382c50c5a 0x1b240f48a150a42))) (q (q (w 0x1b8c39b82490a1a 0x1c4414f8505139e 0x27dc39f8a030262 0x23c3a180f91362) (w 0x33c1d540e78df6 0x19e4204872b04d3 0x1f1431385e5024e 0xfac16481310e22)) (q (w 0xc561e389d884e3 0x1bec4d8827101cd 0x109c16240e7811e 0x119c23687370e66) (w 0x18b412486c903d2 0x117428287c50dc6 0x11c4364431787d6 0xc5c388824b0757)))) (q (q (q (w 0xc561648314862f 0x1caa25ec2c904d1 0xc5425e85270a1e 0x18ac3e280928d3b) (w 0x1414371869d0bd2 0xfac18b873f0aae 0x272c507409388ba 0x119c1eb82c4862f)) (q (w 0x1c44364873f03d2 0xf241238249062e 0x140c28087270e66 0x11742f585050dc6) (w 0x11c439f42c58126 0x24c12483170d92 0x1d0c07382c5062a 0x1bec4d880f9011e))) (q (q (w 0x23e047874313a6 0x24e1db80470775 0x1f842bd8a130e6d 0xb2402d830f0b92) (w 0x1d0c22e86fb058e 0x1b2424189c281cf 0x2802073c74301ce 0x10a440a80fb11de)) (q (w 0x24c1e9800b0e66 0x23c1e2837d0a1e 0x210c33c40f98e7a 0x20dc426872f0812) (w 0x59c30386050b66 0x120c39f86c90af6 0xb2439b80f908fe 0x143c049845d0df6))))))))) (q (q (q (q (q (q (q (q (w 0x3e604783c506fa 0x14f41ca833b095d 0x3f40cf825704c2 0x11e423a83bd021e) (w 0x24c1e980f905fe 0x23c005837d078a 0x27fa073c0e70a1e 0x3e6073872708ea)) (q (w 0x3ee16382c90b51 0x59c3f589b70e21 0x1b242bd86070b66 0x120c4ff40fd88ba) (w 0x1c9c07c873701fa 0x2692073c6fb01ce 0x119439f40f98492 0xdf41e2809281fb))) (q (q (w 0x5d44e4410f8a1e 0x3e4364805b08d2 0x43c39382c70592 0xfac12f89c884c3) (w 0x3f212fc26113de 0x98628785270a96 0x1c44162c29f139d 0x152c2a782610e7e)) (q (w 0x142c393881f078a 0x26e2130c6fb0dc6 0x2814364431588d2 0xb2413083150492) (w 0x97c3a186fb058e 0x97e073808f0df6 0x11440be8357098d 0x11ac399426188ae)))) (q (q (q (w 0x5dc1d54315884e 0x1cfc18ac31508ae 0xbfc287854b062f 0xbfc28783148757) (w 0xa043ee82e6862b 0x127432d817d086a 0x1ccc09788c7084e 0x1cfc07c86c908de)) (q (w 0xc39e869f062a 0x1cbc40f872705fe 0xc562878527078e 0xc5207cc0f90d91) (w 0x143c18b43158756 0x256c316431785fe 0xa7c4c684b50a86 0x15642ab87110e5e))) (q (q (w 0xeac40f89a88757 0x5dc364846f0e66 0xc5c18a874302be 0xf1c2ab8526862f) (w 0x22644e143ab8a1e 0xc543a1831707af 0xf14216431585fe 0x11641ab8412862f)) (q (w 0x24c06f804507a6 0xbfc2878317077a 0x9c2214c42709f2 0xf1c29380930a9a) (w 0x9c628784f90852 0xf1c1dc83ab04c1 0x143c17f8457008a 0x1c9c2a589b28853))))) (q (q (q (q (w 0x143c1de837d0a4e 0x16a624e84368af7 0x62428181450e86 0x16c18785d30b36) (w 0x15ec1e2872713fe 0x115c0af82c70592 0xb9c21c457b8a1e 0x140c0a28743101e)) (q (w 0x27fc02d859b0312 0xf144b987270ba6 0x1a7413083b88d3b 0x1cbc2bd873f06ca) (w 0x1140bb86c90852 0xc54138845702be 0x39c12f873705fe 0x143c04780030df6))) (q (q (w 0x97e02283bc81cf 0x1c42098c54f0261 0x17a431581310f8a 0x9c616487f307de) (w 0xc5618787911339 0x1b24238857b80b6 0x1a7616382c90492 0x1d0c39f85050dc6)) (q (w 0x9c4397854d0aae 0x14344d5852684e3 0x1cfa39dc69d0dc6 0x1bec138873b1416) (w 0x9c628680e70e56 0x1b8c12388ed0459 0x27542f585b30a16 0x1cee3958727019e)))) (q (q (q (w 0x1cfa463c2471369 0x213414587330f9e 0x4bc364865b0a12 0x1d0c14f87110496) (w 0x231c3718505045a 0x17ac2f385b310d2 0xf2439787f3019e 0x1cee39582c90e76)) (q (w 0x9c437d80e70a46 0x1c4423282c484e3 0xb162ab855b0e7e 0x180c28589c91375) (w 0xf2439389d50bce 0x1a7439f48c78e5e 0x23b611084368d3b 0x149a4adc3eb0835))) (q (q (w 0x1eac1ce84ef085e 0x271c4d4c6e5134b 0xd2c1b8800e9363 0xf4e20f842507a6) (w 0xf4c1ae80fd0611 0x26742f38869084a 0xb14163873d0592 0x1cac39b88c70e5e)) (q (w 0x1bec04780e704e2 0x1b240b38860811f 0x1cac4ef82c90496 0x9c439b86fb01ce) (w 0xfbc3e2408f811e 0x1fcc40085590e22 0x231429f40e78592 0x9c600789ca81fb)))))) (q (q (q (q (q (w 0x24921e9c00f13c5 0x1cf413847f3893a 0x1cf41e9427186d6 0x2006201840707a7) (w 0x1bf2430c29f057d 0x14da37ec0d30fde 0xcdc3f7c39509ea 0x25dc2d748c5866a)) (q (w 0x121447c87370e7e 0x149c33c845d08fa 0x269c164850f0812 0x27e425e48c7853e) (w 0x1cac463824c91f3 0x85c15d829f11f2 0x2712463c3eb0df6 0x179425e872b0812))) (q (q (w 0x156c38887c50c4e 0x1bec20e83eb084a 0x11e44e48736897b 0x2496067893691f3) (w 0x22aa4bbc24b0e22 0x120c4d148ab88be 0x7b41b384d49347 0x101437e867886cf)) (q (w 0x274a33cc3eb0592 0x140c393837f11d6 0x26de1c1809291d7 0x1cac4ce87910615) (w 0xb2402d88eb136e 0x12f41ae86fb058e 0x57c22d87368f23 0x166c3f0818b1392)))) (q (q (q (w 0x16418685d30b92 0x1cfc31d847103d6 0x9c41b6834d0692 0xb1c164879107a6) (w 0x1e4625e835d0df6 0x27240af83d70e6d 0x17242cd87e10316 0x7ac02c830d0ba6)) (q (w 0xd2439f863b08e2 0xb241e9827106da 0xf621ebc35d058e 0x23c3c884f309f2) (w 0x1e4637d84bd07ae 0x23c27584ef07b1 0x12f437d83d70f22 0x1e462a6841e87af))) (q (q (w 0xf4a1ebc3d70e86 0xd2c39583d38cf2 0x12f437d83d71002 0x1b8c4d1852687af) (w 0x19e61eb86c90492 0x1b2433c89a7137d 0x1f942e443d787ae 0x181441b89728cf3)) (q (w 0xb2423284410fcb 0x143439b8801896e 0x23ae1eb84bd06ba 0x23ac39f83d904e1) (w 0x13bc27584bd011e 0xd2c1e9408f87ae 0xf5c287872b011e 0x1c42047c4bd0df6))))) (q (q (q (q (w 0x92412586e3118e 0x237c462842c84e3 0x261450b8337066a 0x6344e481450e6e) (w 0x174c2e4859b0fc2 0x11c402c81eb061a 0xb1c16482710d92 0xcdc19a835d0df6)) (q (w 0xdcc31d83710e7e 0x16620f84bd011e 0xb1439b8985142d 0xcd419b80590a9a) (w 0x16637d84bd011e 0x6d433d408f9406 0x1fcc29c81ad09e6 0x137c27481d1051e))) (q (q (w 0x1a7c4cf849d08fe 0x1ccc34e854d0e7a 0x142c371808f0a0e 0x1c9c4ce85e710d2) (w 0x1641e383c90e56 0x1cba02cc6fb0592 0x21a422e805901f6 0x1bec4ea896c811f)) (q (w 0x23c2f380590e5e 0x3ee3f289c8811f 0x1bec04784750e6e 0x164397836508ba) (w 0xd9422e80fa811f 0x3ee37d80590e5e 0x1b8c07d89ab0e6d 0x19e44b9408f811e)))) (q (q (q (w 0x1cbc1b2845d0592 0x1b2423e873700b2 0x92c4da408f811e 0x25ca07dc0590e5e) (w 0x1b241b28471077e 0x16439782c901f6 0xb160f484d484e3 0x91c4c68711096a)) (q (w 0x142c4e486e30e6e 0x172441b87e10c2e 0xb24238884d062e 0x16439783650df6) (w 0x207c293872701f2 0x23c138872b0a1e 0x132c298856c811f 0x1c4207cc059011e))) (q (q (w 0x3e604780f90262 0x26d2098c29f0a85 0x23c07c87430a9e 0x22a047c0590e5e) (w 0x25da07cc37500ce 0x1bec4ea85eb0b66 0x143439d852684e3 0x9c436489c90e6e)) (q (w 0x27542f3860313a2 0x1cfc37d839f01ce 0x39e02c872f011e 0x26ca138c2910f9d) (w 0x2774173430d8522 0x22fc27984f7086a 0x140c3a1849d1282 0x1b8c4b68247061a))))))) (q (q (q (q (q (q (w 0x196c047873f0a16 0x1cac40f8727025e 0x16439786fb01ce 0x39c2ac89b481cf) (w 0x164397808f0e7e 0x11740ba88f880b3 0xb1c164805b00b2 0x166047873f0df6)) (q (w 0x16602c80fb0d91 0xeda047c4c309c1 0xe0c1dd40e78606 0x10e44f5843481f7) (w 0x15443e7417589f2 0xc3628b823e8593 0x56218bc31f0825 0x18ac44243bf837a))) (q (q (w 0x4c2ec43d38bd2 0xf5e3a8800f0012 0xee41dd82ff12b9 0x744263442d8a26) (w 0x13040f884e0897b 0x12b22b6c53f0502 0xa9c3e844ad8a2a 0xf24293463b854a)) (q (w 0x1f3c29583388cb7 0x114421b81d70a6e 0x14342138899093a 0x56219cc4790aae) (w 0x10d40dd8679805a 0x14dc27984370d3b 0x1bee2a5849d0f9e 0x14fa399c2910cb1)))) (q (q (q (w 0x8b239bc28b0aa6 0x94c0d6473b819e 0x1cf629d85370382 0x17a439fc3ef0749) (w 0x113443647e58b62 0x1aec17981e9088a 0x117423a847f0d66 0x17a44ce47f38276)) (q (w 0x16c42f483a4918f 0x1a423d6c7ad01a6 0x18b43cf48eb8a0a 0x1afa4a0c5b311f3) (w 0x1404357495d8a0a 0x1136226844292e7 0x170a4b9c47512e5 0x4ec05745c38276))) (q (q (w 0xfac1d249778272 0x228e0bd88a2933f 0x260a4d1c3ef0a81 0x180c22149a7893a) (w 0x1f3c35749ab8b5e 0x1a34238846f0d76 0x1aba4d9c54d0492 0x11bc35986bb134e)) (q (w 0x26cc110846908e2 0x269e22e82490d1a 0x269c49ec05b1279 0x90434a81390276) (w 0x269c1238698934f 0x269c124868c934f 0x20a641483a4934f 0x1a624d9c1550cf5))))) (q (q (q (q (w 0x26d63558247026e 0x17fc22149a7934e 0x1e7c25b898a8bff 0x1aaa4dbc13b1317) (w 0x165c44649b9826e 0x1aec0f487eb0b5e 0x1a5409d89730756 0x1a344d386bf0482)) (q (w 0x25ce12386990492 0x1aec14f8467136d 0x1a3412086950aae 0x26de12386990492) (w 0x2ba3f6c13b0fd9 0x149c22e87ed0b22 0xf1c4b986b3136e 0x90434a81390276))) (q (q (w 0x1a64124868d0a1e 0x4ec49e40af848e 0x1a3412386990272 0x11a412086950492) (w 0x150a3f6c2490d1a 0x4ec3f5829f0b5a 0x263425a82410d2a 0x1aac4b287ed0d66)) (q (w 0x269c1238699015e 0xcec17340af873e 0x12dc22689008fd7 0x11d434686b300b6) (w 0x1fb622e813b0906 0x2232480c3eb1129 0x1a342ab86bb03d2 0x165c12386990492)))) (q (q (q (w 0x1a9c067822f0b5e 0x4ec1208695015e 0x1acc23485c2927b 0x140c351865b0a1a) (w 0x92434689a70d7e 0x33c11785af0c06 0x90434a80af0d4e 0x25da49ec93d0276)) (q (w 0x16bc2cb893d08ba 0x92434680cf045e 0x1a9c12086950276 0x4ec43c40af815e) (w 0x4ee09d88c290f3 0x21e2057c0af1369 0xb9a3f2c0cf0fca 0x5cc493493d893e))) (q (q (w 0x23ae05788ea924f 0x114c4b2c353110d 0x25de25a84d092e7 0x12ba09dc13b0d65) (w 0x1a42257c33f0386 0x105a4d3c0af0a16 0x1e5443c49b587de 0x99404f82190b46)) (q (w 0x144429d83970d2a 0xf2432d84eb09de 0x2bc34881390a9a 0x23ac35f89a70d46) (w 0x90c3f286948273 0x1aba355c1390d56 0x4e44dc47e58a12 0x1a4209cc6ab0d32)))))) (q (q (q (q (q (w 0x1f92355c0af0a12 0x2bc34889b78906 0x1fcc09c49bb8272 0x1fcc35586ae8fe7) (w 0x1fcc12186988fe7 0x21e23f9c9bb0d1a 0x1acc2e186070b66 0x1a5435586af08ea)) (q (w 0x4e609c845d0fe6 0x10922e1c1ef1125 0x145445146958696 0x1ace10788b88d57) (w 0x25723f9c2d31309 0x21e605786910a96 0x21e440f847f0fc9 0x269c35180af0d22))) (q (q (w 0x1aba3f2c1390d4e 0x1a9c40f85090fda 0x1a443f286bb0272 0x153c4ae47ed815e) (w 0x1fb605786910fda 0x4ea43cc54d1371 0x207c28486af08ea 0x16443f081390d4e)) (q (w 0x7a4057869110da 0x1afc43c87e50d76 0x11c43f6869911d6 0x1afa09dc7e50d76) (w 0x1a6440f88eb10f2 0x1a3409c86a70496 0x4ec34689b70276 0x1a8a09cc0af0d22)))) (q (q (q (w 0x2bc34881390a16 0x13a41a684c8815f 0xb4173413989c2 0x128c1b884e88277) (w 0x1a4614587dc8d1b 0x1a4234cc37d13e9 0x14344c046918aa6 0x1a9e28787c28d47)) (q (w 0x266a357c50d1341 0x11ec49345178a2e 0x1afe005897a8d77 0x73a3e1c54d12d1) (w 0x122424d41cf864a 0xd161fd83448937 0x11622b6c47b0ad9 0x1d1222ac45509da))) (q (q (w 0xe0448b445988c6 0x1d161e487c288c7 0xd1237dc47f0df5 0xcf4085434586c2) (w 0x240c27a89f28f87 0x2ec148853b0a7e 0xe6c01689708fbb 0x1f5c481853f09ea)) (q (w 0x1be23f2c0bb0522 0x12bc08647ed91ee 0x14a43eb486d8a7e 0x152c3e7885c90f3) (w 0x152c3e787e50e2a 0x11fc49748a38522 0x23de19d853e91d7 0xe5405e822305d2))))) (q (q (q (q (w 0xf144b68719138e 0xc4248bc71706fa 0xfac41b841b06ba 0x33c47187930c0a) (w 0x24c402d82f302ce 0x33c49846058792 0x181443a8718924f 0x245c38d845d1146)) (q (w 0x1c742a5847f11d6 0x181624286c708f2 0x1d1438c88a310e9 0x1e8c4ce47458c0a) (w 0x23ae17980ed0f47 0x29c48bc0cf00b6 0x92436388a30cb2 0x1d1438a82410df2))) (q (q (w 0x2674176833892bb 0x3b42be878f10ba 0x143429383cb00b6 0xe7c067895d0e3a) (w 0x29c37c87210d36 0x228c32c87450e2a 0x181412082490d8e 0x4bc38c43398a96)) (q (w 0x196419c87170756 0xe9a19cc6051146 0x8aa302c2f3018a 0xbcc2204745849e) (w 0x257606780ec9147 0xe9a486c7751219 0x24e4117496985e6 0x14043ba497b91c6)))) (q (q (q (w 0x34c1fe83a49303 0x1a5634a841e81a7 0xafa4cdc3c30729 0x2248cc29f1232) (w 0x14da4d3c37306da 0xe6a4dbc6cb0956 0x152c29349b989f2 0x2bc0ad49bb8a1e)) (q (w 0x158e057856282b7 0x15920e2c0af0389 0x2bc2b54565815e 0x168605785a08ad7) (w 0x6622cfc0af0b3d 0x2bc3e84199815e 0x605780008fa3 0x26423a0c0af0e81))) (q (q (w 0x2bc31d4991815e 0x18ee05985c6815f 0x5b62b5858f02d9 0x187a2c7c36509a9) (w 0x1dac0098009001e 0x270e0e28318937f 0x4324e2c4f70a6d 0x21220e1c1c30382)) (q (w 0xc0c1dc4849827e 0x69414a49c9885a 0xbfc22b49cb8336 0x270a4e7c51302ee) (w 0x13ec13149d185aa 0x165431349d389e6 0x59c2a1818713ab 0x14e24ecc4b708ce)))))))) (q (q (q (q (q (q (q (w 0x10da29cc48b0922 0xc8421a89dd8276 0x632190c48f0916 0x12422849df8296) (w 0x123c24689e388a6 0x25ee0b3897a93d7 0x8aa4f7c5030ea1 0x59c40849f382ce)) (q (w 0x27d63d8879e9023 0x3b24fbc0ad01d9 0xdf407349f98b0e 0x1f42073c50f021e) (w 0x59c0c549ff8932 0x280e28486f29403 0x153c29c4a05848e 0x282e17983088a73))) (q (q (w 0x14e437985050f09 0x1e12160c2c1048e 0x142c37945398a7a 0x10dc33c84349427) (w 0x123c24581a1142b 0x155c1bb84de942f 0x122c24686a30ed6 0x10c03c4a19891e)) (q (w 0x28641044a1b808e 0xb040d381a1040e 0xfbc4e683a89433 0x287e09b876a943b) (w 0x286250bca170ee9 0x69c0d0820908f2 0x6442294a198582 0x123c246850d08fa)))) (q (q (q (w 0xdf44cd41919432 0x99413785389337 0x284a29cc48b0922 0x2442bc4a138492) (w 0x143c1be84ff042a 0x14e448c80cf0ebe 0x123c0d584910de6 0xb04390870b03be)) (q (w 0x91450987510492 0x149c2ab8a1e8a73 0x1c840d381a10412 0xddc50f47518582) (w 0x1d4428c8a1389be 0x824103848b091a 0xb0439081a70342 0x1d7c1be83208ea3))) (q (q (w 0x1d4629c87508643 0x284a50cc5090ee9 0x1c84245848d0a46 0xb040d08209040e) (w 0x81e29c8751034e 0x1dd429cc2411405 0xb040d0820908fe 0x246a3a8c207034e)) (q (w 0x6443bd81df00b6 0x280c3a8870a9407 0xbcc23f87750db2 0x69c16081a10412) (w 0x1d460c8877b040e 0xb04501c1370e41 0x82423f8a189427 0x81c0d382c10342))))) (q (q (q (q (w 0x1a1c06087de9443 0x16443ca88110462 0xa7c48d818b05da 0x1bcc120870b02ce) (w 0x1dac1e3805b1442 0x1dd43a8875f1426 0x68436c820908fe 0xb0439081df034e)) (q (w 0x81c22e81910ef6 0x6864fa860c8323 0x6540c842c18b1e 0x16c0c64191840e) (w 0xf40c98182832b 0x64e024825e8307 0x10da103c0490605 0x285a12fc48f0916))) (q (q (w 0x14e612082450a72 0x143422989eb0301 0x124429b87848ea3 0x12343a847df8916) (w 0x1bca0d3c48f034e 0x204612387518a0a 0x246e3ef82490ea1 0x27643ba814504bd)) (q (w 0x7a43bd8167114e 0xa7c48d86d9034e 0x1e043ef88110e42 0x122c246819109c2) (w 0x1e1229cc5390e16 0x1f7e29c854f1022 0x228a379ca190de5 0x1ae42a348118fc2)))) (q (q (q (w 0x151e1f780cf053e 0x1c8429c854d143d 0x246e4ac88a78fbe 0xfbc50e843f100d) (w 0x10fe067829f0a8e 0x87438584ff0642 0x1f7c39084910482 0x1a8c3bd85390a32)) (q (w 0x1dd412f848f091a 0x229c3c287511236 0x1dec0f489d88643 0x1c2c0d386d9053e) (w 0x1f7c39082410492 0xc843b585570f02 0x1dd412f81450a72 0x229c3c287511236))) (q (q (w 0x97e0a28218834f 0x1f02190c2e90729 0x1e2228cc167019e 0xfbc4d186270bca) (w 0x1e261b289b48a73 0xa7c06786b90f89 0xe8e1d188948f83 0xe8a3e2c5cd120d)) (q (w 0x148443e43a385e6 0x281450147df834e 0x69c3c0847f0eea 0xddc0998648900f) (w 0x281439088070ed6 0x1e0423f84e50eea 0x14840c8848b091a 0x25044f94191834e)))))) (q (q (q (q (q (w 0x85404a86be8917 0x13fc1be89ee812b 0x1e1429c875f012a 0x123c0d584910fbe) (w 0x12dc123851b0a4a 0x1dd423a877b0322 0x25612181a7140a 0xbcc1178939088d)) (q (w 0x39c4f741ab819e 0x1a1c0d5875f0812 0x1f7c3c2848b0552 0x12dc0b380950ed6) (w 0x28143ba84750ef6 0x92c12186d90e16 0x69c292845d064e 0x120c37940958322))) (q (q (w 0x26020d5c1a70492 0x1f7c3c281a708ea 0x1e7c4ea888c834f 0xc9e0f4829f02ce) (w 0x122e3cf87c7057d 0xc9c38582410ea1 0x6ac36c81a70ef6 0x1c840c887df0f0a)) (q (w 0x10c1814095812a 0x69e3a0859e8323 0x9a20d5c02902b1 0x35c419426987de) (w 0xc4a246c3810422 0x5942b2448f80b6 0x6c426844918b3e 0x1ec444a44e589aa)))) (q (q (q (w 0x19263c7898e8a37 0x1ff2343c55513d9 0x57c22346d98172 0x1c2e1b284168de7) (w 0xfa2390c78f0e7d 0x2721f4c5690bda 0xa1439945698162 0x6340e4816e8bdb)) (q (w 0xdc0c4416f8312 0x7262a88270806f 0x9c616d82ef1385 0x632399c17f08ad) (w 0x53200cc0190036 0x1be200dc14b028e 0x167a0a6c6570516 0x9c22cfc1e503c2))) (q (q (w 0xda138c2d505ea 0xc40c440338066 0xc601983a7006a 0x862012c025077d) (w 0x111a019c14704ea 0x13cc21a403582ce 0x346068822c806f 0x6b20a3c4ab02b1)) (q (w 0x25415541ad812a 0xefe04a88408557 0x9f2140c0950501 0x254404427d812a) (w 0x9e604a82788e83 0x18723a8c0950f4d 0x254147461d812a 0x2604a8008851f))))) (q (q (q (q (w 0x7f20dcc0950371 0x25400741fd812a 0x4e04a8012801f 0x24ca3afc0951245) (w 0x2540ff476b812a 0x1cf604a873c83ff 0x269a2b6c0950ad9 0x2544244775812a)) (q (w 0x1dee0048620812b 0x182a3c0c1e909ad 0x22d23c2c0090026 0x1e9e0bd81f70982) (w 0x186a3e3c0130bb9 0x1f7e0048013001e 0x1dee009800f0ef5 0x1ff600480130b8d))) (q (q (w 0x1f1a403c0ad0dbd 0x16823e3c009001e 0x1baa133c26704da 0xbd41d3426d815a) (w 0x20ce05686f49013 0x2022420c0ad0dd9 0x7ec0d640d581aa 0x3cc0d6480983e2)) (q (w 0x43408480651093 0xac40d6487d8502 0x6ec29f42b18566 0x1ff600787fc914f) (w 0x13523c2c00f0f09 0x22f40d644b98972 0x22f60468620916b 0x2742483c299023d)))) (q (q (q (w 0x37430f42db85b6 0x2ac0e2491b81ae 0x102c3bd49238146 0xdac2104933880a) (w 0x211c0d649398aa2 0x127401b48478562 0x25663e58481006f 0x115a0ffc1ff0585)) (q (w 0x260623e897392e6 0x198a4c7c89f08a5 0x18ac44a49a3814e 0x152625b8548934f) (w 0x22542a089bd0ddd 0x27460a7867a936b 0x26724eac4c108a5 0x102c49c45738ae6))) (q (q (w 0xfbc4e683a49273 0x2024f5c0cf13b3 0xbbc4cb408180ba 0x15443e549ef868a) (w 0x127424084369407 0x284e25581ac940b 0x150c50bc4b508a5 0x287e40782e69433)) (q (w 0x17aa29cc4b70a71 0xac3f549f993f2 0x1c3a3f5c439086e 0x5ac1194a218a06) (w 0x140c3b7423385f2 0x187c017856a85f3 0x2060fc80809447 0x27fa0fcc5070ec9))))))) (q (q (q (q (q (q (w 0x22ec4c04497892e 0x1c4c450896893ff 0x16cc2ce4a258dde 0x25a411985eb05b6) (w 0x131c2284233819e 0x14344c0888702e6 0x28a628386ec944f 0x28ae37787291145)) (q (w 0x28b632a828b0dc1 0x1b7c06789d90dc1 0x33c4eb83a4945f 0x35417a88a09463) (w 0xc6417783149143 0x1f02177c8a11246 0x3c51348a187d6 0xdb436584f30a52))) (q (q (w 0x4cc210863706ee 0x28ce23e86f70a9a 0x1d0251ac2491451 0x5dc50b4a3785ce) (w 0x1bd4513861709a2 0x276c1b68427106e 0x3ac31b8a250626 0x1084241839f0266)) (q (w 0x12d446a4a178a9a 0x107c28e8a16944b 0x153412586e1019e 0x28ac1768a24942f) (w 0x180c309830909a2 0x1bd439d85af10d2 0x14741ae833313b6 0x107c21083e90c6e)))) (q (q (q (w 0x1bdc2a6812d0266 0xf3c1f586eb0a06 0x33c3d9838d07f6 0x92c3708a350906) (w 0x92412280590dbe 0x1b8412286df053e 0xb9a199c2490496 0x10d421b833502a6)) (q (w 0xe36241853709e6 0xb6c4ce804f11ad 0xe342498a1704e2 0x164051842106ba) (w 0xfac1fb83fb146a 0x91436f80cf0f66 0x140c37b854d0716 0x1782027c2490dd6))) (q (q (w 0x231a138c38f140e 0x8b444c85b105da 0x1bbc2138439031e 0x120c02c82d30466) (w 0x1ecc1fb83fb146a 0x92412286df019e 0x91436f804f04e2 0x1b7c14f83330492)) (q (w 0x92412586e1048a 0x92c06786e113b2 0x13e12282490dbe 0x14ac0d6809513a9) (w 0x275c4b4423389e6 0xcce285804e84e3 0x110a1e7c2f51385 0x57c11743e99332))))) (q (q (q (q (w 0x35c06e85dc8bc3 0xbcc4ca89968e77 0x13441698986918f 0x261e159823e91af) (w 0x26024cbc3710849 0x27540d649818a1a 0xac411f84fb041e 0x227c4c649c38a2a)) (q (w 0x1aec140875e93af 0x4f450286bc8d77 0x6e0a4801a93b7 0x114a502c28b1411) (w 0x214a503c4c50ace 0x114c228815f05da 0xd441a4842090a7 0xd5c1ac8078942f))) (q (q (w 0x104444c4a25898a 0x25944ab4a2783b6 0x221c0eb889892cb 0x11d44314a2b898e) (w 0xe2c1e58527048e 0x28d620a854f073e 0x1bbc36f80cf0f25 0x1b0a3c9c3ef048e)) (q (w 0x90c3c98a39848e 0x28d61998a350a16 0x226251dc9f90749 0x25a251ec2ed02be) (w 0xff451d496993f2 0xb1c16d49f98192 0xb6e12386ea858f 0x6b451fc56713a9)))) (q (q (q (w 0x13cc295886d0386 0x20ec1458a090d0e 0x153c12385250d26 0xa2c4364a41813e) (w 0x91c23c883b1487 0x27c2a78a410a4e 0x7440ec82c29483 0x12ac0d6856708a6)) (q (w 0xa2c50486870a56 0x109c12386931076 0x159e2a78a4108ea 0x11402089070461) (w 0xbb444c895702be 0x15f43ca878f074e 0x28ec076867307d6 0x16c23a842713f2))) (q (q (w 0x91c36f86ed019e 0x1a1a020c5670a0e 0x1b7c41d851907e2 0x91c2b3c5310dde) (w 0x245c36f49078a0e 0x241c12389178dde 0x28e428582db0082 0xccc51a82430a16)) (q (w 0x10dc1448678920f 0x1e4a4fcc8bf086a 0x142c48385110a1a 0x1e4e199850b1472) (w 0x1bba514c2471451 0x159c48b4a35848e 0x28a421582db048e 0x1e4c48385110a1a)))))) (q (q (q (q (q (w 0xccc2858a390a16 0x91c12186de85b7 0x6242f1899c8acf 0x114c228815f05da) (w 0x16c28c871d098a 0x21b421884a911e6 0x6fc0d682410df2 0x14fc279852b028a)) (q (w 0xccc36387d71206 0x27c19c87230d36 0x29c32c88790bda 0x178e16d850b0dc2) (w 0x22542a089bd0e39 0xfbc1d285e90c56 0x1be42f088988a83 0x1e3c1d3824105da))) (q (q (w 0x25a42be871d0f2a 0x141c38d805b01da 0x1b8419986c70bc6 0x1b8449382db0a16) (w 0x1c6a2f0c2db0a16 0x1c8c28385418a82 0xb6c28586e10672 0x1b8449385e10f72)) (q (w 0x1c8a2f0c2db0a16 0x142c37083390a32 0x1434288871d0df2 0xccc16d86c70bc2) (w 0x1786283877285b7 0x1c7c28582470de1 0xe2c43f42db85b6 0x11742a78415073e)))) (q (q (q (w 0x22e40d645e385b6 0x1e4e1ab88468ee7 0x131a3ebc17b144d 0x1e4e15887d70f26) (w 0xb6c363846d0a81 0x92406783390e46 0x24c42f1850b0dc2 0x15062f1850b0dc2)) (q (w 0x1bac36180410ddd 0x90c12582470a16 0x11a442c40418a82 0xb6c12582470082) (w 0x1506215885c8083 0x11c439183390df5 0x92443245e3830a 0x1c6c2f187d78d8e))) (q (q (w 0x10602082db0a82 0x19e22a0c50b0ddd 0x10d421b8289050a 0x14342858a34850b) (w 0x1bd41f889f88bc7 0x14c4233850b0dda 0x153c27684eb08ba 0x216412582470bc6)) (q (w 0xb6c28382470496 0x6ec0ac45e38082 0x93419c87228cf3 0xb6c3eb818508ce) (w 0x14442f1850d0e3a 0xce437040418082 0x178e0ed841085b7 0x10e23ebc5610459))))) (q (q (w 0x115a0a3c435028e 0x18b444a4859808a 0x21960e886aa90bb 0x1eca43fc98f08ad) (w 0x7cc0dc490787de 0x8fc0bd87728373 0x178c22b41f38a2a 0x83c11b858b035a)) (q (w 0x285429981f3041f 0x241a0f9c4270a2a 0x26ac11745e3819e 0x7fe15581fe8ee7) (w 0x483c40b13cd 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940892388331790341),(13,51509734935509093791522631834990166022),(18,98967322140813),(24,103374078517964623246032903),(25,11363433064927097757716),(26,108202919607636518030991401),(27,9335183037310225391812),(32,139094060081216),(39,6235476935654773530676),(42,34156139369260885760835601),(44,1491011),(53,108313439240333),(58,8301967182757513912470),(59,127006949040225),(60,67102467358087024028598414),(61,2695479),(64,6383334645262242160775),(71,77380144848956864486310063),(73,9076798002144061571207),(74,1040433780048076967),(76,140753059504344),(87,262470492037476332793527459884),(90,7859128219301800099880),(104,1396163717401862163),(105,188022327271455),(106,188022327271431),(115,8486502191785355944142),(123,1126021967331434643),(124,8892253978219175354504),(125,9076798003793396162710),(126,9445872500154570481852),(135,122060220833927),(152,210014103412791),(156,77380144848956866029813934),(157,116561924366501),(163,626467786025566774630070681732),(166,9334903781686459678748),(172,810742502202318980),(173,1751936540138848260),(174,1026915284316102788),(182,252559716987521837668862312452),(183,6004321182859828938078344638955526),(186,70126147096801536703266948),(192,819750800968704134),(193,1035925232752582793),(200,126457663250575),(201,9076770979996205637767),(202,1333122667527872548),(204,1769972931565568044),(208,202867479470142),(211,262463237744594295481530769412),(213,810742502202318997),(214,102266259734690),(220,77380587377135658269425809),(225,130303739011220),(226,1842008532686258180),(228,9335137994716411764893),(231,68009752131199995640766599),(243,1080943079768596521),(249,105736374084128648415758193797652679021442507387142664029339885718),(252,125359358738517),(254,869296994543485073),(255,633898145016036473604085661855),(259,126457663250599),(263,22473174874864124189283783545417212440158183612566),(266,837769598330101906),(281,5132071149981424160061994871103650),(285,77380329298372757644959878),(296,1878035133500973082),(303,1387199398966370324),(304,609139043437913678975786860679),(307,14905446628856040955950),(308,1540284404713701431),(310,1008905279020638229),(312,463918594536169494),(316,869298643609600157),(318,851279847053607069),(320,1139514621251829917),(322,626468995062080380993931813032),(327,1139514621721690274),(331,138552693194805),(334,170428664832031),(341,869299742987010207),(344,860288145685758111),(347,105565935550622),(348,37783101322570960462135344),(352,34156213156240482892234800),(354,111225344864159681416273961),(355,32039855016569794759639046),(356,1139543212245655740),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(360,124804368744580),(364,1135032458745126981),(365,1139543209761308724),(366,11953940565911115702276),(371,116561924366468),(372,125358017388676),(373,125358554259588),(375,144297005364055404002782455557074479915016),(380,138553498271829),(384,98966516277300),(385,126457663250566),(386,126458200121478),(390,7932955736241568268438),(394,3837314618986638794760),(395,1008928925903593630),(396,15053020595190753755202),(398,923326993851793540),(400,8412688192243150454916),(401,932334193106534532),(403,508963387104223273),(404,986377388634980484),(405,119860593524899),(409,761166618121920597),(412,1139543209762267200),(418,227056735150159),(419,14130714927699797540944),(435,13577312605488242237457),(436,25637543998),(452,981902380739747986),(454,77380587570812984583921833),(465,62129319952471),(469,132506722246871),(474,138550545711189),(476,999917878962077846),(479,633901471333153050184327233708),(487,2150158273491163044394182490865668),(489,188572083167263),(491,981901280825409620),(500,495453140528119846),(504,8744567407048492089396),(520,67707742001203571594543246),(532,8560329705975069728903),(534,69823657410009289765077124),(543,463924093772111927),(548,131407277514886),(549,125358553333813),(550,1337629569448730662),(551,125358553669716),(554,1071984270166769830),(556,13208364209366676987945),(561,118761551470739),(581,4169428067158266970160),(582,959367336615452819),(583,1477237857751433257),(584,17613609726801645310645872814238875652),(587,2535581007852476998544656895000622),(589,307042076661112988414421516332),(592,8892375604550803300525),(595,138550747037781),(598,9224412492627606724791),(599,131957302001805),(600,1135039063399170220),(601,138552692867125),(604,111225344837137533896097839),(606,131957436039345),(611,131957436039342),(612,131407076245678),(615,1720437185498824753),(625,10920927384338228887560),(626,13577312605488242360365),(651,7969961830873688367239),(652,508963388580618281),(653,227056735281246),(663,138555311210682),(668,62129319977047),(672,126455917625429),(675,495449291163705399),(676,4169432591650762768422),(687,138550747037760),(688,2548009),(689,1769950938648330244),(690,1787965337157812228),(691,12952453172),(692,63475284052849770200481939),(693,1823994134176776196),(694,633901773564598946088650817693),(695,1724931989905834064),(696,1878054376632254493),(697,3837386685926659776550),(698,9335137999664684073136),(699,3547445),(700,14430150804),(701,3837314618986638794793),(704,3449113),(706,3514649),(707,3547417),(709,1071984270166614182),(711,13577312605488242499632),(714,3449129),(715,3481897),(717,3547433),(718,170428463505427),(719,14610330271413866733609),(720,1819512527466643500),(722,3416373),(724,9335137996365948010660),(725,118761551200403),(726,3137847),(729,3547447),(730,3252549),(736,3547457),(737,7674633757517367353480),(739,756685010740740136),(742,3023177),(743,5838921759),(744,2941257),(746,14610298737421724516418),(747,1026900988382969956),(748,954843394345042004),(749,864771401797632064),(750,1134987379439861884),(751,1535784652907249672),(752,15301697621),(753,53332152926263),(754,3449175),(756,3514711),(758,1139514621720789020),(760,1080944183911415920),(764,116560313163828),(765,963850593599782998),(767,1896075923242672166),(768,140752589619295),(769,3481959),(770,188023401275411),(772,140754468438203),(773,819735405523927094),(777,3481969),(778,9445818456959444779215),(781,1035908187637710950),(782,1139516821281816738),(783,1008886589873487968),(784,810728206269186100),(785,4169450606599632306256),(786,657604719426961424),(793,9445872508950864920789),(797,64381498707634834069553192),(798,100067639189659),(804,227055460081719),(813,1153056760108163285),(814,508966136084504593),(823,711649014467035166),(828,851279296895164548),(829,9335097462319832473764),(835,1139540463197888669),(838,77380587593332632860598448),(840,1139543210634780829),(842,140752589619407),(844,122060220833942),(846,584377824689863841435209760933),(848,238048428613654),(849,1071984270166999137),(851,1013428127752511638),(853,8781695141208258961583),(855,1126026915805282482),(857,75564874335441879613825181),(860,210560637919254),(861,42540427923886377474907651819839963293),(863,1035946675980648595),(869,9445872513900076630220),(876,1031443076219117701),(882,77380587588826833606058132),(889,13208620918393929523270),(893,1139543212245287080),(894,423386198426705951),(901,1585329197751713884),(905,1035926876180766772),(912,227055661408278),(916,1080990366486618164),(918,810733703222796349),(920,8412562066711552172180),(921,74357498236005667501957255),(922,12101573076292473487368),(923,1139543212715155613),(924,1080994217999302821),(925,9297983259302731743356),(926,9445872513896787853474),(927,188022998622230),(928,76171182117838041390874820),(930,1396149423549374502),(936,68009604521225754697244822),(943,5192923330552536312854937966444706),(949,1026940575633998021),(953,4058752127205888016406),(954,1013429776952729733),(957,981897982156111924),(960,111225344855152482161532969),(962,981897982156128310),(964,1585329197751697495),(965,47832447049750),(966,4169428069906106163208),(967,3383639),(968,139103322226904),(969,2676414772152554798905861124949805937638744214),(970,3383607),(971,2547993),(972,154485544902678),(973,170980568129567),(974,170427993677865),(975,210014305050686),(976,4169432591648816554025),(977,154487222747191),(978,23019110462),(979,8892371075658985758865),(980,138550679355445),(981,9445872506201884500116),(982,423386197889835039),(983,125356539822133),(984,3383679),(985,51682885484566),(986,116561117970485),(987,8744711522236567945300),(988,141304223498304),(989,141295566454848),(990,140754468921580),(991,27716730942),(992,51682885509175),(993,923346238124040346),(994,1661885442473639977),(995,1135026966690889852),(996,138549069316193),(997,1153060609606951141),(998,34156213174255431560249392),(999,1153060609002873020),(1000,262470492037476332793191841836),(1001,846764151657365651),(1002,123709488275604),(1003,163281637924886),(1004,5132043909858438108840085972746385),(1005,1720437186975481918),(1006,9445872502353392214173),(1007,1035947774888738918),(1008,3383655),(1009,1139532766213980314),(1010,9445872501803636400285),(1011,227055460081686),(1012,138555311251631),(1013,8560320698774942154901),(1014,7932964725840985636894),(1015,9445872506201884500164),(1016,9076816018191838306482),(1017,129757876101189),(1018,116560446799925),(1019,936845489248256009),(1020,138550746546229),(1021,117661971955765),(1022,981897982156013608),(1023,986391683158745236),(1024,62129319837763),(1025,3449161),(1026,2892105),(1027,819754093932625941),(1028,1085469776657326242),(1029,9261373529272213880982),(1030,9224371956382669463709),(1031,9335097462319832735908),(1032,1860047126223708247),(1033,131954281152609),(1034,1108009767241474203),(1035,105564391350312),(1036,9335160511064878760114),(1037,53330005245983),(1038,138553766936629),(1039,140753059373269),(1040,125357210992693),(1041,117660629868630),(1042,116561118240852),(1043,14130714927699797540912),(1044,423386197419933718),(1045,423386198426705958),(1046,125355600879656),(1047,963862685744357416),(1048,8560320698775009263749),(1049,1080962874132307989),(1050,8560320698774472663204),(1051,3514697),(1052,2695465),(1053,98966516178965),(1054,1044961022799618212),(1055,1337626268631859208),(1056,1026919677798555669),(1057,170427993604127),(1058,1477236207812902953),(1059,549700692219197857197899096214),(1060,6420241645857945133211),(1061,12101573072442370629640),(1062,1477242806694625321),(1063,1477237857080344617),(1064,131956697014313),(1065,609138438975003871652071530518),(1066,138553766936661),(1067,105563720261696),(1068,74357498236005667501695111),(1069,1932101420115869764),(1070,237502095745118),(1071,92370050818182),(1072,1441187618913443888),(1073,15302295637),(1074,8560329707621518287023),(1075,117660696887350),(1076,3481929),(1077,2695449),(1078,77380587588826831726551188),(1079,100067638419510),(1080,12886196321),(1081,105563586043968),(1082,12886179937),(1083,13614165527149926465544),(1084,1153060607526084765),(1085,67708037108554362927185950),(1086,76470978287233507569860753),(1087,74357793388417197140197542),(1088,117653516058678),(1089,972895731307806868),(1090,210012559908895),(1091,117661570228358),(1092,8523404687681584226503),(1093,1333122667527872550),(1094,1333127615330197542),(1095,188023401275423),(1096,819740899793092629),(1097,7674638264415529607304),(1098,210014305050718),(1099,3137895),(1100,127008962560166),(1101,74357239914028594649227462),(1102,9076811514592278274246),(1103,131957435981998),(1104,122601385500727),(1105,1612349146718330967),(1106,1139531116677685405),(1107,1153060608666869925),(1108,15200626083974682902576),(1109,1612350795918647366),(1110,13577312604388730921008),(1111,9445746394417134698655),(1112,9445818456959042117839),(1113,1153045214363582679),(1114,56825933763533429156323476),(1115,9076843046387410321479),(1116,75564874335441879278280861),(1117,9076843046387410083975),(1118,6641507992001781465140),(1119,9445872513900143747260),(1120,1080990368634101844),(1121,1612350795985772582),(1122,9445872495206566863053),(1123,3837386685927330594824),(1124,3800421126440300625942),(1125,8191210148874180280465),(1126,7932901679850289528979),(1127,8855301943827497287845),(1128,9298239956233342033961),(1129,8855391997672062066729),(1130,9076870068535266418886),(1131,911193692829240380157581721669),(1132,8855301925678172479529),(1133,9445872513899606876357),(1134,1130533264211607716),(1135,9445872506202756776100),(1136,968373436358566035),(1137,1612345298226176038),(1138,7674777876553733906572),(1139,8191210140077483237511),(1140,1720435537305067551),(1141,3800421122589795188744),(1142,8707908163813707849909),(1143,972894631594729629),(1144,972894631594729605),(1145,981897982156210240),(1146,13577871053491706593360),(1147,1153060606586691772),(1148,237502095745086),(1149,20804198431),(1150,1153027620096835647),(1151,8412674679793524318365),(1152,210021687107687),(1153,9445872479811256221844),(1154,118211795779732),(1155,77379554463060768196911254),(1156,108312969494662),(1157,74357461157846294518423702),(1158,1026940575633997924),(1159,74356870862035935812698271),(1160,8892262985418564313228),(1161,74357830281905344559374511),(1162,981902380337037398),(1164,292766964819296278),(1165,8264965591174996852832),(1166,89464348038150891455676424),(1167,9445818439365111021713),(1168,25637544030),(1169,1842018981268070406),(1170,170430141308983),(1172,138553766740053),(1173,116560447184950),(1174,1477288986652753928),(1175,125358554218560),(1177,8302039248048468779060),(1178,138553767411766),(1179,170428664832022),(1180,1139543211977072799),(1181,28991930430),(1182,8892398122548000759940),(1183,14430150852),(1184,170981642264638),(1185,131956697890928),(1186,125358755455073),(1187,959366236432547868),(1188,125354795245596),(1189,125356540076086),(1190,125358554136630),(1191,29058588703),(1192,138553767493696),(1193,1134987379439861861),(1194,5132058759699407531524040141357188),(1195,609136625549358428175966994566),(1196,9445872508951535845545),(1197,1153045214162190431),(1198,1261055728110698504),(1199,8892267488468435869836),(1200,125358687887446),(1201,9076770979996205965462),(1202,4990064567963310287404147288637574),(1203,950362887616233620),(1204,463918591851528200),(1205,11474343210751126437896),(1206,125356473065558),(1207,131957436063918),(1208,130307430326404),(1209,74357498236005668575559814),(1210,4169428079251954999304),(1211,13577880060690827116624),(1212,609136020532996765652402487430),(1213,3800484190578979184662),(1214,9076843046387611410567),(1215,120410819035284),(1216,8523413693228685508742),(1217,1062977070912282788),(1218,129757876101316),(1219,74355690216367624021074070),(1220,9076770979996407218326),(1221,508963939410231334),(1222,130857387728993),(1223,609139043437913678974176051366),(1224,6936846556150277352341345514569732),(1225,508963388580560913),(1226,227054990180374),(1227,1153054010859258061),(1228,24092983358),(1229,123709488275652),(1230,188022327394359),(1231,188031454339094),(1232,9224480049372071608498),(1233,1008892084881104917),(1234,77380587539280640433873044),(1235,235303072489566),(1236,77380587588820236334948500),(1238,123709958062273),(1239,118761551708293),(1240,77380587588825184338616468),(1241,9335097462319832539309),(1242,115460865192692907003068468),(1243,9445872513900076433581),(1244,124808865546388),(1245,1139543212446908631),(1247,1008926177124515936),(1248,9445746397715736682641),(1249,4888635188480499354405059534512278),(1250,140754468831411),(1251,123709354033300),(1252,549710667369995814319500083332),(1253,864795044384989340),(1254,1544788004341030967),(1255,8560329705974398263431),(1256,9335097462319832473769),(1257,1022421581635739802),(1258,74357830281905344559308966),(1259,8855477612801944830049),(1260,436896996973273110),(1261,9335083949867857633392),(1262,71335183677961896250147013),(1263,89464348029142593159110664),(1264,1139548159779184797),(1265,9076870068535266394247),(1266,1616847796261388329),(1268,8523368657784919343254),(1269,53332152950839),(1270,1153060608667033757),(1271,4169432582853730361352),(1272,1153060609606557853),(1273,1396172513494884393),(1274,227056735281214),(1275,1261054628464869384),(1277,118761685950597),(1278,14430150789),(1279,609136625549358436971187585161),(1280,89464348038150891925479432),(1281,1139548160853319905),(1282,1139548159779283101),(1283,5192905995160376986963620836901039),(1284,139104999973052),(1285,12101532543345400348740),(1286,140753663484120),(1287,1085491220154351824),(1288,140752992379096),(1289,9335119980315284979874),(1290,71335183677961894102401192),(1291,140752589545671),(1292,115461492616243473594761278),(1293,67102725657544451289243783),(1294,3579060201954503745558),(1295,626467786025566783427304521860),(1296,138550679609398),(1297,1002799137054100239357063610372),(1298,72241841050086835198615702),(1301,72544367761002406014992518),(1302,9334903780586948034588),(1303,7084369478399206023220),(1304,51682885484599),(1305,314458794596918881226662881703942892822580),(1307,623994323909329235074583462020),(1310,127008961519655),(1311,5192905997880496997113127396409519),(1313,77380587588826832062095508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a248bc0c10241 0xcac0d649278946 0x14ac35184c1097e 0x128c25284f30a52) (w 0x26ae25281ac9263 0x13cc29589130a7e 0x7dc44949bd8a76 0x270c06e888683ef)) (q (w 0xa040bd893908aa 0x1ace35981ac9127 0x56249cc12d0cc5 0x1bec43149c38006) (w 0x28540da843690c7 0xa4c260889293cf 0x23dc09d48938502 0x22fc2798435086e))) (q (q (w 0x27e623f849d0a96 0x260a513c5290ff9 0xac4485498388e6 0x289e51386ca9217) (w 0x83e15884fb041d 0x1aca509c52b1425 0x1ace29e84ab0562 0x1f6a514c4a90a6d)) (q (w 0x255a2d6c9f30b5a 0x4dc0204a3585da 0x28ee00189649473 0x5d2365c3370d95) (w 0x50400386af05ce 0x284c29f417588ea 0x14da509c2810a76 0x11c3a846cb8d96)))) (q (q (q (w 0x290626288991456 0x1aaa4c3c17b130d 0xa04158817b1482 0x28a429d8175136e) (w 0x374515417588ea 0xacc355823f098a 0x26de23a850d02f6 0x1c09e8a1f028d)) (q (w 0x29061738146943f 0x5fc4434a458006 0x291e263845308a2 0xc941c480051481) (w 0x272c14a84ad148e 0x14dc29d84ab0952 0x229c33d4a49884e 0x6ec21d48a78956))) (q (q (w 0x14ac4db81ac8377 0x143452488a709ee 0x22a2524c42708ea 0xd161b083450976) (w 0x292225dc2d3028d 0x292634982bb0716 0x5d450984f7136d 0x49c3398a4902eb)) (q (w 0xe2c28386ed049a 0x1a4c02082bb073e 0x142c51c86eb0a9a 0xd743e282c49493) (w 0x1c4c1d183eb0842 0x153452487290dde 0x1b0c2388a390dd6 0x218c020850b0dea))))) (q (q (q (q (w 0x284c107890a8f8b 0x83e28a8427114e 0xe22431c515130d 0x60a04dc09b07aa) (w 0xf0c4fd41838396 0xf562a8868c8397 0x244a346c14313b5 0xf14073490b8a2a)) (q (w 0x244e23c893081cf 0x27ba244c489092d 0x11ec35d436186c2 0x1aee3ee87e4892f) (w 0x2572359c2810d65 0xfac3d947dd80b6 0x24c628386d28fcb 0x88421b84f30a6d))) (q (q (w 0x252c24e89f908fe 0x252e1c5854b0482 0x9044aec1370e05 0x11424edc041130f) (w 0x102c26284210692 0x284c29f84a90f0a 0x109c34b829110f2 0x27bc096865693df)) (q (w 0x27ee2a6850d08ea 0xb1c18788110b91 0x12dc1fb80c5019a 0x1c1c17983a312d2) (w 0xd84283870513f6 0x1c2433a870d08e2 0x16c4a589db0482 0x1f72062c041024e)))) (q (q (q (w 0x31414f80cf0f32 0xc416340c58082 0x16cc2cd878f01a2 0xb1a018c6190c1a) (w 0x1e543c780d101aa 0x1e04183818d0b22 0x10e424981450062 0x7a423882d3086a)) (q (w 0x11c4234877c8063 0xc1e23a8930819b 0x314384c2410d89 0x1e6609b86d08f03) (w 0x1ff2408c041018a 0x1084254894b86da 0x25a614888790a7e 0x25a44edc12d0ca5))) (q (q (w 0x4cc36983eb0c6a 0xa7c06785070f66 0x1e0402088110a9a 0x26aa062c7c5018a) (w 0x1e0629d853f0a56 0x91443742818502 0x21be12286de9023 0x13a2199c5e10665)) (q (w 0x47a1c6c38d03e2 0x11c0ec85c30832 0x260444c84531176 0x109c286817300de) (w 0x117424183328b87 0x178606782708667 0x214c2d984b51275 0x1bbc2868427045a)))))) (q (q (q (q (q (w 0x141c14f86ed0bc2 0xccc40880cf0a16 0x31412480c50082 0xac44658846818b) (w 0x137c260828e8667 0x55c173837111ee 0x11cc2138983086a 0x1d9a2f0c49d0aa2)) (q (w 0x27e4506876512f6 0x174a408c38b0a96 0xbbc1b1848f0d42 0x11d421380318062) (w 0xd841fb876703f2 0x1db43d984710a32 0xa4414f80cf1022 0x268c368870300b6))) (q (q (w 0x90402c8a390ed2 0xe7c02087c50796 0x1f62177c0c50716 0x29c32845198522) (w 0xa4439889028ca3 0x29c4a446a18a9a 0x194a398c09f0d42 0x1cc406247d9814e)) (q (w 0x1c1a398c7c505de 0x134c33a84b713de 0x166c3d88619110a 0x7a4238818d0b22) (w 0x10c4362870d00b6 0x14fc0a282410926 0x724148890309d6 0x2242408c54d13c2)))) (q (q (q (w 0x10404f88110482 0x131450b84509023 0x4c4aa8956908f 0x8a42a68847001e) (w 0x22464b58230908f 0xfac465c36d0841 0x1f7c09987b30c8e 0x16c066889102ce)) (q (w 0x1040678847053e 0x13ac27a84f310f2 0x25a2423c54d13c2 0x4cc3d9863507d6) (w 0x284c0678847053e 0x5140ab84a90862 0xa44481853f027a 0x726020854d0392))) (q (q (w 0xc2218c1671191 0x11c43d9836107ee 0x178421384750cd6 0x19a402d84310cce) (w 0x1641c580a7019e 0x10414f86510452 0x27c40881c90fb2 0x1cc43e282ef018a)) (q (w 0x29e14f85ac8063 0x16420e4c3eb0745 0x2b451742ef8f7e 0x16b62a58a0c8863) (w 0x11ac23088330dde 0xc406286f1009e 0xaec12284308bc3 0x9b406280310082))))) (q (q (q (q (w 0x1064519426d818a 0x128c0f884c10aea 0x20cc37782810ada 0x21042f0846b08c2) (w 0x1a4c41d8531073e 0x1bc4027845d0082 0x2b4136854d0062 0xfc41c64419818a)) (q (w 0x10ac1c585311066 0x153441d86931426 0x19cc2e18636871b 0x1bbc2e781331422) (w 0x1064509838d08ca 0x13c22e8245100e 0xe7c05686f10d26 0x9b42a680410062))) (q (q (w 0xc412480c51076 0x10619a82e68063 0x260a027c405083d 0x6b2062c4270d3a) (w 0x14ea136c28f0c12 0x14243b2428f89e6 0x197c44989bc871b 0xfc628a87490cfa)) (q (w 0x198c20cc7a70501 0xfc432d86810c86 0x14540938133025a 0x227c22b43f1873e) (w 0x178628487768863 0x1db4304c54d0cb5 0x18243b246518ea6 0x1cc6284869d8e96)))) (q (q (q (w 0x1e9e36686090da1 0x1a0c462804f1219 0x49c3dfc4250d2a 0x1d941e4854d0f8b) (w 0x4dc01885090e96 0x19cc46289328fb3 0x49c403c425083e 0x1bac1e4854d1023)) (q (w 0xc409b87d90dce 0x20ce176892c8fb3 0x153433e81750cbd 0x109c37f8749143e) (w 0x8e44db417588ea 0x83e23a8a13041e 0x514229867b0f25 0x22340c680c102be))) (q (q (w 0x109c2bf859301da 0x11c402d84750a1a 0xc3c25587f28aff 0xbbc1f583a10666) (w 0x161441b80ed0182 0xbbe02d818d0b32 0x7ce158891b03e5 0xbbc0a2867b1062)) (q (w 0x109c1cf8265057a 0x49c34086ad08ea 0x4b433181330c86 0x20c429a81f285df) (w 0x8640a284370cf6 0x83c2bf85a505de 0x1c0c35686810cc6 0x5d42388475084e))))))) (q (q (q (q (q (q (w 0xc40f48127025a 0x4b40ba8609073e 0x4dc37d8651024e 0x11d42868031073e) (w 0xdb420e41f38fb2 0x11d409b87a685df 0x1f6401881f30a1a 0xe8609b86ea83e7)) (q (w 0x1b9c28684750c12 0x7ce3ec803103e6 0x14d637f82430e29 0x1eba2bfc0b30b55) (w 0x169641085938486 0x19dc31c854b0831 0x1c8c34d86f910ea 0x28fa20cc1350252))) (q (q (w 0x90c37045ab851e 0x7cc2d287af8dbe 0x1c0c12187188b4b 0x1eec28685350cb6) (w 0x83c33b47d98a62 0x18241cf812910ea 0x1be434d850d0a6a 0x1fce01884750fb2)) (q (w 0x291c4b789e711c9 0x109c0cd84ab00ca 0x1acc2628a2a9077 0x28543c9853301ba) (w 0x4a443a86771076 0x1be43f981350c72 0x14d4304839f0d36 0x1f644c6850d084e)))) (q (q (q (w 0x1e12359c03108ea 0x14fc26285290952 0x195c0a68a130a76 0x153c1218697025e) (w 0x1f644c686fb0d66 0x7cc01885a508ea 0x169626084e683e7 0x4320dcc1b90585)) (q (w 0xe5a359c0630172 0x9140f94793817e 0x20ee0e681ac8fe7 0x15f2420c9130a75) (w 0x4dc37c48478e42 0x1fcc448c70310f3 0x143423e86088fe7 0x1fcc12286ff1127))) (q (q (w 0x7cc12581f30062 0x109c0a9883083e7 0x80c1bb85a482a7 0x18821bbc5510502) (w 0x2cc3e945a58166 0x1fce28686088fa7 0x14243a585c31425 0x4b4293867d0cbe)) (q (w 0x143423e854d024e 0x224c38a86a50c7e 0x33c1cf80ed00ae 0x1c52464c1f30062) (w 0x1e5449b88939126 0x33c01888c90afa 0x263c44c48c983e6 0x12d4213885291cb))))) (q (q (q (q (w 0x11f428485430d3a 0xa7c2d9862d0a1a 0x33c0188937026e 0x11c02184108d3b) (w 0x109c44c82991302 0x20a438d87a502be 0x4a433b8509074a 0xe7c34e871907de)) (q (w 0x10460f988c9019e 0x472324c3ef0c91 0xd341a581dd1092 0x2126324857c8d3b) (w 0x1b82208c24b0821 0x11f412586090742 0xc420886e70a1a 0x214e114824c8823))) (q (q (w 0x289a464c41103e6 0x11e4212869506e6 0x1e9c31a83c908ea 0x3b43ee80570d9a) (w 0x10542868031019e 0x284428487be8f4f 0x26723dfc54f0792 0x14243a5889905da)) (q (w 0x232401880d30f7e 0x1e54117815f0f1e 0x1e9c0f980cf0afa 0x23242a7841103e6) (w 0x6e414c8a308f4f 0x4bc31a86530516 0x1a3c06780ed00ae 0x1b442a7884907de)))) (q (q (q (w 0xc3c00184ba8f7f 0xbb41a9888708e2 0x1bec44c865108a6 0x14343b2842708ea) (w 0x8bc0af873f0977 0x1e543c788690a12 0x1f7402d857d0b06 0xc4067839f0f7e)) (q (w 0x1e9c46481f30822 0xf2406988068ca3 0x1e9e2a780310dce 0x1e3c3d386490dd5) (w 0x1b0c46487dd0afa 0x7ce0f984110ca2 0x104627584f31431 0x13d4294876b0735))) (q (q (w 0x3c00982ca8ca3 0x1e9e17282df0656 0x1dac00982cf0735 0x1dae195800f0012) (w 0x19923dfc17b0501 0x4fc3df48078a12 0x212616989b88f7f 0xc4c18882d7079d)) (q (w 0x5be0a5816e85af 0x1b821e7c0e903e5 0x1b82464c655025a 0xdfc4064903826e) (w 0x1cfa489c529101b 0x594000473f819e 0x91438140018032 0x21e200cc47d0fe6)))))) (q (q (q (q (q (w 0x661258019048a 0xd2417480030475 0x128c24e85751372 0x1bfa11dc1f113aa) (w 0x660188019048a 0x15341e48a110dc9 0x246e23a838c8fe7 0x1ab4286820f0e61)) (q (w 0x13e445b83a6841f 0x21f40bd8523072e 0xe7c099820f0c86 0x198c356850d0062) (w 0x246c04f87f3014a 0x2214340809f0fe6 0x1ec43c7809f0fe6 0x57c0a584ba841f))) (q (q (w 0x1b44238888d031a 0x16442e480eb074f 0x1b440f483cf041e 0x1fcc381876d0e32) (w 0x7cc04f8031073e 0x1bec398420f8032 0x1434018820f08f2 0x3a4390420f8032)) (q (w 0x16340b782dc879f 0xcc40ad85630b8a 0x213439a878905ea 0x17242c8805b08e2) (w 0x1c8c363816f8be6 0x10f401881370e22 0x7cc1e780a10152 0x1062198c20f0032)))) (q (q (q (w 0x83c19884cb026e 0xcc61218702841f 0x106639083cf8fe6 0x106225dc2430e19) (w 0x1b1220cc09f01d2 0xc4121805902de 0xf3c20c84bb087a 0x5be05080a9013e)) (q (w 0x5341e7c8410e6d 0x11e412187d90cae 0x83c15d854f02de 0x640f980a50062) (w 0x63441c82d6829b 0x1d2c210814b06ba 0xfac1fb83fd02ea 0x15343a78727073e))) (q (q (w 0x1b343a984710e92 0x11c41a283a50062 0x1d4c36681e900b6 0x29405480a10062) (w 0x52c3a5416f8f1e 0x49c2c88175031a 0x16c23880e902de 0x1b340f480a5073e)) (q (w 0x3a609b80310ea6 0x4dc01886a507e1 0x14d4074854b08f2 0x7cc018814d0dfe) (w 0xbb444c40198032 0x1da416b83110eca 0x536266854281d3 0xfdc0a684cf01d1))))) (q (q (q (q (w 0x1f4c51140e987f6 0x1da413282670d66 0x246407580e8829b 0x21f40e38173029a) (w 0x2a404f81330c86 0x1ab411480590142 0x16bc43480a50cc6 0x18b41d280d30d02)) (q (w 0x24dc2d885e90b66 0x33c1258719053e 0x165c43483a681d3 0x16c49b81e90b5e) (w 0x6e4035414d8da2 0x1a0408681c30556 0x1e2c331828b0d5a 0x27b429d84f50736))) (q (q (w 0x53438c87bb0516 0x27c0188531073e 0x3a40528663019e 0x1fcc3b681f30032) (w 0xc2a035c1f3013e 0xbc17a89811092 0x17ac2d9822f02da 0x21f40e381730e7e)) (q (w 0x4a434d86390cee 0xd940758875026e 0x164067809f073e 0x4d42e4824b0452) (w 0xbe21e81850c92 0x2a401789d90e45 0xbe12580cf0142 0xa9400d859f0319)))) (q (q (q (w 0x15942f587a50b66 0x3a642682f5074a 0x16442e4805b08e2 0x1c7c39187210d8e) (w 0x8a402c80a10152 0xbc06789d907de 0x16442e480e8829b 0xfbc1148059019e)) (q (w 0x33c3f3805b08e2 0x3a6329866907de 0x11c4262868f1425 0x21b439a898d0f4e) (w 0xb4c32485c901d6 0x14ec27a85290736 0x29404f80e90516 0x153c01780a10152))) (q (q (w 0xaac344402f829a 0x192c09481b90386 0x19ac14589ed026a 0x5342a7802f0d7a) (w 0x7cc03580a5013e 0x5cc11d402f8032 0x11e4286856d092e 0x1ae2a582810982)) (q (w 0x1d7c27383490ca1 0x1a4414581f50a76 0x1304035824d0df6 0x143433186ad0502) (w 0x16b41e484790a96 0x1a6c03586588143 0xa2c1e7406b8496 0x1bec40380e98a96)))))))) (q (q (q (q (q (q (q (w 0x2844ec806b049a 0x7cc052809f005e 0xbe00c80cf0452 0x5cc2e184110d95) (w 0x19f41f5887d0842 0x17a431680d3074a 0x4cc2d885b30c7e 0x224c04c829f126e)) (q (w 0x33c1cf847d0496 0x1ae018854d0d4a 0x284c2548a0707ad 0x21b4147852908ea) (w 0x214c1458a050d0e 0x27c3a4854d00d6 0x197c35280190a1a 0xbc01881f3014a))) (q (q (w 0xf2c5088a4280d7 0x1c542a78415073e 0x33c04f806b13b2 0xc4017865f0032) (w 0x18fa035c1f3014a 0x9341bb80a18266 0x34e35282290e2a 0xa04069828b0b55)) (q (w 0x34e32f86a50e92 0x11e406984150795 0xbc03585ad0a96 0x2942868031073e) (w 0x1fca00cc01903e6 0x123a017c3c90b5a 0xabc0dc406b88e2 0x18dc2a7828b10fa)))) (q (q (q (w 0x4a409a86e10ce6 0x1bac3498655026e 0x27c01886e7005e 0x1b9c01786eb025e) (w 0x640f9809f0062 0x9c01180828033 0x7a40f6863481a7 0x536036808281d7)) (q (w 0x3a0b6c2a90f59 0x7fa0b7c335069a 0x14ec29f852b094a 0x5d61bf839682e7) (w 0x5b20e1c37f0729 0x11cc062416d87de 0x2fc1cd40c5893a 0x4c004800f059e))) (q (q (w 0x71e25487a70656 0x14dc4d789710729 0x7fe28486b083e7 0x5b6284816d0d05) (w 0x164a107c2430d89 0x1dc20b6c6fb02da 0x4bc332423b8a12 0x5ca16bc509051f)) (q (w 0x5b416b828b03fe 0x14740f9416d8df6 0x1e9a0f9c4eb09de 0x7fe3e589590a52) (w 0x12fc3d385290f95 0xb5e24e898d130a 0xbd606788470fb9 0x2fa185c2470671))))) (q (q (q (q (w 0xdc43b580090026 0xa2c21286950c66 0xdde27a83948673 0x6ae21d81ab0735) (w 0x1e021d3c16711c5 0x23c0d643cf8c3a 0x13cc29589d11012 0x1bf2047c481093a)) (q (w 0x128c3b543f187fa 0xd6a1fdc6330f56 0x26bc1904305860a 0x106604781fe87fb) (w 0x15ca24bc1670ae5 0x116a266c16705e6 0x133e262817d05fa 0x23b2273c08d017d))) (q (q (w 0x1f2c3e786fb09e6 0xff228ec47f093a 0x14ec251853589ea 0x109219cc3390a7e) (w 0x231421244a38d96 0x128c27a83fd0ac7 0xdda19cc3390947 0x2f429f853b12e2)) (q (w 0x1a541fd456d8446 0xce43e2871a87f7 0x15b41fd458d8792 0x14d22c6c3c90b1a) (w 0x18222c9c6cb118a 0x11fc3e5859f89d6 0xf244d289c68b57 0x14a446d81c28b87)))) (q (q (q (w 0x14ec21783768c3b 0x71c3f746518a7e 0xcac16746538f4e 0x13d4514800f0cd3) (w 0x194c1ca857f0db2 0x19442cf46538f4e 0x1b522cfc3c90a76 0x194606686db08ca)) (q (w 0xb9a343c4690999 0xc26381470636 0x2264228895703ae 0x51e21384750a1a) (w 0x199a0b9c28b02e5 0x13cc14246cb825e 0xa1624e87cb0f9e 0x28b237ec6bb1271))) (q (q (w 0x6dc10445ed8bda 0xdde1bb853a8413 0x1b52388c1df11f9 0x2ec28c47218746) (w 0x56e0ad85c48a33 0xcde19b83350869 0xbcc42745c586f2 0x6ae0dd81aa8e63)) (q (w 0x228a0ddc1c9083d 0x8fa0e4c7e1096e 0x1064501475f81ba 0x10662a884cb0d1a) (w 0x1ce629e8739044d 0x22c043803910bd 0x1ce419d853c8073 0x1d7e0bf875e8e73)))))) (q (q (q (q (q (w 0x65a3b5c433044d 0xe8c39141d183a2 0x153c3c0c3ef0e3a 0x1b6a3c5c54b0f72) (w 0x1b5441787ad8746 0x20823e2c39f0da2 0x5b43e247d982da 0x5b63c586d10d8e)) (q (w 0x5b60b686870475 0x5b437786870d85 0x1f9e29c870c82db 0x1f9c12185390e45) (w 0xe340b6878b0fb2 0x1c7412187068fb3 0x5b43d7816d0fb2 0x5b409b838c82db))) (q (q (w 0x16320b6c16d0742 0x149a2c6c5510a12 0x1f661e487af83e6 0x1f622c6c58d02d9) (w 0x5b42c684870a9a 0xce440886e08b1b 0x5b42c6854d0792 0x1c240678a1c82db)) (q (w 0x163618582f30da2 0xbcc2348497130d 0x16360b6830b0b1a 0x9043e284971121) (w 0x5b42c68651048e 0x1aec365458d85e6 0x1f162c6876702da 0x1d9c3e281370f15)))) (q (q (q (w 0xfec372458d8b1a 0x16340b683c90ada 0x620b6c58d0a9a 0x4dc49c43fb8d76) (w 0x5b400c86bb0b1b 0x1464331478b8a96 0x64099812d0c86 0x1b1228cc78b02da)) (q (w 0x13f439c478b853e 0x148c477839d09ea 0x146239cc0bb0522 0x1ce443a4519826e) (w 0x1f160b6854f0032 0x146400c824710e5 0xfee0b687c507f6 0x62185c30b0031))) (q (q (w 0xc2c1fd8719048e 0x62185c16d0a32 0x15341e4802f0ada 0x1b92017c30b02da) (w 0xf0c1db416d8ada 0x304076430b86fa 0x146625f88d487f7 0xb5a372c7a71335)) (q (w 0x119c3e642d78a96 0x58424847c583d2 0x1dbc2ab87868923 0x1f6620582ee8f9b) (w 0xc0a3f3c4710b1d 0x1fbe1dd83bd081e 0x1fce24a846d09a5 0x114c22880490301))))) (q (q (q (q (w 0x13ac27888b89013 0x2046283875889e3 0xad2417c23d08a5 0x50c27f483983b2) (w 0x49c31848418282 0x49431c46318266 0x211e31881258cee 0x14fa424c049047d)) (q (w 0x1ba2427c4a50512 0x1d62429c6e70062 0x72c3c9485f8a12 0xcaa3c9c37d0786) (w 0x1e4c14588f70d2a 0x1aa435283c31336 0x28523c9c5550022 0x1a920dec437037a))) (q (q (w 0xc41eb486d8062 0x13e422d4873922a 0x1882442c513076e 0x3c18148938a16) (w 0xb2c4cd48a38692 0xf5c00780130656 0x27021ebc3730eea 0x13ac40548b7880e)) (q (w 0x39246ac5371017 0x119450540e58006 0x109c23a845091b7 0x1e9c1ca48e38a1a) (w 0x8ce23d823291db 0xeda23dc0bb0fa9 0x28323eac2cd059e 0x14242eb48fd8aae)))) (q (q (q (w 0x1c0401886fe9233 0x24b623a84389237 0x1d2c28482410dcd 0x4fc0a184569277) (w 0x256628085d69293 0x22624b4c5090c41 0x25ae0d1813f13ae 0x23924bdc5050d81)) (q (w 0x12744c148e588ea 0x263e1b9841c930f 0x50c09f800d12e5 0x50c09e843692e7) (w 0x2696254843a9347 0x10ea195c3830655 0x26ae0a1813d093a 0x5ae0b582f7088d))) (q (q (w 0x39a4dbc3490605 0x26e6297832507a2 0x1b024dec5070d49 0x140c36049c18a02) (w 0x1b0428186a493af 0x110622e844093c3 0x20f60a1813d1079 0x25524f7c4370962)) (q (w 0xcae22d82fb0656 0xfbc35a85fb0a26 0x1c00884b5096e 0x25560a1813f001a) (w 0x3400380110655 0x2522195c143027e 0x68c0a186a3113e 0x14e430d49498a1a))))))) (q (q (q (q (q (q (w 0x44121860a93f7 0x4dc34d800d000e 0x14344bb845a940b 0x11ac1b28143027e) (w 0x21b6017886c92ef 0xd2442583550fed 0x25dc31282ed110e 0x125426b81df03d6)) (q (w 0x26042e3886d0d82 0x4fc00680070022 0x10ac1cf83650286 0x11ac2f3861310d2) (w 0x1fde125868e88d7 0x44235861b074e 0x4dc34d800d000e 0xe9450285e70c06))) (q (q (w 0xbcc24b87f6874f 0x132c4b5861b08ca 0x1a6c00680070022 0xe9c3588a05026e) (w 0x4f40ce89ee874f 0x33c1d3419d8286 0x91c34943a7940a 0x186a235c1370d36)) (q (w 0x132c0ce8475112a 0x125e00680070022 0xbb444c851b0c35 0x340038011109a) (w 0x17dc40187f7027e 0x1a6c1b284170be6 0x188c30d451b826e 0x153c29f896b0926)))) (q (q (q (w 0x3400380110996 0x17243d884968bcf 0x16c1ca82d30e6a 0x17642e383c506fa) (w 0x1b040ce83e10906 0x1a6c1b284cb0bce 0x1c1d385fb026e 0x11aa24bc00d0022)) (q (w 0x15e42ec45e792f6 0xa2c00a80bf07c6 0x4dc34d84970bce 0x4400383a70bf6) (w 0x146c2358217001a 0x11944a486b4874f 0xe9c24bc4cb08ba 0x3400380111232))) (q (q (w 0xa2c47b43a788d6 0xc7c297846b8a9e 0xe542bc82e9017e 0x1c00882170352) (w 0x143c1be8841078a 0x14bc18f83208a37 0x17ec1be850f1082 0x34003801107de)) (q (w 0x1aa2190c3a70352 0xe9c19083c507de 0x1a4c4a382268643 0x2104192852e8bcf) (w 0xdf40d4850f01ce 0xfbc2fd896b0bef 0x1c00884cb0642 0xc861d383eb001a))))) (q (q (q (q (w 0x2132311c4cb12d5 0xbb42e384410ba2 0x153c40f83b70906 0x186c25b850f078a) (w 0xfbc2fd837d0c46 0x1a6c00680070022 0xc841d383eb026e 0x91c28d86208643)) (q (w 0x4419083ef0bf6 0x4dc34d800d000e 0x141c2eb4321874e 0x3400380110883) (w 0x1fda28dc3210d4a 0x188e09b869b00b6 0xb1c49180c301d9 0x1f84401816b0626))) (q (q (w 0x186430686110b0e 0x124c254895509a2 0x1a7c0a1813d0876 0x1a9450283650d6e) (w 0x146c24b86230642 0x5ae1d383f307da 0x11ac2e585710029 0x1a9416982e70e6a)) (q (w 0x4dc34d86230642 0x340088007092e 0x200c16a83128ae3 0x13440b586110632) (w 0x1a941b286b70d3e 0xfb424b86230642 0x12a44aa849307e6 0x11d430d83a70876)))) (q (q (q (w 0x50c09e85710872 0x3400380110a36 0x5ae19086a513ae 0x262190c43f0c15) (w 0x91c4b443a78aba 0x44003843b8bae 0x100c2974497801a 0xdf442081a90bee)) (q (w 0x22cc3c9451b8a1e 0x13342fd82470a36 0x182c232824b0b8e 0xf2450882430c36) (w 0x5ac356855b0716 0x440068007092e 0x1c1238892892f 0x125c3528011001a))) (q (q (w 0x133628688e4892f 0x50c09f84cb10fd 0x10922b8c50d0346 0x4cc31285f786e6) (w 0x3400380110bb6 0x1534195816b0d5a 0x125c22485010d82 0x13342eb85710a1a)) (q (w 0x68c0b586ad078e 0x44265813f0286 0x26f2195c00d000e 0x68c26384070616) (w 0x440d184cd0bae 0x143422d800d000e 0x132c195813f0286 0x2702185c16b0d5a)))))) (q (q (q (q (q (w 0xcae0b586ad0a9a 0x182c06786010749 0x1a4c30682410f1e 0x171c0f485050fe6) (w 0xcac25a830b0d52 0x5ac35684cd0bae 0x132c09f81430346 0x1c00884970bb6)) (q (w 0x11f4218432b801a 0x50c0d1850d0656 0x21b2195c4cb027e 0x133419586c11302) (w 0x50c09f800d0996 0x68e18586a90346 0x25cc35284750881 0x5ac35681a30792))) (q (q (w 0x143400680070022 0x21b44e041a38616 0x114c23a847d0bae 0x143418586a90346) (w 0x1c0088143027e 0x9cc2f3413f801a 0x340a0826504de 0x12243e24141827a)) (q (w 0xa841a2814387ee 0x122c17983a30536 0x50428d86a9096e 0x120c2e381e913c2) (w 0x2704358819d08ba 0x1ab434f84cb0d82 0x186c24b85db02d6 0x340038011027e)))) (q (q (q (w 0x187434a86528283 0x14441208609090e 0x167a0cec3c90a9a 0x15340b685c30446) (w 0x6ec354416d8792 0x4fc30d8483103e 0x153400680070022 0x5ac35681410792)) (q (w 0x68c0ce824c8347 0x125c265816d0946 0xf240a0854d027e 0x1a920b6c16b0d5a) (w 0x44003816d1126 0x12dc413419d801a 0xa4429f879f0926 0x143c293845d0c36))) (q (q (w 0x1534120860b053e 0x1a9401885fb078e 0x171c0f4813f02da 0x1ab40a0819d0492) (w 0x4424b85db02d6 0x5209fc00d000e 0x125c2ed813f025a 0x5600680070022)) (q (w 0xeda09fca17110d 0x10240a0c50f078e 0xb3c16681270cde 0x140c2ec416b802a) (w 0x5ac09b89be82db 0x5418e83230652 0x28c055856a82d7 0x11440eb84c6833b))))) (q (q (q (q (w 0xf141cc41a388ae 0x68c23a891883af 0xb4428782cd04e7 0xc2e26580150646) (w 0x23cc18582470c41 0xca4191831d02d6 0x141c2ec430b802a 0x23ca1ccc5d70657)) (q (w 0xc74191816b048e 0x186a218c0150652 0x11063d8830b1202 0xf14224c50b0bb1) (w 0x143c22087d50917 0x11062188621002a 0xc8c0b5824b11e5 0x125e00a831d0652))) (q (q (w 0xef22b8c5b310b9 0x122e11780c10916 0x17642e1c05b13ed 0xf043ea80c1078a) (w 0x15c21e0c2cf059a 0x59c24583c107d6 0x11042be84970b8e 0x143c16782cd0c16)) (q (w 0x10c4310830b0c36 0x5ac4798243002a 0x5418e83290646 0xc2e35c854482d7) (w 0x17721e0c5050bb9 0x1106439843182da 0xb3c245c3c90729 0x254a24bc0150596)))) (q (q (q (w 0x255c23a85d7005e 0x245412482cd05a2 0xca418e832302d6 0x27ec120850d002a) (w 0x5ac48a8497137e 0x54194831d0646 0xc74191816b0882 0x224c220c0150652)) (q (w 0x179c24b85d88bcf 0x186c2868272892f 0xb3416884cb0a72 0x5ac48a84410c42) (w 0xc741918497137e 0x24a0b5c0150652 0x100c0494273880e 0x11061e489b08127))) (q (q (w 0x146224bc9a9072d 0x6fc09c45d985f6 0x10d209cc19b036a 0x3ea0dac47f093e) (w 0xa40eb45e7881a 0x131a014c37d005a 0xd5c1db41d78336 0xee2311c51308a2)) (q (w 0x2472312c35306ae 0x21644ab469f80b6 0x144c17d889a8d5b 0xb7619782dc8d6f) (w 0xce2197c4850945 0xcd421243398aaa 0x1e4e1be899b07fa 0x283a07dc40301f5))))))))) (q (q (q (q (q (q (q (q (w 0x109c49647c586d6 0x1fde20687a68fe7 0x1dfa413c5090ded 0x1404376485993e6) (w 0x21b616f839c90bb 0x224e1b9836d0ef5 0x1bba22cc99908b1 0x1b9a44dc18b02ce)) (q (w 0x240637688e58a0e 0x116625b829f08b1 0x15c60b38571045d 0x1b7c125843f0dc1) (w 0x246600c86ef048a 0x1bd448ec54b0a39 0xe7c429802f0a72 0x6437749238dee))) (q (q (w 0x1bdc48c86f71246 0x248e12589029233 0x249a437c29f10dd 0x3643ea492786ea) (w 0x2fa216c42d01be 0x3a418047d58006 0x3a637b81370dc2 0xe544d7897113d9)) (q (w 0x24b62a783c506fa 0x252609b86e111ca 0x1bdc48c86e90602 0x25a64c689558dda) (w 0x20dc50a861711e9 0xbb444f884b0336 0x11d440f8243028e 0x25a425a8955084e)))) (q (q (q (w 0x3a437a847106ca 0x4dc370854f00b6 0x246437489230d86 0x28042b340e98dee) (w 0x17fa0a3c2c303be 0x150c36f862702ce 0x1f9a156c299055a 0x51c0ef859b0c32)) (q (w 0x4a433982ad0586 0x11a44fc86f50e52 0xc0414580e90dde 0x1b0c37b854f00b6) (w 0x10bc4f640e99246 0xf141be8395103e 0x1ba437b854f01d2 0x3a648183011232))) (q (q (w 0x51e23489e50889 0xc0407489490dd9 0x3a637b89190dd2 0xbc1e487930dd1) (w 0x15340c285070dce 0x10ac37b80e90dd6 0xf1c2a68792855b 0x1bac37b88e50603)) (q (w 0xe8a222c42b01d2 0x121437a859312b6 0x214c1e481f30c12 0xab436184450dd2) (w 0x1bac37b854d0856 0x7b44c941f381d2 0x16ac0dd86f483db 0x153437488530792))))) (q (q (q (q (w 0x1bb407486eb0dee 0x48c33941f383e6 0x26b407e84090bda 0x153415d88b30ef6) (w 0x1bac0f983c70dee 0x7cc1e3869501d2 0x1bdc07486eb0a9a 0x11163f08442855b)) (q (w 0x49c20f84090ce5 0xf1c15685938dc2 0x3a4375854d03e6 0xc0448041f38dee) (w 0x6437483c71422 0x1bac2a681f30dde 0x224a074c6f701d2 0x7ce20f84250806))) (q (q (w 0x108a156c50101d1 0x4cc31b442386ba 0x149c23f86ec8b57 0x17b628780e90a02) (w 0x1bb42cd8a111135 0x3a426a85010c32 0x7ac0f986368bff 0x11c402d855b0bfe)) (q (w 0x17fe508885c83e7 0x159c07481f30e52 0x156c211824b0d86 0xd7420e41f38dea) (w 0x184c30bc4d50847 0x132c39483c70c52 0x1b0c0f486ef08ce 0xd54103823e8c33)))) (q (q (q (w 0xeec1dc811f09fa 0xa6414f86df01c2 0x81c30c879e840f 0x19cc37783c70a1e) (w 0xaa43394207824e 0x7cc1f584090a92 0xf1c12186df02ce 0x1b0c37784670996)) (q (w 0x7cc2f686f483e7 0x7ce1e3855b0496 0x1bbc36186870acd 0x7ce12581f30dd2) (w 0x152628089b50dd9 0x1e242f6c5f30f62 0x1744223461981d2 0x3a2223c469109a))) (q (q (w 0x26c40a45d18bda 0x17a431585488137 0x26422a4c3ef01d2 0x123c3ee8549003a) (w 0x15f42e483e507ba 0x18641b2847106c2 0x1b8c2ac86f50c92 0x16c1f780e90de2)) (q (w 0x17fc12586c30ace 0x159c07486870dde 0x149a00ec24b0d86 0x17b62ac854988fe) (w 0x1c2a3bdc50301d1 0x1bb42f686f50ba2 0x74374850f055a 0xbb40a386ec8ba3)))))) (q (q (q (q (q (w 0x37c20683bd0f4e 0x59c40d8673081e 0x21720a3c2d306fa 0x51c37782ff1132) (w 0x2cc3108193021e 0xdf42bc8395135e 0xf841f386e70caa 0x1fca0a3c50f01d2)) (q (w 0xa415686ed05ca 0x19cc1f5842d0bf2 0x1744349850f07ea 0x743748567028e) (w 0xa6074824b0d86 0x140c06086990dcd 0x1ca423380e90ee6 0xab437685ed0dea))) (q (q (w 0xfac01486ef02ce 0x1ba428781470ba2 0x92c2b386c3003a 0xa623f885c803b) (w 0x9e414384c1077d 0x51c260898c828f 0xc2c14c82c304f2 0x4bc31b8655040a)) (q (w 0x33c34386ef026a 0x1ba41f785670a4a 0x3a42988693078a 0x92c3618559003a) (w 0xa1e07a811c828f 0x51e07481470bf1 0x12241fac1e509ad 0xa9415380af0c1a)))) (q (q (q (w 0xf941ee830b0c92 0xfbc30c80cf06c2 0x1dec37383c50dd2 0x1b0c1b2847100b6) (w 0x1bc4371824b0ace 0x51c37a801d01d2 0x51e23883f4803b 0x238c2298049027d)) (q (w 0x4fe2868475084e 0x1dec37383c90bfd 0x1bac0f9855b01d2 0xf4427f401d803a) (w 0xe5c04680910776 0x7ce213851306fa 0x22f2153c5130bb1 0x3ec0498397135e))) (q (q (w 0x144c1be86b711da 0xdf41db43f58786 0x39a1dbc50f078a 0x1722073c3250806) (w 0x1ba416983090392 0xd741e480e70386 0xde2184c465087a 0xde6265831f064a)) (q (w 0x39c37487130611 0xc263738379087a 0xde613286b30e59 0xf3a18bc31b062d) (w 0x11cc15343cf8aa6 0xfcc1af8416854f 0x109c23b89ce86bf 0x135e17f89e887e7))))) (q (q (q (q (w 0x1b841d0801d0b25 0xfd442e4567803a 0x14c42b3801d0aba 0x1ae409843f581d2) (w 0x30412286df053e 0x1bd43708699040e 0x14c42b3801d0aba 0x81e1fa872901d2)) (q (w 0x100c20388ed10b9 0x741be855d040e 0x81e2b380e90a62 0xb321fac0b90b49) (w 0xedc0878699011a 0x81c2ab83a0811b 0x81e00e86e10ace 0x1f521d0c31705d1))) (q (q (w 0xf1410345678016 0x26bc0468578840f 0x131a2c9c37d078a 0x11dc4e845a583b2) (w 0xcf417345d1884e 0x6dc41d4027804e 0x29433041b784a6 0xbb4379890e8bb3)) (q (w 0x3841dd83b909fa 0x186612387248bff 0x5ec35581d9047d 0x8943f546938a2a) (w 0x10dc0e082268d67 0x261c35e415582aa 0xb2a0e0c13d002a 0x17c235cc4391062)))) (q (q (q (w 0x1ae40ab85f182d6 0x145417f87328d73 0x1af600a86bc8de3 0x2692379c3831031) (w 0x1c2e0ab800905c6 0x1c4e07a84050231 0x1cb639181330c95 0x1d7a399c12d0cd9)) (q (w 0x69426345158a2a 0x1e4e093864e8ebf 0x2c605880b70be1 0x1e7e36680310d9d) (w 0x16c0c581e711b1 0x1ec63d3843483cf 0x1e1a3eac5050ec5 0xcf44c247eb8a06))) (q (q (w 0x694297433f867e 0x3cc08e4819913e 0x5600a868c9077 0x54a346c9ab0d79) (w 0x2ec1fa415388ee 0x11de2a6859e87eb 0x24a28cc4730a31 0x153422040938706)) (q (w 0x5600a808e8883 0xf5a047c55302e5 0x13ac119417386da 0xf5e17d86228467) (w 0x1cc2216c5130859 0x11940e4451388d2 0xa162a982848393 0x1a7a266c4270999))))))) (q (q (q (q (q (q (w 0x1194463459f88d2 0x1a7e2aa841e8c47 0x17c21a7c34f0d39 0x3d4078869d8012) (w 0xdc41b5890c8e63 0x1d64018874a9097 0x1a541b9890c90a7 0x93c116485d884a)) (q (w 0x127446e88be849f 0x1a1c3b3489b8aa6 0x24143f98757117b 0x231e0ab82e5017a) (w 0x6d400782fd0a31 0xeaa28cc50d084e 0x2ac07648d988fe 0x102420f48dd80a2))) (q (q (w 0x23d6280870491cb 0x5ce21288b302e5 0x24061b684070839 0x27c434281270e39) (w 0x107c3ef8529080a 0x1d342a683c90d2a 0x1534462875b0062 0x1d6c018874d0792)) (q (w 0x1d341e4854d084a 0x1f7a462c75b0062 0x1ad42c984070ac6 0x23141e3854d1166) (w 0x106c45181408ac7 0x15020a0c7df080e 0xa462b1874d0522 0x13d407e83c70281)))) (q (q (q (w 0xf1c45982911412 0xc3a0a0c8c50a9a 0x1a2a148c31105ba 0x249447d87630812) (w 0x16c42f4899e85bb 0x1a2a16ec2dd019e 0x15062048311824e 0x23443bf81671119)) (q (w 0x1de446c8a110f0e 0x1a2a0a5c3c70296 0xa7c13845638d4e 0x228e31681308d4f) (w 0x1c942a086c10b25 0x1bdc14b86dd0496 0x10422a0c6dd0492 0x236c040877f012a))) (q (q (w 0x26bc169852d0bba 0x1f1c1bf81c3101a 0x14841ae837306da 0xf2420f841d0afe) (w 0x16cc31685af10d2 0x4b433681270d16 0xb7449281330c9a 0x1c3c14f85410ec6)) (q (w 0x1b741258725048a 0x1b7412486f7052e 0xf2416e841e8103 0x1d8c12587250eaa) (w 0x1f34122870f0a82 0x142c36e8081082a 0x20636e82490dee 0x712208c46f13bd))))) (q (q (q (q (w 0xc6406880d511ba 0xfdc3ca878f0b02 0xafc3d985b90b76 0x11c40f483610eaa) (w 0x108420e87cd0792 0xb7420a87430f06 0x16c14f80cf065a 0x4cc32640d58102)) (q (w 0x35606a81c586e6 0x141c0a6897d0ef1 0x19c3aa810d0162 0x19b42ab83c90a3e) (w 0x4b4210841d0c9a 0x49c0e2868b0266 0x1a1c3bf850d05ba 0x35606a82650102))) (q (q (w 0xe720e2c2dd0845 0x934096866d0176 0xaec1148081030a 0x43ee431985a6) (w 0x161c2cd80d10462 0xc4c09685d30b66 0x71418c805b019e 0x23f43c3847103d2)) (q (w 0x93434382170efe 0x2040c287430eaa 0x614f82bb0452 0xb9c18a80031469) (w 0x109c23a874105a6 0x23f43c3847110aa 0x8a40c280e901aa 0x1dfc286805b0716)))) (q (q (q (w 0x428580810d0e 0x1b40be80788003 0x19344ab86ad1132 0x17a44ce813305da) (w 0x109c28682bb0452 0x16c411640d188ea 0x1a2c067829f01a2 0x1a1c3bf8855024e)) (q (w 0x61400083c90eaa 0x158a000c2dd0102 0x1cca068c0c1018e 0x934000876308f6) (w 0x2040c282290576 0x7163568a2481ab 0x49c1ae88af0d15 0x236422e82d9091e))) (q (q (w 0x1d8c1e380810756 0x1e1c06a87550002 0x1d5216cc4150f9a 0x93206ac0d510aa) (w 0xb7621687f302ae 0xb743bf81671315 0xee4176830f05a6 0x304063868b0812)) (q (w 0xaec11481850d82 0x11c414f83c700b6 0x1d8c41b808105b2 0x8c2189c0d50002) (w 0x226218cc88d0ac2 0x59c3bf82dd1066 0x1a2c204831902be 0x11c406a8313024e)))))) (q (q (q (q (q (w 0x1b0441b82d903d2 0x16c15d8229030a 0x43b1829f078e 0x2c44b340d58102) (w 0x99c12780e901a2 0xc00b856b0922 0x994204842d0cda 0x5140d9868b025a)) (q (w 0x49c15f816502c2 0x7a4238888d032a 0x1d0c3c188fd0f0e 0x16642df83c70d82) (w 0xa7c06a85b10b3a 0x216404080010ec6 0x20414f80d50b62 0x31c472868a8003))) (q (q (w 0x39c1be88ec8163 0x52c3bc8755116e 0x16142cf84e30b86 0x8bc2d785b10b2e) (w 0xf1c12386f70162 0x1c9402d86870ec6 0x10f420a80010f76 0x1bda058c08102ce)) (q (w 0x91c07440d1903a 0x1de4073c50901ab 0x43dd87251422 0x2c6058877f082a) (w 0xf243aa850b01a9 0x600087250162 0x1c3c058c24101d1 0xf243aa850b0002)))) (q (q (q (w 0x4120870e81ab 0x5863bc88270297 0x5963bc85090161 0x1e341f588e70c99) (w 0x10e20d9c2f30746 0x28540ac84b105be 0x1dfc23a84cd0336 0x8d411b85dd0366)) (q (w 0x16c0c284fb0422 0x52c04081e90996 0x1c3c0b0855f0e76 0x5fc266414b8002) (w 0x22a20d9c4750d26 0xfac20e81c906ba 0x6cc3bf84b70746 0x52c399848d0bba))) (q (q (w 0x157c0f484710996 0x1cec04080d502c2 0x1cca040c0010e1e 0x5842af80810db2) (w 0x206000870f01aa 0xc420a5c15b0521 0x4387855f0102 0x101c20187c68103)) (q (w 0x1b04245859305be 0x584040876306fa 0x56e03880d28103 0x2043aa850b0161) (w 0x1522040c0010e1e 0x58404087870f9a 0x1c3c288841501aa 0x119c45640018002))))) (q (q (q (q (w 0x2c609a864c8103 0x13e4277847512ad 0x586253870e81ab 0x6ce00089eb0edd) (w 0x58411ac3b50c32 0xc6c0018a3682c3 0x93e21381a312ae 0x15c2133c88712ad)) (q (w 0x1dfa16cc0cf07de 0x140c0b042dd8a72 0x5fc290858a8623 0x42c31081130a2a) (w 0x932085c26506f2 0xfa2089c01d030a 0x74481431382ce 0x1bbc44c82e886f3))) (q (q (w 0xc240e18047008a 0x10741b988930e26 0x1b4001838b0792 0xfd40ba88928613) (w 0xc261e48309083a 0x19543bd86e71142 0x49c09686370ce6 0x1b7c1bc86eb0266)) (q (w 0xe721dac01d0dc2 0xfd431082e185c2 0x1bbc08582be87eb 0x21c0ef84bd0746) (w 0x18b42e083f500da 0xdcc0338545084a 0x7437089330816 0xfac1da80e90996)))) (q (q (q (w 0x1f92085c3c90afe 0x16ac08586730192 0x2322085c01d0dc2 0xc2433943b5803a) (w 0x42c09981270c6e 0x42e00e86e1076a 0x51444c88330fe5 0x16540c5819502be)) (q (w 0x1b9a0c5c05b1006 0x42e08583098ef6 0x1b821dac2ed0345 0xfd6085801d10de) (w 0x10dc4f381bd0071 0x1354249863706ba 0x1bb40f484d306ce 0xe63618471055a))) (q (q (w 0xbcc1a281430745 0x1b0c23381e90dc6 0xa6c15080e907ea 0x1ca4085801d0dc2) (w 0x1d420a1c6ef0996 0x5fc11e88870636 0xe425a88e308a6 0x62c308812d0caa)) (q (w 0x7437081e908e2 0x1bb423a84270a22 0xa8c33986c3055a 0xa64089801d0dc2) (w 0xfd43618143073e 0x18043e040398216 0x1b841e482450dbe 0xe437a8557003a)))))))) (q (q (q (q (q (q (w 0x196c184401d8612 0x144401c86f50aae 0x3a401c86f50052 0x7600e86c30226) (w 0x7437482070bf1 0xde4375401d81d2 0x62c308401d803a 0x263425a82c50053)) (q (w 0xe623881e906ca 0x1f3a074c499028d 0xd540c840c5818a 0x44e29682628217) (w 0x720a1c8110e8d 0x11cc25041478a12 0xf0c459417f884e 0x6f620588ca8323))) (q (q (w 0x1d52103c2a504a1 0x95404e425187c6 0x24340d685d706fe 0x45c038806f00da) (w 0x9640d6409d8d62 0x454037890d101a 0x19c03286b100e2 0x123406e85d6822b)) (q (w 0x98e282877884ab 0xa0e141828b003a 0xa0e14189d90e35 0xa0a156c2e90735) (w 0x27412a87050182 0x40c0328063020a 0x102c486428380ce 0x3642eb4309880a)))) (q (q (q (w 0x1d94141875901be 0x27408a811d0612 0x414031806700ca 0x1034486409d8206) (w 0x10fc3b84115881e 0xe04167890d099e 0xab427784f906fe 0xc243b281150eb2)) (q (w 0xba44bf42838d62 0xe6a156c36d121a 0xec17485d7012e 0x4dc3b282ad0112) (w 0x1c6c082806300ce 0xad403782830232 0x6dc129871b0e0a 0x40c04e82ab0562))) (q (q (w 0x19c03286b1020a 0x1f41ad409780c6 0xdb40e7808880fb 0x40e09b8764813b) (w 0x175c007803b013a 0x18c04b806f0fa6 0x1f2082c0f500ce 0xd24044407d807e)) (q (w 0x7640e6807d0096 0x3c082811f03a6 0x1f4c08485d701ea 0x1bc04b806300ce) (w 0x40e1848102820b 0x1ac445a810500ce 0x1dc2082c09700ca 0x1b4c0c082d908b6))))) (q (q (q (q (w 0x1c1410282010eee 0x156416c8776836f 0x1b4c0c0845b0ee2 0x6dc161824b0e0a) (w 0x274c0d287590eca 0x1ddc16c86d2836f 0x116c10282010ee2 0x6dc01d80450112)) (q (w 0x274c08b82550e0a 0x1d643b280f309e2 0x45c060882881e7 0x175c24680f10e0a) (w 0x2240ee815f007a 0x1d6407981ad03fa 0x4541ab834b06a2 0x1c403183eb0612))) (q (q (w 0x19c04b87ff121a 0x194082871b0556 0xd3c044403d8d62 0x3ce2eb803b008a) (w 0x47408f81fd01e2 0x1c6c155803d1076 0x1ffc4868071020a 0x18c03380650d62)) (q (w 0x14f4131403d812e 0x24341e884db095e 0x92c36941058696 0x15643b2877705b2) (w 0x13c44e9845b0ee2 0xb0c08281dd035a 0x19404b86b10112 0x1c6c02280470076)))) (q (q (q (w 0x1d9412a870513b2 0x30405d801d0612 0x47408a8759022e 0x18c05985d700da) (w 0x116033803d0202 0x11410082f50da5 0x1d6438289d90e36 0x45406082550eca)) (q (w 0x19c08e81170612 0x175c0368101013e 0x116031803d0166 0xd6c2d984b51145) (w 0x2034060890d045a 0x97408181191436 0x19c03f81cd035a 0x2cc2eb806d0202))) (q (q (w 0x1c6c14c8063007a 0x11415887050556 0x122a03fc0650d62 0xdb448682e906fe) (w 0x16c42f4873f0eca 0xec11687590112 0x19c08c80c101be 0x2cc2eb806d0202)) (q (w 0x1c1414c8063007a 0x19435880450562 0x27ac3ac403d80fe 0xc2408a876500ff) (w 0xac438d8705007a 0x19435880450556 0xc4494403d80ce 0x1d6401e874b008b)))))) (q (q (q (q (q (w 0x1d6204bc067022a 0x3cc4864045808a 0x47c07a80f103fa 0x18c033811d1076) (w 0x1ac403282ab012e 0x14b410988b881e7 0x24340d682790bae 0x3cc038806f00da)) (q (w 0x19c03286b10556 0x14b407b40f380c6 0x1b448681ad0bae 0x194358807100de) (w 0x3de04b806300ce 0x1d6404e89d90ec9 0x37406f803b0e0a 0x6b4060890d0bae))) (q (q (w 0x20ec08f80f501e2 0x19435880f7023a 0x1c6c04b806300ce 0x37c03f409d81e6) (w 0xd241b6804b0eca 0x74c0e6807d0112 0x1c1438d81ad1072 0x112025c6b10562)) (q (w 0x69403c807d81be 0x12e35882b10096 0x243407a807d0231 0xf43a580670096) (w 0x19404e80f3012e 0x46406c80448097 0x1d2c02585d701e2 0xf604b8063007a)))) (q (q (q (w 0x175c1c3825d07b1 0x1b4088890d035a 0x27401e807100de 0x1940338063012e) (w 0x142c00e403d8d62 0x12e285874a808b 0x1b61be83c307f9 0xc4203ec4d70be1)) (q (w 0x14143c3407f8062 0x27603f8752812f 0x3ce3b181610ea9 0x1d4a07ac2470039) (w 0x2cc2f840f78a16 0x141407941018172 0x41628280f48207 0x3ca088c50b01e9))) (q (q (w 0x142c3a441178a06 0x47e2828000823b 0x1b320dbc79b11f5 0x140c3a441cd8a06) (w 0x7f6282881c839f 0x36e07180db0be1 0x197a100c5050039 0x1ea2116c3e107ce)) (q (w 0x7423a842713a2 0xb7c25842538492 0x11d421387f3086e 0x976124820084ab) (w 0x1ea400e42638e1e 0x15fc0e387b08507 0x1c044e7816b03e6 0x114c1a982630032))))) (q (q (w 0x109c286818f1132 0x54c386824908ea 0x5ac04884fe838f 0x1c044e7837d0af2) (w 0x10dc12a85330032 0x109c2868153038e 0x94c1248a1108ea 0x92400e87f50e1a)) (w 0x2442a587a88123 0x2465088249003a 0x1bfa0b5c15904a9 0x1c79442))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16913277052),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,77380587638373577205080233),(12,139103724535895),(13,51509734935509093791522631834990166022),(14,1474612),(18,98967322140813),(19,14228693133),(20,13614737583812632772649),(23,1139536064345866327),(24,16979255381),(25,11363433064927097757716),(26,108202919607636518030991401),(27,9335183037310225391812),(28,8523427148497397751849),(30,8412431456273702166628),(32,116562259910788),(34,1474645),(37,125358553464885),(39,1153045214363582623),(42,34156139369260885760835601),(44,1491011),(53,1477242805553758249),(54,1026944424528748748),(58,8301967182757513912470),(59,127006949040225),(60,67102467358087024028598414),(61,2695479),(62,594281042293027106007618306180),(63,712789),(64,13577312604388663361577),(70,8191322759755786788996),(71,9335137974920974426269),(72,8523427205127951687734),(73,9076811514592278274183),(74,1040433780048076967),(75,138554572144693),(76,140753059504344),(77,9076816015442857910427),(78,131955623329879),(80,116557896908865),(83,4169428083101386858537),(87,262470492037476332793527459884),(88,138548129792097),(90,7859128219301800099880),(98,77380587593332083373015208),(102,131956831232041),(104,138553767395452),(105,936857034120347781),(106,69823915641898979055435910),(109,1080982120351064196),(114,819742003734659205),(115,12953026661),(116,13577366650331427348521),(117,756683909819277361),(121,138552828133500),(122,1581108),(123,131955623329845),(124,8892253978219175354504),(125,9076811514592278274198),(126,9445872500154570481852),(128,1080981019094589574),(129,138552828133429),(130,1581181),(133,15436669071),(135,122060220833927),(136,1581141),(137,8080529691580627828890),(138,8412719718539650654308),(139,138552828133461),(142,123159530176565),(143,16913276981),(146,105563720646720),(152,210014103412791),(156,9445818460808271995045),(157,116561924366501),(159,9445804949459567386838),(160,1139537164662710374),(161,125358688600150),(163,1474661),(165,54500457445393728444909559969006796804),(166,7674561686727914750087),(169,1040457422299537541),(170,70126147164347284642439316),(172,810742502202318980),(173,7674777888098605998213),(174,1026915284316102788),(176,138546787311701),(178,138553767420028),(181,5111761501162993580262940938141828),(182,954843394345042045),(183,1076480171736342663),(185,9445746394417134182484),(186,120411020501140),(191,1085494519158710445),(192,819750800968704134),(193,126455716831369),(197,15533198967478426140713),(200,1153045214363574485),(201,9076770979996205637767),(202,1333122667527872548),(204,1769972931565568044),(206,1824004582758588422),(208,202867479470142),(209,74357793388417197140459718),(211,262463237744594295481530769412),(213,4787215711311954991283090314657960),(214,102266259734690),(217,1134975281657290807),(218,1085493419445952708),(219,6510010399),(220,77380587377136758519251089),(221,9445746394410288734295),(222,1153045213557809297),(224,139103724937379),(225,120411020501188),(226,334877564442668547066947651082907165196447),(227,138552693669942),(228,227056735281239),(229,123709488275589),(230,116559507857448),(231,123159530414176),(232,72241877799447149084442760),(235,131957436039341),(243,89469365953408239785025574),(246,508963388580700177),(249,69823915677937673894011027),(251,8892267488468435869832),(252,125359358738517),(254,16913301557),(255,77380587593330982787858601),(256,1474685),(259,1878034033922203674),(260,8855301950424768430248),(263,106114146811944),(266,837769598330101906),(278,954848891298914397),(281,76473819441644812828483746),(282,1134975281657454647),(285,126459138850869),(295,41875671934268693385341596796362080424),(296,9298113844446847803421),(298,76171182113334440890826916),(302,1384573),(303,1387199398966370324),(304,609139043437913678975786860679),(307,4990047236500344315688310736748678),(308,1540284404713701431),(310,9445872475962495828130),(312,463918594536169494),(313,74357239914028594649227399),(316,869298643609600157),(318,851279847053607069),(320,9445872508947844579485),(321,138550680387638),(322,9335137996365947740328),(323,8191340761509711290510),(327,125354795368545),(328,812186592599971418775486529540),(331,138552693194805),(334,170428664832031),(339,1085494519158989007),(341,869299742987010207),(347,105565935550622),(348,37783101322570960462135344),(352,34156213156240482892234800),(354,111225344864159681416273961),(355,32039855016569794759639046),(356,1139543212245655740),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(360,124804368744580),(363,9335137995816192090209),(364,4169428084752130695209),(365,1139543209761308724),(366,9298194909241214246999),(368,972894631258914949),(371,116561924366468),(372,125358017388676),(373,125358554259588),(375,1013431976446255249),(378,436896996302069780),(380,138553498271829),(384,1139536065151557845),(385,126457663250566),(386,589328980125787105439928926342),(387,1049465718045319208),(389,51681207705622),(390,7932955736241568268438),(393,4058752127206357917737),(394,3837314618986638794760),(395,123160269267102),(396,34154442048102784706068502),(398,923326993851793540),(400,450654305036616297564489834561),(401,932334193106534532),(403,508963387104223273),(404,986377388634980484),(405,954843394345042021),(407,633901773269415008816898678953),(408,123158255108150),(409,549700692145365843257385468049),(411,1044961022799651021),(412,76472970819351584565633204),(415,127008962617485),(418,508963938336628784),(419,14130714927699797540944),(431,193520556802127),(432,508963938336628744),(435,13577312605488242237457),(436,25637543998),(443,9445872495206566756540),(452,981902380739747986),(454,125359358738485),(460,1026937273072009348),(464,8412724226536854765700),(465,62129319952471),(467,76171182117839140768383168),(469,132506722246871),(474,74357793388417197140459591),(475,122060220833990),(476,999917878962077846),(479,633901471333153050184327233708),(480,1134987379439861813),(487,1139543209829318818),(489,188572083167263),(490,9335137996365679403184),(491,70126220951342823417462991),(500,495453140528119846),(504,47833453879327),(505,1040457422433755271),(509,153941761490952),(520,10920927384338698674184),(524,9335137994716412027049),(529,123709958062161),(532,8560329705975069728903),(534,69823657410009289765150852),(536,1135023664128901252),(541,1026926827711545476),(543,463924093772111927),(544,1139542662221308052),(546,1860047126223708198),(547,34156213151733582917869606),(548,954843394345041973),(549,125358553333813),(550,1337629569448730662),(551,125358553669716),(554,1071984270166769830),(556,4169428086949677555753),(561,118761551470739),(565,1139523418888609949),(571,1139536614907355324),(573,1013428127954018461),(580,309519165997544756919495245870),(581,123709354033348),(583,1477237857751433257),(587,9445872508400907755668),(589,307042076661112988414421516332),(593,77380587588826834210062549),(598,9224412492627606724791),(600,1135039063399170220),(601,138552692867125),(604,111225344837137533896097839),(605,131954348261430),(606,131957436039345),(611,131957436039342),(612,131407076245678),(614,1080990919531282598),(615,9076838540037728886919),(619,8523368657784918950023),(626,13577312605488242360365),(627,810733704968315012),(649,1477237308465381417),(651,7969961830873688367239),(652,8892371100950639181959),(653,9298194964773397504163),(654,1153060609002873000),(663,138555311210682),(666,1130528865292820684),(668,62129319977047),(675,495449291163705399),(690,1787965337157812228),(691,98966516703367),(692,63475284052849770200481939),(694,77380587534777040806256789),(695,1724931989905834064),(697,3837386685926659776550),(698,9335137999664684073136),(699,3547445),(700,14430150804),(701,3837314618986638794793),(703,118761551274131),(706,3514649),(707,3547417),(709,1071984270166614182),(710,15033663553),(711,13577312605488242499632),(713,122060220833954),(714,3449129),(715,3481897),(717,3547433),(719,1333122118241820708),(720,1819512527466643500),(722,131957436039359),(724,9335137996365948010660),(726,139104396042456),(729,3547447),(730,3252549),(736,3547457),(737,1261054628465025046),(738,72544109497576526230200526),(739,756685010740740136),(742,3023177),(743,5838921759),(744,1139537714687090857),(746,14610298737421724516418),(747,1026900988382969956),(748,963856087936049173),(749,864771401797632064),(750,1134987379439861884),(751,1535784652907249672),(752,131956697071669),(753,53332152926263),(754,3449175),(755,9076784491345179041942),(756,3514711),(758,1108018014853988545),(760,131951194325124),(763,1153045214162165905),(765,963850593599782998),(767,487325227694884052937059739584920042668135),(769,3481959),(770,188023401275411),(772,1139545961226051797),(773,819735405523927094),(777,3481969),(778,9445818456959444779215),(779,911191879182720413593175392304),(781,1035908187637710950),(782,77380587557302186171629781),(783,1008886589873487968),(785,4169428079254102523912),(786,1076479072627450006),(792,10604380225),(793,9445872508950864920789),(797,64381498707634834069553192),(798,100067639189659),(804,227055661408311),(808,131956831748201),(809,633901773121796015282944852148),(813,1153056760108163285),(814,508966136084504593),(820,65894242622850078675615876),(823,711649014467035166),(828,851279296895164548),(829,9335097462319832473764),(835,56630687752233),(838,139103590449315),(840,1139543210634780829),(842,140752589619407),(844,122060220833942),(846,8855419053362740609158),(847,1139534415682797761),(848,76472970819332340091953300),(849,1071984270166999137),(851,463918594737496086),(853,8781695141208258961583),(854,609136625549358428175966994583),(855,1126026915805282482),(857,8560320698774942294165),(859,8523409190731657134287),(860,4868352778273971378819967776604294),(861,1153060607123431581),(862,1966243),(863,1035946675980648595),(869,126454307012705),(876,1031443076219117701),(882,8449622215536330580174),(888,8560329705974398378119),(889,9335160511064878801074),(893,1139543212245287080),(894,77380587516760990881153089),(900,99517077045288),(901,76473007717344430653874309),(904,1153027620095909937),(912,8486258940772507901992),(918,131954281414768),(920,72543150154257864512987270),(922,12101573076292473487368),(923,1139543212715155613),(924,77682819043730490698145949),(926,9445872513896787853474),(927,188022998622263),(928,76171182117838041390874820),(930,1396149423549374502),(943,131957436039355),(949,71637304308265030409142420),(953,4058752127205888016406),(954,1013429776952729733),(960,8855473088854506528832),(962,981897982156128310),(964,1585329197751697495),(965,819747495520755752),(968,139103322226904),(969,86871888109596),(970,3383607),(971,2547993),(972,123156577132584),(974,170427993677865),(975,1139528367697362984),(976,4169432591648816554025),(977,154487222747191),(978,23019110462),(979,1031444175731146949),(981,9445872506201884500116),(982,8855193816749140795432),(983,9445872504003666575573),(984,71335183677961896652873934),(986,116561117970485),(987,8744711522236567945300),(988,141304223498304),(989,141295566454848),(990,140754468921580),(991,77380587593332080285900957),(992,51682885509175),(993,923346238124040346),(994,1085491220154351823),(995,1135026966690889852),(996,138549069316193),(997,1153060609606951141),(999,1153060609002873020),(1000,262470492037476332793191841836),(1002,138552827101237),(1003,163281637924886),(1004,1013428677306998929),(1005,1720437186975481918),(1006,1261055728110870548),(1007,1035947774888738918),(1008,3383655),(1009,1139532766213980314),(1011,13577312605487772336169),(1012,138555311251631),(1013,138554572144725),(1014,7932964725840985636894),(1015,609136020532996765649718132870),(1016,9076816018191838306482),(1017,127008962543780),(1018,116560446799925),(1019,69219231389185426411004063),(1020,138550746546229),(1021,117661971955765),(1022,981897982156013608),(1023,986391683158745236),(1024,62129319837763),(1025,3449161),(1026,2892105),(1027,125354794983452),(1028,609138438975003871658447847592),(1029,1130522268155822230),(1031,9335097462319832735908),(1033,131954281152609),(1034,1108009767241474203),(1035,105564391350312),(1036,9298289548613520146631),(1037,53330005245983),(1038,138553766936629),(1039,140753059373269),(1040,125357210992693),(1041,117660629868630),(1042,116561118240852),(1045,423386198426705958),(1046,125355600879656),(1047,74357719601440902302064791),(1048,8560320698775009263749),(1050,8560320698774472663204),(1051,3514697),(1052,1076465876877131958),(1054,127558718431395),(1055,1337626268631859208),(1056,137455463973027),(1057,170427993604127),(1058,1477236207812902953),(1059,12886196368),(1060,74356280566225577106915463),(1061,8892357587952733921380),(1062,1477242806694625321),(1063,1153060609002578093),(1064,131956697014313),(1065,1139536064413335652),(1067,105563720261696),(1069,1932101420115869764),(1070,77379665184063656159223908),(1071,125358687567925),(1072,1441187618913443888),(1073,8523220018653901873302),(1074,8560329707621518287023),(1075,117660696887350),(1076,3481929),(1077,2695449),(1078,1031443076219510932),(1080,12886196321),(1081,9335034403677772824780),(1082,12886179937),(1083,13614165527149926465544),(1084,105565330874422),(1085,67708037108554362927185950),(1086,76470978287233507569860753),(1087,74357793388417197140197542),(1088,117653516058678),(1089,972895731307806868),(1090,71939609662750368669941926),(1091,117661570228358),(1092,8523404687681584226503),(1093,1333122667527872550),(1094,1333127615330197542),(1095,188023401275423),(1096,123158188703798),(1098,210014305050718),(1099,3137895),(1100,127008962560166),(1101,76473450452700903064961188),(1102,9076811514592278274246),(1103,131957435981998),(1104,122601385500727),(1106,1139531116677685405),(1107,9445872504003733766317),(1109,1612350795918647366),(1111,9445746394417134698655),(1112,9445818456959042117839),(1113,1153045214363582679),(1115,9445746394417134690449),(1116,75564874335441879278280861),(1117,9076843046387410083975),(1118,8486511133005321789481),(1119,9445872513900143747260),(1120,1080990368634101844),(1121,1612350795985772582),(1123,567044245697730785194371637289),(1126,7932901679850289528979),(1127,8855301943827497287845),(1129,8855391997672062066729),(1130,77380587570805837959577750),(1131,911193692829240380157581721669),(1132,132506520920279),(1135,9445872506202756776100),(1136,968373436358566035),(1137,130857387729094),(1138,1153045214162247839),(1140,1720435537305067551),(1141,3800421122589795188744),(1142,8449590689239293116622),(1143,972894631594729629),(1144,972894631594729605),(1145,981897982156210240),(1146,125356540403766),(1147,1153060606586691772),(1148,237502095745086),(1149,20804198431),(1150,132506655138008),(1151,8412674679793524318365),(1152,1013428677844263057),(1154,118211795779732),(1155,77379554463060768196911254),(1156,108312969494662),(1157,8892375605650314944687),(1160,8892262985418564313228),(1161,9335052420825128099997),(1162,981902380337037398),(1163,8191210140077751648279),(1165,1139528367697477686),(1166,139104396026024),(1167,9445818439365111021713),(1168,25637544030),(1170,170430141308983),(1171,77380587593332631518183569),(1173,116560447184950),(1174,9335079440223869345949),(1175,125358554218560),(1176,125355600551976),(1178,138553767411766),(1179,170428664832022),(1180,123155772080193),(1181,125358554144852),(1182,8892398122548000759940),(1183,14430150852),(1184,170981642264638),(1185,131956697890928),(1186,125358755455073),(1187,959366236432547868),(1189,68010121075103512023670824),(1190,125358554136630),(1191,29058588703),(1192,138553767493696),(1193,1134987379439861861),(1195,609136625549358428175966994566),(1196,1026900988382969981),(1198,123157516656694),(1199,8892267488468435869836),(1200,125358687887446),(1201,9076770979996205965462),(1202,4990064567963310287404147288637574),(1206,125356473065558),(1207,131957436063918),(1208,130307430326404),(1209,1108013067185864867),(1210,4169428079251954999304),(1212,609136020532996765652402487430),(1216,8523413693228685508742),(1217,1085497268072390820),(1218,129757876101316),(1220,9076770979996407218326),(1222,130857387728993),(1223,1013431976446238865),(1226,227054990180374),(1227,1153054010859258061),(1229,123709488275652),(1230,188022327394359),(1232,9224480049372071608498),(1233,129757943210147),(1235,235303072489566),(1239,118761551708293),(1241,9335097462319832539309),(1243,126457864577158),(1244,9298289543114351354042),(1245,1139543212446908631),(1247,1008926177124515936),(1249,810742502202318983),(1250,140754468831411),(1251,123709354033300),(1252,549710667369995814319500083332),(1253,864795044384989340),(1254,1544788004341030967),(1258,74357830281905344559308966),(1260,436896996973273110),(1261,92369446248488),(1262,71335183677961896250147013),(1265,9076870068535266394247),(1267,71335183677961894102442152),(1269,53332152950839),(1270,1153060608667033757),(1272,1153060609606557853),(1273,1396172513494884393),(1274,227056735281214),(1276,1139543212245549244),(1278,14430150789),(1279,609136625549358436971187585161),(1281,1139548160853319905),(1286,140753663484120),(1288,140752992379096),(1289,9445872502350774812829),(1290,71335183677961894102401192),(1294,3579060201954503745558),(1296,138550679609398),(1300,1153060609606852813),(1307,623994323909329235074583462020),(1309,4990064567963310287404147288637573),(1310,127008961519655),(1312,5132024103121443089840328007811204),(1314,5132024103121443089840328007811207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc20586ad00f1 0xdfc3c282fd099e 0x1b642bf83970c16 0x19d432b80bb10da) (w 0xe43818127025a 0x1be423a84270a1a 0x71c04886c5048e 0x2572039c2830e1a)) (q (w 0x91c37c80730aae 0x2022039ca110506 0x1e6258819b098e 0x1c0a014c0290b1d) (w 0x153438686f90072 0x1b14039854b0a9e 0x1b12039ca110122 0x91c37c40918072))) (q (q (w 0xf143808019026e 0x85437941c780e6 0x222444f8785034a 0x2904002800312ae) (w 0x2852129c91b084e 0xc6c25484c70336 0x91c062842704a6 0x1054286854f0496)) (q (w 0x71c23a84270d46 0x8cc3e540c580e6 0x11437f42338ba2 0x24438641c7838e) (w 0x31437c854b0492 0xe43864091838e 0x924362851d0df2 0x24606281c70122)))) (q (q (q (w 0x1c0c1e483c71235 0x2884048c0730122 0x1cc38183c90dfe 0x10dc0ab8a1480e7) (w 0xc6c3a084b105ce 0x11440cd817d110e 0x316213880908a6 0x1ca048c0910505)) (q (w 0x1ce048824710f2 0xd9423888d70e69 0x11d421386a3096a 0x71e12082008123) (w 0x1fea129c4b11429 0x90402242638032 0xac611e8624855b 0x242410883850d5d))) (q (q (w 0x84623a84270de2 0x90c15ac2ad0e29 0xb7e28287248587 0x90400e82c305ae) (w 0xb0e0398243026e 0x200c048c6130121 0xb7a184c6270c52 0x90400e83118032)) (q (w 0x13442e6884c869f 0x124c176836508e2 0x66c2628a150346 0x1b1c39184b5084e) (w 0x4dc15a807286ab 0xf5c1aa84c6856b 0xad41e2837d048a 0x904286834f0e2e))))) (q (q (q (q (w 0x11d421386a300e6 0x1ca15ac2c3026e 0x1dba15ac2b50486 0x1572161c3c70a0a) (w 0x90c1618a11023e 0x22ca161c241003a 0x190a1a7c54d078e 0x171404283558266)) (q (w 0x1aac0ed834f0e32 0xe0c25681ad10ca 0x109c25480090a52 0x8401282430d7a) (w 0x9044c281bf02b2 0xb0c17d84750fe6 0xf1c1aa87188587 0x25bc1ac80850562))) (q (q (w 0x11440bd88cf0346 0x56401082c308ae 0x26143f98025037e 0x90c12084270a1a) (w 0x66c129402188ea 0xbec00486f3113e 0x143411c823d1132 0x36c1208475084e)) (q (w 0x143406d82e3105e 0x960108475084e 0x5ee37980fb0ab9 0xd520dfc2e30011) (w 0x14bc2a687b90116 0x13fc4f38a15033e 0x18402083850676 0x9c0df85f105ce)))) (q (q (q (w 0x284411b817b0f4e 0x8412082430de2 0x114417d8453004a 0x10621384750a1a) (w 0x16c238883f1119 0x1b443b6871903d2 0x57c1768041078e 0x109c286845308a2)) (q (w 0x84169824308ea 0xf1c1e2811c8083 0x66c44f880a82f7 0x109c21b8a150422) (w 0x1a020cfc24108ea 0x26fc2f38211824e 0x66c44f42378e32 0x8dc2a682530346))) (q (q (w 0x2844312819f0676 0x84012804102f6 0x7423a84270a1a 0x1cc15a82430482) (w 0x9628187148043 0x9042a682010001 0x642ae40419422 0x90c50880410eae)) (q (w 0x15343ab40418482 0x43b7417b8032 0x1cc15a81c7033f 0x1d5c1e487fa846f) (w 0x8f601887568473 0x10411b80190471 0xad4120801d0042 0x14140cf402180e6)))))) (q (q (q (q (q (w 0x74010891d0083 0x91415a80730482 0x140c3a5402180e6 0x8de01088f480e7) (w 0x24aa11cc2450e1e 0x62129c701078a 0x8e412982b18492 0x8e612280210e0a)) (q (w 0xad6122824b1121 0x264124854d0505 0xad4122823908fa 0x266c11188f68473) (w 0x1c0c2a6844100da 0xbc0a3870112da 0x1c3c01087050472 0x844a6406d846e))) (q (q (w 0x13e4356406d80da 0xbec20386b70772 0xa0e06f84d68473 0x199215ac5010e35) (w 0x90403642c38a02 0x142c36642018402 0x4cc42e864485c7 0x1c6c3ac83c7069e)) (q (w 0x642a68243028e 0xd6e1b987fc86ab 0x4036802106a9 0xc433042018402) (w 0x90410043558cbe 0x36c03e420180da 0x51a03ec57f135e 0x6442f40db8482)))) (q (q (q (w 0x4dc188888086f3 0x1b4120801d0486 0x12c06d806c8623 0x1b4120801d0042) (w 0xdf41e2807c8707 0x90c188838310ea 0x140436e407d80da 0x25b400e43118da6)) (q (w 0xe1e4b681468707 0x113a1e8c5030db9 0x14043b243d98a06 0x7e60fc874887cf) (w 0x80403e80db0ec9 0xe32036c02100da 0x14040cf407d8042 0xfd6120801c8403))) (q (q (w 0x51a03ec70300fa 0x142c49d4147848e 0x74286865b0042 0x11e403e85570482) (w 0x9f408643fd80da 0x196c1fe894c8873 0x84286807d0aae 0xba03ec06d08f2)) (q (w 0x841cf891b0562 0x16b412982370e1e 0x8438282370e1e 0x94e156823780da) (w 0xec409588630cf9 0x242c26084fb08aa 0x197c35287bf0502 0x1f440e8253025a))))) (q (q (q (q (w 0x90c50683c51042 0x11e411b8241003a 0xde203ec02100da 0x8dc120801d0042) (w 0x94c01080d084a7 0x141411b807d0482 0x1f611b8241003a 0x152c11b802102c9)) (q (w 0x86282806d00fa 0x8400e8241046d 0x255c18d8a448043 0x1b6213889f098e) (w 0xefa03ec54d0131 0x11e40cd84c1131a 0x1a6034810c81a3 0x59629582130d5d))) (q (q (w 0x2540d681d108a5 0x116124804483a3 0x932109c23d0e91 0x15342208a110ada) (w 0xf2447e80210452 0xbc0188748846f 0x9062838748847b 0xafa129c5090095)) (q (w 0x3044b140eb81d6 0x1434262806c855b 0x1b623a80210452 0x1fca158c4d90ab9) (w 0x141c33e42bf906a 0xc4017874a877f 0x285437d81d687fb 0x10f64f5802483af)))) (q (q (q (w 0x12f426381db010d 0x11560048668889f 0x19da239c3e7033d 0x4dc094887501e2) (w 0xdfc0b7845081e3 0x5be1cb839d09f2 0xe7c26c89a312d9 0x11e4506897308a6)) (q (w 0xb442f882cd00ee 0xc5203bc50d0c3e 0x1d5c3b2805b08de 0x28744a843158da2) (w 0x148424b896d019e 0xd4c18a86a308f2 0x221c16982e5048e 0x2f427c837d073a))) (q (q (w 0x84176807711e2 0x254203bc4630492 0x33c1f783a5139a 0x125c239896d074b) (w 0x255c12384790a42 0x23c405e84f901aa 0x92401082290a1a 0x11e44ab40d580ee)) (q (w 0x1dc06a82d10be2 0x92401082290a1a 0x8f4100407788c6 0x11d406ac7570eca) (w 0x25b401783a4847b 0x11d4124837d047a 0x8f21d2c021048e 0x131c22d819310ea))))))) (q (q (q (q (q (q (w 0xc7c47b852f034a 0x2ec17484ff0636 0xe5c1ca821f0446 0x1dc0018249074a) (w 0x1434123847508f2 0xa0c1d0893e8327 0x21d211ec37d076e 0x11d406a83a1848e)) (q (w 0x14840c940d58492 0xedc14183168327 0xba41cb80bb01aa 0xc0c984f9072a) (w 0x53206ac47500ee 0x13e4174833d1176 0x2ec1cb839d02de 0x4cc32189390006))) (q (q (w 0x1d5c38c85cf0d02 0x143412380770042 0x5f421c414d81aa 0x13e4174833d08ae) (w 0xe8405d8397073a 0x1dc001800d029a 0xc11e80d50a1a 0x14cc158414d80ee)) (q (w 0x87c11286af086e 0x109c1238099072e 0x12fc3d3851882df 0x13f41c9876a8327) (w 0xe7411287f2843f 0x9fc10f853c847b 0xe4c0aa81ad0aba 0x13f41bf8193047a)))) (q (q (q (w 0x22640be816f09ea 0x91c0a6842711c6 0x1dc00680d50132 0x5363d3823c81ab) (w 0x43413e89d50ab9 0x3428680990742 0x3c19e84f90092 0x25b40178393048e)) (q (w 0xdfc0a682d3062a 0xbb403b82ff05fa 0xe94010824901aa 0x1d5c3d187dc829b) (w 0x27c05d83a10da2 0x924010814d073a 0x1dc06a82ff05da 0x1f744358844829b))) (q (q (w 0xe8436887570eca 0xbfc17682490042 0xe54169807701aa 0x5341cb80bb013e) (w 0x11d40b7845282ab 0x1240a68155084e 0x1de286807701aa 0x66c1cb822504a9)) (q (w 0x1243d384cd06fe 0x118c21386b905fa 0x1f411e88fd0d7a 0x4b438b40d588ea) (w 0xd3420e414d8cc2 0x3540d188e304c2 0x143421384750d72 0x1dc47e86bd08c6))))) (q (q (q (q (w 0x1b1c428857a81ab 0x1704075872c82ab 0x3ae098829f0c5a 0x99407581550e2d) (w 0x66c042815d044e 0x114c43f84b5097a 0x68c17680430092 0x8428685211176)) (q (w 0xcf42128003048e 0xb4c174831b066a 0xe5c1ce84fd09f2 0x35447e80bb08f6) (w 0x10e00180770492 0x1c6c20a82370401 0x12409682c28093 0x35420a8237033e))) (q (q (w 0x10c03b8249048e 0x148420f4043803a 0x1f74435848e8093 0xd34024845082ab) (w 0x12628683490696 0x258401088a10839 0x18e20aec415033e 0x173c32e867702b6)) (q (w 0x1c6c3918717092a 0x1154024815d0d8e 0xdf41ce82e105a6 0x23c405e84f906fe) (w 0x118c01080430be2 0x8dc0cf80d511fa 0x1dc20a8249048e 0x3c34e4043803a)))) (q (q (q (w 0x1de4b687568093 0x1c6206ac3eb076d 0x73c0cf415b8422 0x744b6824082bb) (w 0x25b43b2416f873e 0x5f4021816e82fb 0x80600e8475073e 0xc410fc5030469)) (q (w 0x1dc0fc8237904a 0x10c00e80210402 0xf6411a420188ea 0x10c23a80310042) (w 0x4b43508354846b 0x8211ec39f013e 0x1f742be8795124a 0x8f61ec819f047a))) (q (q (w 0x92402182350e2a 0x105423a8021003a 0x4c02442358402 0x17dc45988b704c3) (w 0x4cc177864484ff 0x1cc408342b1880e 0xf400180b7020f 0x1a0c204842d131e)) (q (w 0x1af409681270cca 0x141c15881330c8a 0x18c083403d8286 0x10b44c78003016e) (w 0x49c32f867d0812 0x22da05bc6bd025a 0x12d415c819f0a9a 0x30418c815f110a)))))) (q (q (q (q (q (w 0x2dc17d84070772 0x1d2c010829f082a 0xf4050875303d2 0x24bc23a845d0286) (w 0x11d400e8043046a 0xc1c366403d8402 0x10c00e8249007a 0x2de2808000807b)) (q (w 0x109c0628a3b146d 0x1b3410f86ce818b 0xe9a083c79f0042 0xe438b4201807a) (w 0x84c11b80770ec2 0x10c08380210402 0x18fa083c01d0492 0x4cc06283eb131e))) (q (q (w 0x1c543a383d90f82 0x92401082290a1a 0x41c021807d01e6 0x45a100c03d003a) (w 0x41c100804300fa 0x6fc3f94107807a 0x2064404411782ae 0x8341c286af0fd2)) (q (w 0x3ec08b85f11392 0x8411482390d7a 0x109c214850d0492 0x14bc0d288088403) (w 0x83418f86af1032 0x93c21385f1146e 0x83628680210452 0x45c21b831f00f1)))) (q (q (q (w 0x8041d9820d02ae 0x157412782390852 0x84114850d084e 0x67a03cc0990492) (w 0x1e4100c94507b2 0x74021803d020e 0xe7c0b7817c80f3 0x15340838043003a)) (q (w 0x5be01e80790132 0x278c17d870b0be1 0xda4213850d11c6 0x4b433188e1114a) (w 0x62c31381270d02 0x4dc3b6847103d2 0x2642a6816f020e 0x1e4010829f003a))) (q (q (w 0x1e42a68799007a 0x74124803d0132 0x836452887482fb 0x1714024833f089d) (w 0x1ab43124049884e 0x3c4466421385f6 0x203c2f88225043a 0x1c2c0d188f305fe)) (q (w 0x23a433b820d0426 0x263402d8309096a 0x5f438c86c70e46 0x1e42a6816f084e) (w 0x143401e8099020e 0x7412480210452 0x7e201ec01d048e 0x740798077087a))))) (q (q (q (q (w 0x16b447e80430402 0x8400e803d048e 0x1e609b867680ef 0x41e2d688fd02b9) (w 0x4dc097810d0cb1 0x260c1128221004e 0x41c4c684d9130a 0x7403b8a0d048e)) (q (w 0x2672013c03d0086 0x16cc2f28231147a 0xa7c098862d0c4e 0x9401ec021019e) (w 0x6b404d8109029a 0x14344b984b50982 0x109c23a86b302fe 0x155c09f4043803a))) (q (q (w 0x10dc49e87f280ef 0x259402180030442 0x92428e819f00ee 0x84114850d0aae) (w 0xf2c23a8427003a 0x109c15f4043804e 0x2064127407788ea 0xe2403b821d0d5e)) (q (w 0x259400580c5063e 0x8a423a84270492 0x14fa04dc50d0042 0x31640784a90442) (w 0x14ec262852910e5 0xb9c3f9822104da 0xc04d89b3018a 0x109c010822912ca)))) (q (q (q (w 0x92423a850d12e6 0x1c5401887168137 0x148c04d813e818b 0x10c00e80270796) (w 0x9c1e381ce8087 0xed4187409b833e 0xb9c2cc831b106e 0xb4c0a28157031a)) (q (w 0x742868985086e 0x41e02d8475084e 0x49c0e981d510f5 0x114c40483b1075e) (w 0x124c26984b511c6 0x7a40c58611020e 0x26c48e876d08e2 0xf1c12487190da2))) (q (q (w 0x143421384750086 0x9c00e80210452 0x9c1e381f88087 0xf640b0409b8086) (w 0x10c28387590062 0x61411e41078136 0x1d240108747003a 0x42412486cc8213)) (q (w 0x10c04d81070e2a 0xf1c38b4043803a 0xf41f3409b8e32 0x1841a481f6807b) (w 0x238c4f1880904ce 0x14043b28427118e 0x4cc321803d096a 0x143436885cf0d02)))))))) (q (q (q (q (q (q (q (w 0x1d5c38c801d0452 0x1db423c8021078a 0x41e01380430792 0x41c084c2490039) (w 0x92428e802e820f 0x1db4083819f0a96 0xf241e28757003a 0x1bf2083c0270086)) (q (w 0xf2438c801d0a46 0x1f5a098c0270086 0x33c0ca813f857a 0x5360f484710042) (w 0x57c22984b50079 0x89c27d813f111a 0x1434132814d028a 0x198c05d81e90a4a))) (q (q (w 0x1c6412486d1025a 0xf143ab80cf020e 0xf24098819f0042 0xf600e8043004e) (w 0xd4c4df807711fd 0x86c2c584570ffe 0x2ec28684fb09fa 0xa3412a83e6827f)) (q (w 0x5140af813f044e 0x67c2658195111a 0x92436881e908e2 0x16f4430413f8176) (w 0x198c01e813f0b2e 0x1b440ad81e9025a 0x41c09882490a4a 0x8402183c90e32)))) (q (q (q (w 0x741238027003a 0xf941ee80ae807b 0x17cc306878901d2 0xfbc32483610616) (w 0x84067822900b2 0x11c41b2805b0e3e 0x3d401e81370d8e 0xf407a81370e46)) (q (w 0x3a629186ba8087 0x13040c9827d0ffd 0x1c6c213898d12ca 0x143402184790a02) (w 0x1a6c05d80210452 0x3a439281290cee 0x9c20a839f0796 0x3d401e8137003a))) (q (q (w 0x205408940438212 0x9f40d6837f0416 0x26344b284c10326 0x1aa44b6842702fe) (w 0x84114850d078a 0x11e401e8027003a 0x9f440a87c2820f 0x1fc4153800f0a32)) (q (w 0x740bf81ad0416 0x9c1e5898d0982 0x109c286803d082a 0x22e440d80788227) (w 0x22640af811309ea 0x9f401080f505fe 0x10c08383cb0416 0x5fc0d68415004e))))) (q (q (q (q (w 0xf44c684c1003a 0xb3440a856880f3 0x1e44ab83ad0762 0x6b410587f1022e) (w 0x11e401082290a1a 0xa9c00e817f084e 0x9c02181070796 0xf44c684c1082a)) (q (w 0x20f417387f280f3 0x11e403c8007027a 0x744b68043020e 0xf203cc043007a) (w 0x11c40144107826e 0xa601e898d096a 0x18e402488890389 0x2384452802903d6))) (q (q (w 0xc2425a88e90cee 0x16c2138475131a 0x41c363872312da 0x7428680e90796) (w 0x841148415004e 0x92014c03d01ea 0x9c3928717078a 0xa401e813701ea)) (q (w 0xa6084804300f2 0x9c00e89450795 0x25b2021c03d082a 0x744c680498bc6) (w 0x840148299007a 0x25b42a3895080f3 0xf4013804301d2 0x7425a802101ea)))) (q (q (q (w 0xd5c3568118804f 0x169444f825b06b2 0x9c21382b71072 0xa4286807903b2) (w 0x8411480f50212 0x9c23a8048804f 0xa414c803d003a 0x1f0c0da40278042)) (q (w 0x82c12d87f111e6 0xa9c260883904fa 0x25b438b8427131a 0x143409b869b0bc6) (w 0x8a414c803d003a 0x3c22a40438042 0xa402180268093 0xf407a887501ea))) (q (q (w 0xa607a8874804f 0x245a01ec50b004d 0x8ac117867f0532 0x85c1bc404391f6) (w 0x14240134079804e 0x9c10b826281d3 0x109c4ee8984820f 0x270c0c0411388ea)) (q (w 0xd4c2628899031e 0x9c10b80210452 0xc0a98266822f 0x14a44d04119884e) (w 0x12a448a413186fe 0x4f610a81310f62 0x260400584c7034a 0x45c08c8159031e)))))) (q (q (q (q (q (w 0x84114850d114e 0x109c01382170032 0xe040b2411788ea 0x263429181168233) (w 0x1e41e4875705ae 0x9c10b8019020e 0x21a403586ce822f 0x10c16585af02ee)) (q (w 0x6b40af881502ca 0xd4c1ac84c51132 0x1aa4010850d06ae 0xb5c3b08365131a) (w 0x85c00c83c90eae 0x11d433d8831004e 0x1fcc1c882d3084e 0x10e0838079022e))) (q (q (w 0x8542a7827b0a75 0x99c01c800b0e2e 0x84114850d0d9e 0x109c01382170032) (w 0x27fc0e8403988ea 0x4c401c875f012a 0x19ec02189150a52 0xb5c3b0811700ee)) (q (w 0x41c1e48757131a 0x1aa403c842708ea 0x9c10b80190a1a 0x12ac04a88988073) (w 0x1f8c0898a41075e 0x109c01c83c5063e 0x1431e84fd08ea 0x8a40138217042a)))) (q (q (q (w 0x148c29b40438042 0x13dc02182610952 0x3c409088708087 0x76c1d883af0be2) (w 0x16940d1824b07e6 0x26140eb81bf098e 0x10c37982610952 0x263401382170a1a)) (q (w 0x10e01c8475084e 0x7042a582330a39 0x1ac021811c80d7 0x9c01c83c7078a) (w 0x131c4c6811c8087 0x6941e283c7004e 0x10e01c806b0086 0x92c08e81370f69))) (q (q (w 0xf1c444845100da 0x1ac23a84270a1a 0x10c0138217078a 0x3a43a540438072) (w 0xe601c83c50086 0x10e2d8858501d9 0xe6013850b0071 0x8a404c847d0499)) (q (w 0xe401382170042 0xddc05c897080d7 0x153c145849713da 0x18b2036c0390b5a) (w 0x7cc3d34077929e 0x54c49f861f00f3 0x11d41eb824d07e6 0x5ec3b2837d084e))))) (q (q (q (q (w 0x84114806b0a9a 0x1ae01c8027042e 0x153c50883390ec9 0xe4013821700d6) (w 0x2844036828e80d7 0x1b603580390a9e 0x1b438d813700d5 0x694005813c812b)) (q (w 0x109c0d184c7110e 0x5dc08c85fa8017 0x2c262887f035a 0x6401082290a1a) (w 0x16b435e8027042e 0x174423a84270072 0x1e449f400b82a6 0xdf41eb83f30be2))) (q (q (w 0x263412681530016 0x1b404a842708ea 0x85c010822900d6 0x2e01c85ad004e) (w 0x1f42a788250e91 0x2c3a584751422 0x2e01e803901d2 0x31c47d87970b85)) (q (w 0x2c02080268033 0xf628280268073 0xe2035c297004d 0xa0c3e4406d825e) (w 0x2c1cb80b30bba 0x1ac4fe837d078a 0x1b4282800b0cda 0x2c3ea8039004e)))) (q (q (q (w 0x66c43f4039804e 0x85c005800302d6 0xe7c23a8965004e 0x8a428684270072) (w 0x21a4048406b8042 0x1ac0af822f0b5e 0x84067818500b6 0xe41cf80f30996)) (q (w 0x2c01e819f131a 0x2764125872480d7 0x84067806b0dba 0x2c01e819f0072) (w 0x9c005803d103a 0x19448887c680d7 0x247c3ff82ab00d2 0x193410280d104f2))) (q (q (w 0x29433687c9026a 0x92c36e82f5013e 0x1e1c4ec87250ab2 0x2c013819f0d82) (w 0x1ac0108039019e 0x140c3a6400b807a 0xe1406c83ba8043 0x23ec1548940804f)) (q (w 0xf62a685268073 0x19606c80df0bb5 0x223a034c50f1139 0x1ae00586d507a6) (w 0x1024036c3a30d9d 0x824086407987d6 0x8c069808b00de 0x1b4a011c0630056))))))) (q (q (q (q (q (q (w 0x156436e80e70a3a 0x26bc2e3402b820a 0xf2403c841e80c7 0x1b54123801d05c6) (w 0x156c01586db0016 0x1f608886cc80f3 0x2c36a8039041d 0x1e4338802b0db6)) (q (w 0x1e62b788948073 0x14e436783c500f9 0x2c36a80390da2 0x1b4a03ec02b0db6) (w 0x1dc474408b828e 0x2463d3893e80ef 0x1874048840f0b25 0xb8c28785270d1e))) (q (q (w 0x1b5425b80770ce2 0x1b6c12186c50016 0xac01c86d10116 0x1f42a78247003a) (w 0x1b5203ec1050dba 0xac36d800b0a72 0x1f436780390da2 0x14c05480ec8057)) (q (w 0x14e2ff86708073 0x7203ec0b90c75 0x2ec00e408b88f6 0x22c44cb87fc812b) (w 0x2a620387c48133 0x1c22059c02b102d 0x1fc36740bb819e 0x34620787fc818f)))) (q (q (q (w 0x213a069c7c10d89 0x85c05f40e78aa6 0x3a6111801c817f 0xa5205ec0bd0039) (w 0x54400e40f1842e 0x41e10b824c820b 0x72086c21702b1 0x23bc00e41118442)) (q (w 0x2d605a801c8227 0x1bea08bc9470039 0x1aec00e4119842e 0x4c610b89ca8243) (w 0x6aa09ec2170671 0x85c329413f842e 0x54610b84e6829b 0x19e20a9c7390039))) (q (q (w 0x85c2b34157842e 0x7605d801c82b3 0x17ea05dc00b0e99 0x69a06bc0dd01ae) (w 0x230a06ec22f0f3a 0x226c0adc76108ce 0xaec4408167028a 0x2c3ad824b0d9e)) (q (w 0x1d6c2cf85af0c06 0x220428487590016 0x92c36780f50576 0x6220a2c5af0b2e) (w 0x57623384b7089a 0x226c23f81390219 0x524028815d0ec2 0x2c3ad8167002e))))) (q (q (q (q (w 0x220428487590a9e 0x92c36780f50576 0x11fc01b88be802f 0x9ac0a280dc806f) (w 0x1d6c0b3872b0eba 0xaec44080330016 0x5c12586cf01ea 0xce3a280dc802f)) (q (w 0x1d5a09cc28b0289 0x6e403a864100aa 0x30406180cb0036 0x8bc14c82a50cfe) (w 0x1aa43ae822b1086 0xa2c29f84930e56 0x2454233813900ab 0xdc50984a90ec2))) (q (q (w 0x14ec29485090eb2 0x59c07a86a90a7e 0x92c36782bb1102 0xa2c2a7800b0eb6) (w 0x15403d8734806f 0x464328805b0ec2 0x24543ac87571426 0x13d42948509138e)) (q (w 0x17643a3846b13e2 0x3d4354809f015a 0x1b3c15d888102ce 0x153c005875b0496) (w 0x4640ad407585a6 0x180c367800b0eb6 0x14243ac81670b5e 0x1b3c15d888101ea)))) (q (q (q (w 0x1ee005875b0496 0x6240f2805101b9 0x8642d38597030e 0x1d7413282a50036) (w 0x32c061822b0e56 0x119c0b3807b045e 0x14243ac81190ec2 0xaec44080f500ea)) (q (w 0x92c367800b0eb6 0x86422285a281bb 0x1440ae413982ce 0x198409c82750066) (w 0x14ac0d6891500aa 0xa9400d84ab0a52 0x23dc29f853b096e 0x4643b0846701ba))) (q (q (w 0x153c39586a90eba 0x8ac03a85090eb2 0x1ec11780cb0186 0x92c367816701ea) (w 0xaec440800b0eb6 0x86413280168067 0xcc01b86610bb2 0x30c11582a50036)) (q (w 0x8bc065872b0eba 0x1b3c0b380f500f6 0x2204005875b0496 0x165c2cf40178576) (w 0x32c00d80170b4e 0x8ac11782a50186 0x3d4395875d00f6 0x1b3c15d888102ce)))))) (q (q (q (q (q (w 0x1f54005875b0496 0x10c117401781ea 0xd741a387da8037 0x12dc20f842507d6) (w 0x120c32d87bd0926 0xa7c11483c9020e 0x119438b85050ec6 0x1d5c28487fb0eb2)) (q (w 0x14143b187570a9a 0x2ec018875a8067 0x10e4d78150806f 0x1e9a028c03102c1) (w 0xf0c4cd896301f6 0x1414028405586fa 0x1ee00b871680eb 0x122065c1e10971))) (q (q (w 0x8fa024c38106fe 0x11c424403b8076 0x34620680d0808f 0xef406f80d900c5) (w 0x18e28783c506fa 0x163c31a81df0109 0x22ac3f0860d06ce 0x118401586c7096e)) (q (w 0x3a2042c00b0daa 0x152c29f80dd8a12 0xcec36980850db6 0xfc19e87a7066a) (w 0x1b441818397072a 0x1024206840f01a2 0x42c17683c506fa 0x1a3c2c9800b00c6)))) (q (q (q (w 0xac09586c6807f 0x1afa031c03f0ce2 0x1f405a85c702a2 0xdf400589c70396) (w 0x18c368407d878a 0x9cc476407d80fa 0xdf403186d1069e 0x1f603e850f078a)) (q (w 0x121c304812b0da1 0xac363800b00fa 0xfe287803f0ce2 0x18cc03180990da1) (w 0xfe1e2803f0a96 0x101c20188ed1059 0x1b4436e83c506fa 0x1a3c2c9803f0166))) (q (q (w 0xac4ed86c6807f 0x263c3ec804880c7 0x1b1408380eb0226 0xac3638063038e) (w 0x1b5425b84cb0792 0xf2420f40498016 0x12602486db0aae 0x74362878b04e1)) (q (w 0x1b54024826f07ea 0x1b3c01586c70016 0x1e44000401d807e 0x1b1a00ec3c9003a) (w 0xfc367802b00d6 0x1b6a00ec01d0ce2 0x2cc3684049923a 0x1c8200ec01d00c7))))) (q (q (q (q (w 0x1b3c00e83eb0016 0x1b3c0178049007e 0x34a024c311007e 0x1b1c23f85270a22) (w 0xfac01f86cf0056 0x2cc36883c9003a 0x2c36a87ad0092 0x741f5803f0d9e)) (q (w 0x1242ab87ac8093 0x741f580b30da2 0x2c36a803f0d9e 0xfe1e3806c803b) (w 0x9fa024c01d0399 0x18d4265854d007e 0xac36386cf0266 0x7436680510dba))) (q (q (w 0xac36387990092 0x1b3448e83d0807f 0xfe01f86db003a 0x1b52024c8d900c5) (w 0xc0a01fc03f0016 0x143c1e380690126 0xa642ff878a80d3 0x1ae25b87e113ea)) (q (w 0x18341b3898f0c69 0x19c403487fd00d6 0x11941f5834307fe 0x143c1e386d5096e) (w 0xd6a035c02b0d8e 0x10041e6841d1202 0x1b6368839f07d6 0x15341a7894b0835)))) (q (q (q (w 0x12243e886dd065a 0x6642f7806d07f2 0x135426886350362 0xfac36486d706ce) (w 0xac36386d1078e 0xa8c029878a80db 0x18343f081a10532 0x1b1c28783c7096e)) (q (w 0x108c03640538056 0x1b441e3806b00a6 0x119401f83eb0166 0x1ae00586d5096e) (w 0xdcc1b680690ff9 0x1b1c1b38635083a 0x18a4309802b078e 0x1b5425b84650a86))) (q (q (w 0xa6c01586c680db 0x18e1f5806300da 0x1b1c15081e30581 0x1b5425b84650056) (w 0x14c0f1861680db 0xfac01583c70d8e 0x1b4436a84b708ca 0x2c031806b00da)) (q (w 0x12436d402b807e 0x7436680c70056 0x2c19280688057 0x1b340158930807f) (w 0x14072401d803a 0xf242aa8694800b 0x92c343801c8057 0x241a029c0170093))))))))) (q (q (q (q (q (q (q (q (w 0x8bc33e82990182 0x16443ca88fb13e6 0x59c3a988d3111a 0x741e388b70a16) (w 0xac2aa88d90496 0x64341405380a6 0xac029804a8033 0x12c28580ba8097)) (q (w 0x1f7a015c5090056 0x11741d5404b8016 0x2c125865080a7 0x214a029c05300c7) (w 0x117414240698a12 0xff43ac406b8496 0x1ac125801d08de 0x2ea029c05300c6))) (q (q (w 0x1ae01880638d0e 0x13d429487a7027d 0x12741648a0309e6 0x5c00e806b005e) (w 0x212a035c24b0056 0xd3c46c84250a12 0x1ae2aa806b078e 0x15541e4814d0945)) (q (w 0x1b618f806b0056 0x74169835d02a9 0x27c12581c3084a 0x1b413084410792) (w 0x14c0158555002e 0x53409e405380d6 0x155402983c31166 0xc0c46a40538056)))) (q (q (q (w 0x237c0ab8003000a 0x3f42548425066a 0x92c2938261090e 0x2c28783c7069e) (w 0x1ac01585550452 0x15541e388e4800b 0xc400b4005800a 0x92c00e402b800a)) (q (w 0x1d1c02480ba80db 0x3d402980050056 0x153419787ae800b 0xae08480690792) (w 0xddc29d88f70a69 0x1eac26e84248093 0x124083848701d2 0x2c2a683c90f5e))) (q (q (w 0x2c34380368093 0x1411480490286 0x1a9a024c02b003a 0xacc1864069819e) (w 0x19b203ec0e302f2 0x1d82042c22d04a2 0x24e005875b064e 0x2660c2891d0091)) (q (w 0x1064022c0450e8d 0xae04c801d0056 0x14441fa86090ff5 0x1d6204cc02b0e02) (w 0x1c0404c847f01b6 0x46442f402b8056 0x4444fc4099830a 0x26448e83828167))))) (q (q (q (q (w 0xae0158757030a 0xac04cc1090039 0x540ff40b590be 0x742a580b50f96) (w 0x11400e40158056 0x219a00ac0150056 0x5c411402b800a 0xa1c3ba80d6808b)) (q (w 0x66c35484210666 0x18205ac2b300de 0x21c01181830076 0xdcc4e283410106) (w 0x101413084a900ce 0x284c03782b3016a 0x144400a800b0d52 0x19fc0968661037a))) (q (q (w 0x1c5c0998641024e 0x1143ab854d002e 0x1c02011c3f510be 0x5c38b80230126) (w 0x424011c015003a 0x1c0412280228077 0x5c01d80450066 0x543b0800b0eb6)) (q (w 0x5e082801c802b 0x1d9c32181eb12e9 0x225c01a40238eda 0xce25b8467112a) (w 0x1e4a01ac00b0eb5 0x4dc108403b825a 0x236428d82ea808b 0x14c416585f10016)))) (q (q (q (w 0x1a1c00586b480c3 0x20e2fd82cb003a 0x21e12180050c15 0x265a05ac8d90be1) (w 0xf0c03086c10aa2 0x17c405a82eb05d2 0x91434b40618596 0x17ec4a9802f0092)) (q (w 0x2d62eb82cb00c2 0x1774305825d0105 0x11fc32d85a90a22 0x242416885f10aae) (w 0xb9a030c0b500c2 0x1842f8847f107a 0x18603082eb0596 0x23da041c4c909bd))) (q (q (w 0x152c174839701ba 0x175c2f889590d82 0xe6416583c506fa 0x36c34b40b58bf6) (w 0xb2c005861b0d0e 0x1a6a063c0b50bae 0x187c12582450642 0x31c00e80b500c2)) (q (w 0x186165800b0c36 0x186c234825d0039 0x11742d485dd0016 0x17c4168890900c2) (w 0x1842d48430816b 0x31e2f882d11212 0x17c423f85a90781 0x346030890905a2)))))) (q (q (q (q (q (w 0xdf428789b91081 0x72069c00b0352 0x424305857302ce 0x17ec17980b507ea) (w 0xb4448485a901a6 0x2c30d85f108fe 0x31c06880610596 0x18603085f108fe)) (q (w 0xe7c4cd83870c3d 0x2d6030868d0bae 0x184346802f0bf5 0x1a342eb832b016a) (w 0x42205ac5dd00c2 0x152c242881f0892 0x31e05a85dd0be2 0x182c21f80490c3d))) (q (q (w 0x17ec00582450c36 0x1a3434d80b5018e 0x10ea05ac5dd00c2 0x177405a80610d1a) (w 0x23c094866e816b 0x21c30f80b50be2 0x1841cd40878bba 0x3d2063c0b5059e)) (q (w 0x21e04380c7017e 0xba05fc2450641 0xf2430f80bf123a 0xca402580870bb6) (w 0x17c405a831d0646 0xb3c03083950bba 0x4dc30f402f816a 0x18404385db1336)))) (q (q (q (w 0x2d2017c02f0bf6 0x54c090404b8022 0x2d623380ca810f 0x7205fc4850039) (w 0x120c00e40c783f6 0x346240801c8197 0x72069c2450039 0x7c400e40d78406)) (q (w 0x3760f7801c81b7 0x7202fc05f0039 0x5c400e405d80ba 0x3a60a7801c81cb) (w 0x43200ec1970039 0x61424340eb830a 0x4160c2810681f7 0x10d2017c02f0731))) (q (q (w 0xb44017849d08fe 0xbe2ee85f100c2 0x1a1c04c81078a0a 0x182a084c00b0c36) (w 0x426083810907ea 0x184482812d022d 0x4242fd80f50bb6 0xbe017816d020e)) (q (w 0x6b2030c52913e1 0x1f3a063c0c701b6 0x155c20f41078a96 0xf1c0544109878e) (w 0x5a400f814a8153 0x1654302888b031a 0x144c02d82f30bca 0x2c38e401f9006))))) (q (q (q (q (w 0x43605c808c8217 0xca088c9791311 0x37c1f583bd05da 0xce1be850f021e) (w 0x35208bc2e51105 0x41405f40d585da 0x271403e41199376 0xcec0ac84130502)) (q (w 0xe541cb896305d2 0x143c00180e3021e 0x18cc4dd847f06fa 0x2e401740038a96) (w 0x442071c5790afe 0xd8c24d411186fa 0x12dc234808109aa 0x1c006804a8103))) (q (q (w 0x3c009802e8097 0xf5409d40098012 0x13cc06384350b52 0x12c3e787cb04b2) (w 0x3e068849d0a62 0x1c5400282430dfd 0xb601680ea8027 0x12e3bf86870e1d)) (q (w 0x22063c36b0011 0x22c40c880eb932e 0x102c004412b8786 0x3a421b4139809e) (w 0x1c400440e98956 0x1c006802e80e3 0x17c2f840078022 0x364017400d80ba)))) (q (q (q (w 0x3e403880888023 0x17c1b7800880bf 0x2202fc0d701f2 0x138427984c3066e) (w 0x14243db407189d2 0x36605f89ba8113 0x26bc0a881590221 0x3e61be83c50af2)) (q (w 0x1fda09dc505052d 0xb421a413f881e 0x12743e584f30b52 0x143c00580f8805b) (w 0xf1400180e281f3 0x11fc0164003800e 0x4ac3a5402d8a96 0x66c01685090eca))) (q (q (w 0x50e003854b0502 0x1d220a0c1410ecd 0x50c05f881f0756 0xd4428b41438a96) (w 0x3ec30e81050122 0x5161e2800b103e 0x15343b2813f0421 0x15e408081450293)) (q (w 0x1c15d8593127e 0x15340b980a08297 0x52c050c749078e 0xc043b2414b8a12) (w 0x4fc01e8044829f 0x1161e2850f0196 0x1140a7c509029d 0x2840038593127e))))))) (q (q (q (q (q (q (w 0x10409b81430296 0xb41c64045826e 0x11628580448143 0x19c24f895f0105) (w 0xdcc004406786ea 0x4b432f408386da 0x13cc453414381f2 0x12943b2853708fe)) (q (w 0x52e2a580a10a12 0x26dc023807d0e79 0xeec1dc84f509fa 0x2c20480e10836) (w 0x1c2a683c70a1e 0x1142858142808f 0x1f62a8812a808b 0x462021c043072d))) (q (q (w 0x222001c7150006 0x132c0018737125a 0x26ec23f80450a62 0xc07c865e8007) (w 0x6600c87048007 0x199400c86910229 0xc4108243028e 0x26ec23f804501b2)) (q (w 0x112c1f180a08007 0x3fc07c882101ce 0x3644dd847f0006 0x4fc4104003808a) (w 0x1c6437c81b70cee 0x2242f681fc8113 0x12cc287893f0ff2 0x1c92044c003008a)))) (q (q (q (w 0xe32050c71907c2 0x2842f6881d07c2 0x143c02280030112 0x6628480188007) (w 0xd2c1ab85250ae9 0x7d434880610012 0x201a030c007079e 0x184225808987c6)) (q (w 0x39c2a583c5005a 0x1143da806d0296 0x1c52030c003078a 0xf1425940a18142) (w 0x2403380b0822b 0x4a4345840d081e 0x4541f0881d08fe 0x15641e2800b010a))) (q (q (w 0xf1403080a1023a 0x1c2001c0450006 0x23a030c7cb093a 0x90c00c8067800e) (w 0x6603680e7005a 0x112c00c80890295 0x1ed4073806d005a 0x1c0018593008a)) (q (w 0x1c00185930276 0x6609f88568007 0x2624176885b134d 0xd94174831700ca) (w 0x117c38c82d307d6 0x1c7400c80718e36 0x143c00587190e46 0xdf44d7893f0b26))))) (q (q (q (q (w 0x24b200cc007078a 0x153c4f6881f085e 0x11449f80f90032 0x20dc42640198006) (w 0x4d431f4085934e 0xa2c50982af0372 0x4bc32f4089800e 0x224094867c811f)) (q (w 0x1ed4285854f011e 0x6412980450032 0xb7a00cc019023a 0x14143e44089808a) (w 0xcc34140a1827e 0x12dc49a80770a12 0x28404b823b078a 0x24fc2c9800b0486))) (q (q (w 0x1c07c85790202 0x10400180190112 0x64044806d0032 0x182001c0190276) (w 0x101c37240198a52 0x9fc09240618806 0xf1c20a87bb11ca 0x1414022800300da)) (q (w 0x19d4091865680ef 0x141e3869f0812 0xa2c07e40898486 0x1a7c20380090112) (w 0x47c2ad83c7069e 0x9fc42340898006 0x1eec08280470143 0x14141e38415033e)))) (q (q (q (w 0xc02280770112 0x2a401f80ea80ef 0xc03b8557078e 0xfe23f88208007) (w 0x284a03bc0070e79 0x1c1404089800e 0x2c600383328153 0x6e2075c00710f9)) (q (w 0x1c04640fd800e 0x1e003810c811b 0x12dc0b388770fcd 0x179c476410d88e2) (w 0x1e208ac37d12c6 0x1b43da411987d6 0x1b438c411f878a 0x47e022811e8247))) (q (q (w 0x1bfc08687110625 0x1c542a7828b0486 0x16c005874d026e 0x1d4c00588c1019a) (w 0x7840b18876824b 0x49425940b5816a 0xfb424d408f811e 0x105c27284d105aa)) (q (w 0x17d4307848f06be 0x23a092c3650b96 0x4ee1e2812b8a16 0x47209fc5df071d) (w 0x47c1e383c50276 0x4ee0368824823f 0x1c720a1c0cb0a4d 0x4520a3c00b026e)))))) (q (q (q (q (q (w 0x21d433b80e301be 0x143c09d8129026e 0x2e4038839481bf 0x21d42bc800700e3) (w 0xdf420a850f026e 0x47c0a380df0276 0x15e2003c50b00da 0x1c40940b9813e)) (q (w 0x35420b400780da 0x161c43485fd109a 0x1a1206ac3650b06 0x45417683eb010a) (w 0x143c00589890d32 0x30405c80ec810b 0x16c09480d5010a 0x37e285874c810b))) (q (q (w 0xee417684b7088d 0x16c0b3801b0182 0xd9406f81190fea 0x37c12187b481bf) (w 0x23c056800b026e 0x1a62042c085011f 0x1c743f6857900e2 0xdf4094813710ea)) (q (w 0x23c20a850f0016 0x149c2a781050452 0x2c287808501f6 0x6c060811480e3) (w 0x21609481670d12 0x21438682431025 0x2c3be805b0a1e 0x178403880f70172)))) (q (q (q (w 0x201420b407180e2 0x1a6417683eb109a 0xfec1b2850f1312 0x4ac05c805b01aa) (w 0xc0038071012e 0x4543404003823e 0x16cc49b829d0182 0x1c0c3b3829f11f2)) (q (w 0x50c069803d0f72 0x53c287800b0196 0xf40658300800f 0x1c3b640718a1e) (w 0xf408e400780e2 0x1c129850f0196 0x102003c11f0006 0x242003c0070006))) (q (q (w 0x59c30e801b055a 0x90c2a787030a4e 0x2c3b3837d0a1e 0x384108401b8172) (w 0x5140a4839480e3 0x1c0c03886990222 0x1db400d8719064e 0xdf4287800b0ece)) (q (w 0x184046401b8856 0xdf400d83970396 0x16c001811f0082 0xf4020401b800e) (w 0x143c00d80fb071a 0x2c0038003023e 0xaec28580128037 0x9fc023863080e3))))) (q (q (q (q (w 0x1c408287b50a9a 0xc003801b023a 0xe0018041023e 0x412003c06d0e49) (w 0xf143da401b8576 0x1414003806d01b2 0x1b438e40078006 0x24b407c40478016)) (q (w 0x11fc28285090ef2 0xc23f82530006 0x27e4144802c80e3 0x142c2ac881f0eaa) (w 0x156440f82530a0a 0x1e001800700e2 0x26ec16f40719042 0xc1e2807108fe))) (q (q (w 0x11400387b5000e 0xb1400f86108007 0x33c383400783d2 0x14e4333401f8016) (w 0x14e432140458cd6 0x1c6320864b0c8e 0x1e1a042c0690e05 0x1f54005850505ba)) (q (w 0x4bc022408d8006 0x1160058003002a 0x1c6403686870661 0x1d9c331812d011f) (w 0x2c0018015008a 0x114020808d008b 0xc00a87d4808b 0x246282866c811b)))) (q (q (q (w 0x95c1f5811b0ced 0x1dc07883a30b9e 0x13bc09880e90086 0x11dc06584eb09da) (w 0x1be438e80490286 0xc3dd800b00da 0x23402880130792 0x10e0228415033e)) (q (w 0x41402981bb0e0d 0xf243dd800b0086 0x67c04680510026 0x1c8a021c045082a) (w 0x67c021870d000a 0x10e2828045082a 0x1de30e86950299 0xf2432d80d301f6))) (q (q (w 0x1440cf87bb0026 0x141428884150016 0x4b4022808d0086 0xde19380368087) (w 0xd5402982430cad 0x1982029c0030122 0x195c005866700d2 0x20c212409181a6)) (q (w 0x18bc01e80fb0c3a 0x153408281330a22 0x24400586590792 0xc20a819f06aa) (w 0x10c02280530cb2 0x543b140438a0a 0x14e3c08718808b 0xc022800b00da)))))))) (q (q (q (q (q (q (w 0xa6407e80708123 0x1c1c00f830b026a 0xa2c2a783ef0486 0x10c00587670efe) (w 0x1c0a00fc003008a 0x11412186870a72 0x14c00f80910006 0x7e00180450016)) (q (w 0x1c8c03686870975 0x114005801f0efa 0x27ac383401f8006 0x2c3b3800b01a6) (w 0x14e4069808480a7 0x37400e405380a6 0x7a038c0cb0112 0x14e001804500a6))) (q (q (w 0xa42042c137003d 0x175401c84110b6a 0xd8c2be85910b92 0xd14311899507ee) (w 0x16c17984670746 0x1d9c3b4872f0073 0x1140f480510016 0x104404040918006)) (q (w 0x6bc0e485910c1a 0x8c1f583f70162 0x1cbc0f483a3068a 0x2c02d876708ce) (w 0x33c06487030d02 0x10c04280910182 0x7c0298003008a 0x7c042876c803f)))) (q (q (q (w 0x10540dd8140803f 0x8e1e4854d0016 0x14e11480050209 0x10c00180230089) (w 0x1c2011c01f0002 0x122c1bd8433001a 0x1ef434a84251452 0x50c07284eb09de)) (q (w 0x15fc2a684a30112 0x3622081010792 0x17841e4854d00ed 0x8c38685110c12) (w 0x4021800d00a6 0x1a437f400d803e 0x10540a0801301a6 0x7c00080430016))) (q (q (w 0xc0228051001a 0x18fc058867c8047 0x7b409380c107d6 0x1c9c3a780390746) (w 0x24ec044819b03d2 0x10540a086871236 0x4c2a680430016 0x343a9801f0002)) (q (w 0x8c001804500a2 0x2004003400d8a0a 0xe8c1f5841d06ba 0xc9c3b84007896e) (w 0x8e06788ea803f 0x7201cc06d0c71 0x17ac0af857704be 0x48c1f782691056))))) (q (q (q (q (w 0x13402b803901ae 0xbcc00680bf0046 0x1be200ec08d008e 0x7600e802380da) (w 0x1b438c81350c71 0xa6449081dc8073 0x1e94037815f0c56 0x9a4075882b0bd2)) (q (w 0x1c64392865907de 0x35c04682f300da 0x1b433b4043801a 0xbcc1f880390086) (w 0x8c052809f011a 0x7602380d3003a 0x8e2a585590e49 0x1c9428481070e35))) (q (q (w 0x3400e826500da 0x13ac3e58820803b 0x4009865b00da 0x3405f8023003a) (w 0xc1200ec50b0a0a 0x1bc02e84c306de 0x244c054805f0012 0xfac0cf80d7124e)) (q (w 0x141433186810c86 0x4b444781330752 0x3405f800305e6 0x1cfc0058767019e) (w 0x23449285b10bd2 0x17a439f8749003a 0x23400e89250b62 0x1f2c27985a88047)))) (q (q (q (w 0x1c1400c87ca8073 0x195c05480db0a12 0x7400680bf025a 0x6628280230e1e) (w 0x127400787bd0cb5 0x3405f80030092 0x3e00c84150082 0x196c27587cb0f5d)) (q (w 0x10400680bf0792 0x6400786ff082a 0x1d4046400f81a6 0x6cc387400f801e) (w 0x34007854b0a0a 0x3e069808d003a 0x1a1200cc0e70059 0x7638e86cb00ce))) (q (q (w 0x1be432b80670ce9 0x4bc094801d0d0e 0x8e282804a803b 0x3c006800b003a) (w 0x1ac383401d811a 0x3400587670e3a 0xf2400c813c8087 0x1a1c37c87031236)) (q (w 0x23400680030086 0x18540044019801e 0xf244cb804f0272 0x3c00c80228013) (w 0x6c00e800b011a 0x6e1218019801e 0x14fc00ec2930059 0x8e006849d0a96)))))) (q (w 0x208400d800f10ea 0x6c16f402d8036 0xfc32d402d805a 0x342a5801b0e32) (w 0x10401680190a22 0x1b805a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16913277052),(1,1761333),(2,139103321989175),(3,37388918661731032436516755643705073705),(4,1153054010859233439),(5,231),(6,1966133),(7,434216),(8,968361341193601156),(9,1139534415010627648),(10,16980295766),(11,125905154768936),(12,1490997),(13,14294712373),(14,76473450452697052357238825),(15,69521646852100526937923625),(16,126458065297510),(17,1139536610342641705),(18,116561118470208),(19,9076798002144061153427),(20,10469777460),(21,1139534415145738326),(23,9798992004),(24,16979255381),(25,4381532852986820092233335106363433),(26,14362132566),(27,626467181009191549071962595369),(28,9445872508951737442468),(29,10604478529),(30,1139545961226051800),(32,16912220213),(34,14362312790),(36,1139536065151549495),(40,8322211925),(42,9076829532289255514262),(44,1491011),(48,1031448024693006549),(49,954810955395948585),(50,7932964730244871258176),(57,125358553669732),(60,4169428084752600760400),(61,14362001472),(62,1139543211977138389),(63,712789),(65,123709689569425),(67,9335133490566223077428),(69,1013428127953821748),(71,1008862947822985280),(73,8855400972984204582953),(74,117108525670452),(76,426024),(77,977386678698819648),(78,131955623329879),(80,77380107905920325610111134),(83,4169428083101386858537),(87,262470492037476332793527459884),(89,9335137994715539218484),(90,34155991790795351010910216),(91,16913277029),(93,14227914836),(94,117107988668468),(98,1139528367697559616),(99,1085491219885859020),(102,131956831232041),(104,132506789388328),(121,138552828133500),(122,1581108),(125,1080992019110461481),(129,138552828133429),(132,132506252460247),(133,12885737536),(134,34155954870271861999345672),(135,122060220833927),(137,972894631594532916),(139,8449581681490282053765),(144,1153060607123234868),(146,566250463882560932856127993037261399146537),(159,31435465893739874455027720),(160,1139537160098857056),(186,120411020501140),(206,1824004582758588422),(207,16912449632),(243,89469365953408239785025574),(252,125359359688800),(259,1878034033922203674),(288,123159530217568),(346,125357211492416),(355,32039855016569794759639046),(364,4169428084752130695209),(365,1139543209761308724),(380,138553498271829),(403,508963387104223273),(423,139103322202327),(449,125350835830836),(479,116558836572190),(492,15302557821),(500,495453140528119846),(506,1499188),(547,34156213151733582917869606),(556,4169428086949677555753),(593,77380587588826834210062549),(690,1787965337157812228),(710,15033663553),(717,3547433),(720,1819512527466643500),(753,53332152926263),(758,1108018014853988545),(793,9445872508950864920789),(813,1153056760108163285),(835,56630687752233),(869,126454307012705),(953,4058752127205888016406),(968,139103322226904),(976,4169432591648816554025),(988,141304223498304),(992,51682885509175),(1013,138554572144725),(1015,609136020532996765649718132870),(1037,53330005245983),(1061,8892357587952733921380),(1082,12886179937),(1111,9445746394417134698655),(1118,8486511133005321789481),(1132,132506520920279),(1146,125356540403766),(1165,1139528367697477686),(1173,116560447184950),(1181,125358554144852),(1185,131956697890928),(1269,53332152950839),(1276,1139543212245549244),(1296,138550679609398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x11fc011865b0cc5 0x152c00c8511001e 0x243414023801a 0x4b401185090eca) (w 0x4dc093800d0a96 0x6c09b80410036 0x40c12180c48037 0x8e001801b0032)) (q (w 0x4b4006801d0cbd 0x8c007800d13f2 0x40c00d80191276 0xe285801b0006) (w 0x1c5a004c5570011 0x4c3aa400d8056 0x360068762801f 0x199a009c371018d))) (q (q (w 0x1d2200cc77f0282 0xc1fa401b801e 0x8e0018098803b 0xe2015c0bd022d) (w 0xc00b855101a2 0xb6041841c802f 0x1fba015c0030055 0x44a008c0330022)) (q (w 0x198c019c00306fa 0xfe1e28137025a 0x43c01780270075 0x143c01f808b00c2) (w 0x9e00183c50056 0x155c29384ef0225 0x4b433081370eae 0x8c049800308fe)))) (q (q (q (w 0x1d5a017c0270e02 0x9c01783c9026e 0x4bc0198658804f 0x143c46c85ed0e32) (w 0x1c5a017c027078a 0x9c017803b81ea 0xf14019402f8006 0xfe097864e8067)) (q (w 0xfc008812f0cd5 0x143c1be881b0066 0x59c1e2802b0016 0xaa40088680807f) (w 0xfc3b684b707d2 0xac287837d02ce 0x4600580cd078a 0x443b380330d95))) (q (q (w 0xaa41f440118016 0x1940b384b70cee 0x3d402a810b0e46 0xf14015850f0022) (w 0xbc001800b019a 0x1be2008c0270046 0x9c008802b81ea 0xc013803b0006)) (q (w 0x2540ba802c8023 0x4cc1f586670c8e 0x1a1c3b387c1025a 0xc14f85e30016) (w 0x9c1e488bc804f 0x44005829f0bc6 0x2438140278046 0x9c0938675026e))))) (q (q (q (q (w 0x1c0c1e480068013 0x243868467026e 0x10ac01180270e0e 0x1e008800b0716) (w 0x42004c0f50e39 0x2c00480230d0e 0x1c0158003000e 0x1c92003c01d0006)) (q (w 0xc07a813705b6 0x4600180f48013 0x2409b8007004a 0x4dc07a87228013) (w 0x112004c0090006 0x3d438a402580a2 0xfa2013c003000e 0xb61ed83df015e))) (q (q (w 0x4fc16380c30ee5 0x9dc0778206805f 0x15942db85a10b12 0xbc05580a3033a) (w 0xb4092807907da 0x43417882f703ca 0x16c2238129016a 0x12dc0b3871f06ca)) (q (w 0x3fc21580f50006 0x9c265800b019a 0x9e01385030006 0x2c01380110e39) (w 0x16401180030052 0x4dc01581370012 0xc1c140098006 0xa60018120804f)))) (q (q (q (w 0x22a015c00305b5 0xc043402d8006 0xe00180b2805f 0xe201dc00b0ecd) (w 0x11fc003854b0006 0x1c004874905f2 0x1d52001c0090eda 0xa00bc007002e)) (q (w 0x18c00b403991b2 0x1c07980150062 0x140c3438746802f 0x140c05d4031800e) (w 0x1c0118031007f 0x5e0018039002e 0x10241e387910fd5 0x1d4c00181270d12))) (q (q (w 0x1c8a001c007002e 0xe00b80030022 0xc3b080070139 0x23643864003802e) (w 0x5e00480030e06 0x1bfc00b891b1441 0xea001c003000e 0x240118003064e)) (q (w 0xc60088718802f 0x6200bc009002e 0xc0048327025a 0x20c45740198046) (w 0x110c303859b03ce 0x59c2a6834f078e 0x12dc23380a1000a 0x1438e83c70a9a)))))) (q (q (q (q (q (w 0x132c0048019033e 0x2c00b80230006 0x1c193803e8033 0xe600180190046) (w 0x6201dc0110e29 0x1c01c803b0a06 0xd4193807a8033 0x14401b800e806b)) (q (w 0x8c01a800b01e6 0x1c00180170032 0x3c3438020801f 0x1c011800b006a) (w 0x1be2001c0190006 0x3e0018011024e 0xf1c28187910e1d 0x19d420480070dfe))) (q (q (w 0x240018703001e 0x1bfc03f87008013 0x7400180070012 0xf62003c2b50007) (w 0xc4a140098006 0x5e0018026801f 0x90200cc01d0e05 0xc00b87650066)) (q (w 0x4400b87190b1a 0x5c0138756802f 0xc47a40178006 0x9e00e870e8043) (w 0x4dc391802b0e49 0x744f580208067 0x1c0198021802e 0x1c72003c0110066)))) (q (q (q (w 0x5c011813705b2 0x1c12019c00b000e 0xbc43a4035803a 0xcc01380030996) (w 0x8437c4027800e 0x8600e80270066 0x8c053801d0dfd 0xe7c01287150176)) (q (w 0x84003801707de 0x1c0108008800f 0xa42c640078022 0x23c003876f0a96) (w 0x5c00587670eda 0x11640114009800e 0x2400587670eca 0x1c00c8003000e))) (q (q (w 0x1d9428080070062 0x1c0fc8003000e 0x22bc34140078006 0xd3c1e3884b024e) (w 0x1c6c3ac87770aa2 0xd40018007000a 0x1c12004c0030ef2 0x1dc400e80230d0e)) (q (w 0x2600180090016 0x4b4332802d00e5 0x2400380110e36 0x8a004c0030eb2) (w 0xc00587710d0e 0x2600180350012 0xefa00bc0110e35 0x6620a819f00fa))))) (q (q (q (q (w 0x49c00c84090211 0x1401580070012 0x160038415033e 0x2403e801d1255) (w 0x140038415033e 0x1c20a819f002a 0xf2002c0090a02 0xf1c287801581f6)) (q (w 0x2dc001800b0ec2 0x1400380090046 0x42808008800b 0xc024891a8033) (w 0x18cc00984248043 0x2405b83c90aae 0x840004013800e 0x2400380130a02))) (q (q (w 0x1600e8005073e 0x261e4854d0945 0x640018005000e 0x16002800f000e) (w 0x141c37f80bb0f42 0x400a8022801f 0x143c00580050996 0x60018007078e)) (q (w 0x4e002801f0e09 0x2c01185010006 0x600e8001002b 0x43ac8501008a) (w 0x3ec29340018006 0x44005809b0a1e 0x132c20a819f0f72 0x40028023001a)))) (q (q (w 0x5a006c003000e 0x3400085010006 0xc00580128003 0x3600a819e8017) (w 0x1c00284cb0011 0x105400680098006 0x11b4007400d800e 0x1400680230016)) (q (w 0x67c004801a800b 0x4003841500a2 0x1415a4001800a 0x7400880030002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,Z2404,Z3787⟩,⟨(R Z400 u80 80),Z1536,Z2686,Z3972⟩,⟨Z702,(R Z1813 u100 100),(R u58 (R u57 Z2951 57) 58),Z4055⟩,⟨Z983,(R u121 Z2100 121),Z3434,Z4155⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1325 92),(R (R Z2485 u80 80) u110 110),Z3875⟩,⟨(R u12 Z462 12),(R u63 Z1562 63),Z2792,Z3992⟩,⟨Z776,(R u101 Z1892 101),(R u124 (R u92 Z3096 92) 124),Z4074⟩,⟨(R u85 Z1064 85),Z2188,Z3524,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u124 (R u92 Z1424 92) 124),(R (R Z2615 u49 49) u59 59),Z3908⟩,⟨Z512,(R u92 Z1643 92),Z2839,Z4014⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1957 u110 110),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4096⟩,⟨(R u85 Z1111 85),Z2222,Z3619,(R u85 Z1111 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1493 85),(R u36 Z2650 36),Z3951⟩,⟨Z557,Z1756,Z2907,Z4035⟩,⟨Z941,(R u36 Z2017 36),Z3318,Z4129⟩,⟨Z1189,Z2341,Z3715,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1230,Z2415,Z3816⟩,⟨(R Z404 u80 80),Z1541,(R u37 (R u21 Z2710 21) 37),Z3977⟩,⟨(R (R Z720 u80 80) u110 110),(R (R u36 Z1839 36) u44 44),(R u58 (R u57 Z2955 57) 58),Z4059⟩,⟨(R Z1013 u28 28),Z2112,Z3445,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1341,Z2537,Z3884⟩,⟨(R u12 Z473 12),(R u63 Z1572 63),Z2796,Z3998⟩,⟨(R u16 (R u12 Z784 12) 16),(R u101 Z1898 101),(R u121 Z3137 121),Z4082⟩,⟨(R u85 Z1069 85),(R (R Z2195 u44 44) u59 59),Z3570,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u124 (R u92 Z1435 92) 124),Z2626,Z3913⟩,⟨(R u12 Z519 12),(R u37 (R u1 Z1672 1) 37),(R Z2858 u127 127),Z4020⟩,⟨Z897,(R u101 Z1985 101),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4115⟩,⟨(R u21 Z1130 21),(R u124 Z2261 124),Z3652,(R u21 Z1130 21)⟩⟩,⟨⟨Z293,Z1504,(R u36 Z2657 36),Z3955⟩,⟨(R u16 (R u12 Z566 12) 16),(R Z1761 u100 100),Z2911,Z4040⟩,⟨Z946,Z2031,Z3323,Z4135⟩,⟨Z1200,Z2353,Z3722,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),(R Z2429 u127 127),Z3828⟩,⟨(R u65 Z440 65),Z1545,(R u101 (R u85 Z2746 85) 101),Z3983⟩,⟨Z764,(R (R u36 Z1843 36) u44 44),(R u124 (R u121 Z3029 121) 124),Z4065⟩,⟨(R u92 Z1020 92),Z2145,Z3508,(R u92 Z1020 92)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1366 u28 28) u59 59),Z2580,Z3897⟩,⟨Z491,Z1591,Z2803,Z4002⟩,⟨(R u16 Z793 16),(R u37 Z1910 37),Z3158,Z4086⟩,⟨(R u21 Z1080 21),Z2205,Z3578,(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1470 u25 25) u61 61),Z2641,Z3942⟩,⟨Z528,(R u101 (R u65 Z1704 65) 101),(R Z2880 u64 64),Z4025⟩,⟨Z924,(R u101 Z1995 101),Z3304,Z4119⟩,⟨(R u85 Z1159 85),(R u101 Z2316 101),Z3658,(R u85 Z1159 85)⟩⟩,⟨⟨Z335,Z1515,(R u36 Z2666 36),Z3963⟩,⟨Z645,(R u36 Z1771 36),(R u121 Z2938 121),Z4044⟩,⟨Z968,Z2051,Z3333,Z4141⟩,⟨Z1215,Z2389,Z3756,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1309 u25 25) u28 28),Z2466,Z3832⟩,⟨(R u65 Z449 65),Z1553,Z2768,Z3987⟩,⟨(R Z772 u80 80),(R u37 (R Z1888 u5 5) 37),(R u124 (R u92 Z3085 92) 124),Z4070⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2167 u122 122),Z3514,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u92 Z1370 92),(R Z2591 u122 122),Z3903⟩,⟨Z503,(R Z1604 u127 127),Z2813,Z4008⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),(R Z3206 u122 122),Z4090⟩,⟨(R u85 Z1106 85),Z2218,Z3614,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1482 85),Z2645,Z3946⟩,⟨Z551,(R u36 Z1726 36),Z2887,Z4029⟩,⟨Z930,(R u101 Z2000 101),(R u124 Z3308 124),Z4125⟩,⟨(R u85 Z1170 85),(R Z2325 u110 110),Z3668,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1529,(R u124 Z2678 124),Z3967⟩,⟨Z657,Z1785,(R u121 Z2942 121),Z4050⟩,⟨Z979,(R Z2058 u100 100),Z3341,Z4146⟩,⟨Z1220,(R u63 Z2398 63),Z3762,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1227,Z2409,Z3789⟩,⟨(R Z401 u80 80),Z1538,(R u124 Z2688 124),Z3973⟩,⟨Z705,(R Z1814 u100 100),(R u58 (R u57 Z2952 57) 58),Z4056⟩,⟨Z985,(R u121 Z2102 121),Z3436,Z4158⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1326 92),(R Z2486 u80 80),Z3880⟩,⟨(R u12 Z463 12),(R u63 Z1563 63),Z2793,Z3995⟩,⟨(R u16 (R u12 Z778 12) 16),(R u101 Z1894 101),(R u124 (R u92 Z3097 92) 124),Z4075⟩,⟨(R u85 Z1065 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3563,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u124 (R u92 Z1427 92) 124),(R (R Z2616 u49 49) u59 59),Z3909⟩,⟨(R u12 Z515 12),(R Z1656 u80 80),Z2842,Z4017⟩,⟨(R u85 (R u65 Z875 65) 85),Z1958,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4099⟩,⟨(R u85 Z1112 85),Z2250,Z3620,(R u85 Z1112 85)⟩⟩,⟨⟨Z284,Z1496,Z2651,Z3952⟩,⟨Z558,Z1757,Z2908,Z4036⟩,⟨Z943,(R u36 Z2023 36),Z3319,Z4131⟩,⟨Z1191,Z2342,Z3716,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),Z2417,Z3823⟩,⟨(R Z405 u80 80),Z1542,(R u101 (R u85 Z2736 85) 101),Z3979⟩,⟨(R (R Z721 u80 80) u110 110),(R (R u36 Z1840 36) u44 44),(R u58 (R u57 Z2956 57) 58),Z4060⟩,⟨(R Z1014 u28 28),Z2117,Z3488,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2541,Z3885⟩,⟨(R u12 Z474 12),Z1582,Z2797,Z3999⟩,⟨(R u16 Z787 16),(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),Z4083⟩,⟨(R u85 Z1073 85),(R (R Z2196 u41 41) u59 59),Z3572,(R u85 Z1073 85)⟩⟩,⟨⟨Z139,(R u124 (R u92 Z1438 92) 124),Z2630,Z3914⟩,⟨(R u12 Z520 12),(R u101 (R u65 Z1692 65) 101),Z2859,Z4021⟩,⟨Z898,(R u101 Z1986 101),(R u124 Z3301 124),Z4116⟩,⟨(R u85 Z1156 85),(R (R Z2271 u76 76) u100 100),Z3653,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1506,(R u36 Z2659 36),Z3957⟩,⟨(R u16 (R u12 Z576 12) 16),(R Z1762 u100 100),(R u121 Z2935 121),Z4041⟩,⟨Z956,Z2045,Z3325,Z4136⟩,⟨Z1201,Z2382,Z3724,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1280 121),(R Z2432 u127 127),Z3829⟩,⟨(R u65 Z443 65),Z1546,Z2753,Z3984⟩,⟨Z766,(R (R u36 Z1844 36) u44 44),(R u121 Z3039 121),Z4066⟩,⟨Z1021,Z2152,Z3509,Z1021⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1367 u25 25) u59 59),Z2586,Z3899⟩,⟨Z492,Z1596,Z2804,Z4003⟩,⟨(R u16 (R u12 Z794 12) 16),(R u37 Z1913 37),Z3186,Z4087⟩,⟨(R u21 Z1081 21),Z2211,Z3579,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1475 85),Z2642,Z3943⟩,⟨Z531,Z1712,(R Z2881 u64 64),Z4026⟩,⟨Z925,(R u101 Z1996 101),Z3305,Z4120⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3660,(R u85 Z1166 85)⟩⟩,⟨⟨Z344,Z1516,Z2674,Z3964⟩,⟨Z647,(R u36 Z1773 36),(R u121 Z2939 121),Z4045⟩,⟨Z969,Z2052,Z3335,Z4142⟩,⟨Z1216,(R u63 Z2390 63),Z3758,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1315 92),(R Z2482 u110 110),Z3854⟩,⟨(R u65 Z450 65),(R u63 Z1557 63),Z2778,Z3988⟩,⟨(R Z773 u80 80),(R u101 Z1889 101),(R u124 (R u92 Z3087 92) 124),Z4071⟩,⟨(R u85 Z1060 85),(R (R Z2168 u110 110) u122 122),Z3515,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1372 92),(R Z2592 u122 122),Z3904⟩,⟨Z504,Z1606,(R u63 Z2814 63),Z4009⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R (R Z3207 u110 110) u122 122),Z4091⟩,⟨(R u85 Z1107 85),Z2219,Z3616,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1487 85),Z2646,Z3947⟩,⟨Z554,(R u36 Z1727 36),Z2893,Z4030⟩,⟨Z931,Z2009,(R u124 Z3309 124),Z4126⟩,⟨(R u85 Z1171 85),Z2330,Z3670,(R u85 Z1171 85)⟩⟩,⟨⟨Z389,Z1530,Z2680,Z3968⟩,⟨(R Z669 u69 69),Z1808,(R u121 Z2943 121),Z4051⟩,⟨Z980,(R Z2060 u100 100),Z3417,Z4149⟩,⟨Z1221,(R u63 Z2399 63),Z3763,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1228,Z2412,Z3791⟩,⟨Z402,Z1539,(R u124 Z2691 124),Z3974⟩,⟨Z714,(R Z1815 u100 100),(R u58 (R u57 Z2953 57) 58),Z4057⟩,⟨Z989,(R u121 Z2106 121),Z3437,Z4159⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1328 92),(R (R Z2487 u80 80) u110 110),Z3881⟩,⟨(R u12 Z471 12),(R u63 Z1566 63),Z2794,Z3996⟩,⟨(R u16 (R u12 Z782 12) 16),(R u101 Z1895 101),(R u124 (R u92 Z3098 92) 124),Z4077⟩,⟨(R u85 Z1066 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3564,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u124 (R u92 Z1429 92) 124),(R (R Z2618 u49 49) u59 59),Z3910⟩,⟨(R u12 Z516 12),Z1659,Z2851,Z4018⟩,⟨Z883,(R u37 Z1971 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4100⟩,⟨Z1128,(R u124 Z2252 124),Z3632,Z1128⟩⟩,⟨⟨Z287,Z1500,(R u36 Z2653 36),Z3953⟩,⟨(R Z559 u76 76),Z1758,Z2909,Z4037⟩,⟨Z944,(R u36 Z2028 36),Z3321,Z4133⟩,⟨Z1195,Z2343,Z3719,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1271 121),Z2421,Z3826⟩,⟨(R u65 Z434 65),Z1543,(R u101 (R u85 Z2742 85) 101),Z3981⟩,⟨(R (R Z723 u80 80) u110 110),(R u36 Z1841 36),(R u124 (R u121 Z3027 121) 124),Z4061⟩,⟨(R Z1015 u28 28),(R u58 Z2134 58),Z3500,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2574,Z3886⟩,⟨(R u12 Z475 12),Z1585,Z2799,Z4000⟩,⟨(R u16 (R u12 Z789 12) 16),Z1905,(R u121 Z3150 121),Z4084⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2198,Z3575,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R u92 (R Z1441 u76 76) 92),Z2636,Z3916⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1698 65) 101),Z2866,Z4023⟩,⟨Z906,(R u101 Z1987 101),(R u124 Z3302 124),Z4117⟩,⟨(R u85 Z1157 85),Z2276,Z3654,(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1511,Z2660,Z3959⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1765,(R u121 Z2936 121),Z4042⟩,⟨Z959,Z2046,Z3327,Z4137⟩,⟨Z1202,(R u63 Z2385 63),Z3746,Z1202⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1282,Z2435,Z3830⟩,⟨(R u65 Z446 65),Z1547,Z2764,Z3985⟩,⟨Z768,(R u37 Z1878 37),(R u121 Z3040 121),Z4068⟩,⟨(R u92 Z1033 92),(R (R Z2164 u110 110) u122 122),Z3510,(R u92 Z1033 92)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1368 92),(R Z2588 u122 122),Z3900⟩,⟨Z495,(R Z1601 u127 127),Z2806,Z4004⟩,⟨(R u16 (R u12 Z795 12) 16),(R u101 Z1932 101),Z3199,Z4088⟩,⟨(R u85 Z1103 85),Z2214,Z3591,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1478 85),Z2643,Z3944⟩,⟨Z532,(R u36 Z1723 36),(R Z2884 u64 64),Z4027⟩,⟨Z927,(R u101 Z1997 101),Z3306,Z4122⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3665,(R u85 Z1167 85)⟩⟩,⟨⟨Z346,Z1517,(R u124 Z2675 124),Z3965⟩,⟨Z648,(R u36 Z1774 36),(R u121 Z2940 121),Z4046⟩,⟨Z971,Z2053,Z3337,Z4143⟩,⟨Z1217,(R u63 Z2392 63),Z3759,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 Z1316 92),(R (R Z2483 u80 80) u110 110),Z3861⟩,⟨Z455,Z1559,Z2790,Z3989⟩,⟨(R Z774 u80 80),(R u101 Z1890 101),(R u124 (R u92 Z3088 92) 124),Z4072⟩,⟨(R u85 Z1061 85),(R (R Z2169 u110 110) u122 122),Z3519,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1375 92),Z2594,Z3905⟩,⟨Z505,(R u16 Z1609 16),(R u63 Z2815 63),Z4010⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),(R (R Z3209 u110 110) u122 122),Z4092⟩,⟨(R u85 Z1108 85),Z2220,Z3617,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,(R u85 Z1488 85),Z2647,Z3948⟩,⟨Z555,Z1737,Z2897,Z4032⟩,⟨Z932,Z2011,(R Z3314 u127 127),Z4127⟩,⟨Z1180,Z2332,Z3680,Z1180⟩⟩,⟨⟨Z392,Z1532,(R u124 Z2682 124),Z3970⟩,⟨(R Z670 u69 69),Z1810,(R u121 Z2944 121),Z4052⟩,⟨Z981,(R u121 Z2093 121),Z3432,Z4150⟩,⟨Z1222,(R u63 Z2401 63),Z3764,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1229,Z2413,Z3792⟩,⟨(R Z403 u80 80),Z1540,(R Z2696 u100 100),Z3976⟩,⟨(R (R Z719 u80 80) u110 110),(R u36 Z1831 36),(R u58 (R u57 Z2954 57) 58),Z4058⟩,⟨(R Z1011 u28 28),(R u121 Z2109 121),Z3439,Z4163⟩⟩,⟨⟨(R u65 Z68 65),(R Z1339 u122 122),(R u121 Z2516 121),Z3883⟩,⟨(R u12 Z472 12),(R u63 Z1571 63),Z2795,Z3997⟩,⟨(R u16 (R u12 Z783 12) 16),(R u101 Z1896 101),(R u124 (R Z3099 u122 122) 124),Z4081⟩,⟨(R u85 Z1068 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3568,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u124 (R u92 Z1433 92) 124),(R Z2619 u59 59),Z3911⟩,⟨(R u12 Z518 12),(R u37 (R u1 Z1666 1) 37),(R Z2856 u127 127),Z4019⟩,⟨Z894,Z1983,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4114⟩,⟨Z1129,(R u124 Z2255 124),Z3635,Z1129⟩⟩,⟨⟨Z288,Z1501,Z2654,Z3954⟩,⟨(R Z562 u76 76),(R Z1760 u100 100),Z2910,Z4039⟩,⟨Z945,(R u36 Z2030 36),Z3322,Z4134⟩,⟨Z1199,Z2345,Z3721,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1274 121),Z2426,Z3827⟩,⟨(R u65 Z437 65),Z1544,(R u101 (R u85 Z2745 85) 101),Z3982⟩,⟨Z763,(R (R u36 Z1842 36) u44 44),(R u124 (R u121 Z3028 121) 124),Z4063⟩,⟨(R u92 Z1017 92),(R (R Z2139 u41 41) u44 44),Z3505,(R u92 Z1017 92)⟩⟩,⟨⟨Z88,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2579,Z3896⟩,⟨Z484,Z1587,Z2802,Z4001⟩,⟨(R u16 (R u12 Z790 12) 16),(R u37 Z1906 37),(R Z3155 u127 127),Z4085⟩,⟨Z1076,Z2201,Z3577,Z1076⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u21 Z1449 21),Z2639,Z3940⟩,⟨(R u12 Z522 12),(R u101 (R u65 Z1703 65) 101),Z2869,Z4024⟩,⟨Z922,(R u101 Z1988 101),(R u124 Z3303 124),Z4118⟩,⟨(R u85 Z1158 85),(R u37 Z2278 37),Z3656,(R u85 Z1158 85)⟩⟩,⟨⟨Z334,Z1513,(R u36 Z2663 36),Z3962⟩,⟨(R Z640 u5 5),(R u36 Z1770 36),(R u121 Z2937 121),Z4043⟩,⟨Z962,Z2047,Z3328,Z4139⟩,⟨Z1214,(R u63 Z2388 63),Z3752,Z1214⟩⟩⟩,⟨⟨⟨Z35,Z1288,(R (R Z2456 u44 44) u64 64),Z3831⟩,⟨(R u65 Z447 65),Z1550,Z2767,Z3986⟩,⟨(R Z771 u80 80),(R u37 Z1882 37),(R u121 Z3041 121),Z4069⟩,⟨Z1038,(R (R Z2166 u110 110) u122 122),Z3512,Z1038⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1369 92),(R Z2589 u122 122),Z3901⟩,⟨Z502,(R Z1602 u127 127),(R u63 Z2811 63),Z4007⟩,⟨(R u16 (R u12 Z796 12) 16),(R u101 Z1934 101),(R (R Z3205 u110 110) u122 122),Z4089⟩,⟨(R u85 Z1104 85),Z2217,Z3603,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1481 85),Z2644,Z3945⟩,⟨Z550,(R u36 Z1724 36),(R Z2885 u64 64),Z4028⟩,⟨Z929,(R u101 Z1998 101),(R u124 Z3307 124),Z4124⟩,⟨(R u85 Z1168 85),(R u101 Z2322 101),Z3666,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1526,Z2677,Z3966⟩,⟨Z651,(R u36 Z1775 36),(R u121 Z2941 121),Z4048⟩,⟨Z972,Z2057,Z3339,Z4144⟩,⟨Z1218,(R u63 Z2394 63),Z3760,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1317 92),(R (R Z2484 u80 80) u110 110),Z3868⟩,⟨Z459,(R u63 Z1560 63),Z2791,Z3991⟩,⟨(R Z775 u80 80),(R u101 Z1891 101),(R u124 Z3095 124),Z4073⟩,⟨(R u85 Z1062 85),Z2170,Z3521,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1393,Z2613,Z3907⟩,⟨(R Z506 u76 76),(R (R Z1628 u28 28) u64 64),Z2838,Z4013⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1941 101),(R (R Z3210 u110 110) u122 122),Z4095⟩,⟨(R u85 Z1109 85),Z2221,Z3618,(R u85 Z1109 85)⟩⟩,⟨⟨Z179,(R u85 Z1490 85),Z2648,Z3950⟩,⟨Z556,Z1755,Z2906,Z4034⟩,⟨Z936,(R u36 Z2016 36),Z3317,Z4128⟩,⟨Z1182,Z2340,Z3708,Z1182⟩⟩,⟨⟨Z395,Z1533,(R u124 Z2684 124),Z3971⟩,⟨Z671,Z1811,(R (R u121 Z2945 121) u122 122),Z4054⟩,⟨Z982,(R u121 Z2096 121),Z3433,Z4152⟩,⟨Z1223,(R u63 Z2402 63),Z3784,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
