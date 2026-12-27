import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1970120 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 127007486189767) (lf 2056437)) (node (node (lf 25840603766799) (lf 15033262176) (lf 25840603766799) (lf 25840603766799)) (lf 91277957943850287122137102) (lf 1071971074416623758) (lf 3187075)) (node (lf 87421443301511) (lf 9076653869361651826838) (lf 119311307448473) (lf 3391829)) (node (lf 121508719730837) (lf 106115691372719) (lf 6778560549) (lf 126454038577176))) (node (node (node (lf 11074084997) (lf 12885450816) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 12101424440460528091144) (lf 16980549845)) (node (lf 12013707411) (lf 12953460911) (lf 15101206673) (lf 3522841)) (node (lf 1261025489527685140) (lf 8254890043) (lf 1810525) (lf 3375457)) (node (lf 855771900802154638) (lf 4362592289) (lf 843877) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 101716168335497) (lf 745539) (lf 2072827)) (node (lf 99516071190675) (lf 12148170899) (lf 1531274456545771540) (lf 3391797)) (node (lf 7969714099905612644488) (lf 33538661785629) (lf 139103322218653) (lf 3416479)) (node (lf 53330676293657) (lf 869298094524989600) (lf 15906676941) (lf 12080021539))) (node (node (node (lf 110511187370117) (lf 13422649416) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 14832771277) (lf 1139548161054572732)) (node (lf 7822230218758660702340) (lf 9002839869819446395028) (lf 1540278906820018198) (lf 3178821)) (node (lf 120409073901723) (lf 139100905971885) (lf 6510338141) (lf 126453501706256)) (node (lf 123708011454609) (lf 112713432342661) (lf 16040714415) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 127007083520135) (lf 2056439)) (node (node (lf 113810124955783) (lf 15301697636) (lf 113810124955783) (lf 113810124955783)) (lf 12819226791) (lf 123709085573321) (lf 3326211)) (node (lf 118209782161559) (lf 106115288719529) (lf 977398781112287384) (lf 3539285)) (node (lf 8117414157133615939724) (lf 12953575599) (lf 1099008066820260004) (lf 10469269532))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 119311039013063) (lf 16443416757)) (node (lf 14161207443) (lf 106114751766673) (lf 5704933395) (lf 3522845)) (node (lf 101715094462613) (lf 12685107355) (lf 105181121531399715726917660) (lf 3359079)) (node (lf 35736342749213) (lf 106115691421857) (lf 6912811049) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 828759099802173604) (lf 1794253) (lf 2056379)) (node (lf 117110136283283) (lf 837769598330101906) (lf 119311307530389) (lf 3359031)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 139103053652125) (lf 85771570872336)) (node (lf 123705863954585) (lf 680003) (lf 15906480301) (lf 1597475))) (node (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 11879686285) (lf 13758931085) (lf 16577847487)) (node (lf 30238247673875) (lf 1396149973036711974) (lf 1108004270019068054) (lf 3375433)) (node (lf 981886983952629915) (lf 9298023808194401697964) (lf 123709890961569) (lf 10200834072)) (node (lf 319523) (lf 125908377247941) (lf 15906513073) (lf 117659019165736)))) (node (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (lf 1026919682631049348) (lf 8486466157489772093634) (lf 2056419)) (node (node (lf 9346855575561) (lf 15772467302) (lf 9346855575561) (lf 9346855575561)) (lf 16040583343) (lf 14027448465) (lf 3547567)) (node (lf 118209782145159) (lf 106115288703129) (lf 6376104027) (lf 3490135)) (node (lf 52231030448159) (lf 12819325087) (lf 1892455) (lf 105563585773596))) (node (node (node (lf 4764803079) (lf 12885778496) (lf 4764803079) (lf 4764803079)) (lf 1035927981531652230) (lf 972891882211819716) (lf 2023607)) (node (lf 1220629) (lf 12953460881) (lf 14698586323) (lf 3211559)) (node (lf 119307817394327) (lf 12550824091) (lf 139103053766869) (lf 3391859)) (node (lf 53328528793625) (lf 106115557171377) (lf 876643) (lf 109961766567966))) (node (node (node (lf 40134926082057) (lf 1925187) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802157192) (lf 1925327) (lf 8389615677)) (node (lf 117108257235077) (lf 1387137825643986964) (lf 8117540287063797563540) (lf 3178813)) (node (lf 10404369013426501156891) (lf 139100906021021) (lf 9298154428528259072156) (lf 98965710602256)) (node (lf 106113677893785) (lf 1728707) (lf 1958119) (lf 15033172003))) (node (node (node (lf 7379454313395251101828) (lf 138552693194836) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 8707854109071898083468) (lf 16779165886)) (node (lf 47830433718279) (lf 101717107957927) (lf 123709622509781) (lf 3195211)) (node (lf 51129237069845) (lf 9298023808193998979228) (lf 1013430876934635680) (lf 105563317338136)) (node (lf 55528894308389) (lf 8412634141899923931268) (lf 130857723101360) (lf 11275165736)))) (node (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 56628540137479) (lf 8486466157489704943750) (lf 1859763)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 123709085556881) (lf 3375385)) (node (lf 7896026205551489900678) (lf 833265998702641304) (lf 14832853147) (lf 3211615)) (node (lf 88521357615247) (lf 12819226783) (lf 1108016365720846534) (lf 116558702215196))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 972891882211819656) (lf 2056315)) (node (lf 46731190542357) (lf 3959873587) (lf 14698569875) (lf 3309867)) (node (lf 119309428007061) (lf 33539064504349) (lf 139103322218709) (lf 3187075)) (node (lf 53328528777241) (lf 869299194305118384) (lf 1925347) (lf 125354929586206))) (node (node (node (lf 110511187370119) (lf 117661166649416) (lf 110511187370119) (lf 110511187370119)) (lf 1532077) (lf 1679437) (lf 139105067180221)) (node (lf 117110136348821) (lf 103915996881045) (lf 9003002018649834291348) (lf 3350935)) (node (lf 120407194837147) (lf 106115557073053) (lf 52232909938719) (lf 109960827043856)) (node (lf 123708011454621) (lf 55531042021381) (lf 1958063) (lf 16912449571))) (node (node (node (lf 112710479093893) (lf 15772336214) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 14027448463) (lf 1024065)) (node (lf 47832446984199) (lf 7010591510958326464662) (lf 123709622509721) (lf 3457357)) (node (lf 103914654638235) (lf 11732417495893935505438) (lf 1013430876934635680) (lf 116558433779736)) (node (lf 95119098552453) (lf 56630687948871) (lf 1007667) (lf 105565196386356))))) (node (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 113812943986823) (lf 2007267)) (node (node (lf 87420906365063) (lf 15772418144) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 1712209) (lf 3195139)) (node (lf 118208171548823) (lf 9076653868811560468630) (lf 123709622395033) (lf 3424597)) (node (lf 6936696433977169445004) (lf 106115691372703) (lf 13134568224772871192612) (lf 15771828248))) (node (node (node (lf 13221568645) (lf 13087801408) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 114912455614661) (lf 16980549813)) (node (lf 14161191059) (lf 11879702673) (lf 8265082710607389065360) (lf 3195163)) (node (lf 1261021641035644936) (lf 4228341787) (lf 68725718605909) (lf 3408225)) (node (lf 1318945) (lf 11806208975238779502624) (lf 6913040425) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 97318121808009) (lf 12175328519692063703106) (lf 16980599003)) (node (lf 117108257235091) (lf 12550856883) (lf 1531270608053633044) (lf 3424565)) (node (lf 7969822190145161576596) (lf 68723570810909) (lf 139103053717709) (lf 3441021)) (node (lf 106113677910173) (lf 1597507) (lf 15906676909) (lf 12214255651))) (node (node (node (lf 110512261111941) (lf 15772221512) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 15906513101) (lf 1139548160517701820)) (node (lf 7822230220957683957892) (lf 9002857884217955877012) (lf 1540282755446259734) (lf 3227973)) (node (lf 120409073868947) (lf 139100905971869) (lf 6510338081) (lf 138548129792016)) (node (lf 7084274890716363292816) (lf 125908377215173) (lf 16040960209) (lf 13087604776)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 810742502202318980) (lf 127008023109831) (lf 2023651)) (node (node (lf 783713206245908614) (lf 15772450916) (lf 783713206245908614) (lf 783713206245908614)) (lf 11745419407) (lf 14027448521) (lf 3350935)) (node (lf 118209782145171) (lf 106115288719513) (lf 1008925627905540248) (lf 3359063)) (node (lf 8117414155484147122316) (lf 12953575583) (lf 1062975421309026468) (lf 92369446043676))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 119310502125705) (lf 1135041811574325428)) (node (lf 12013756563) (lf 12953460909) (lf 6107619411) (lf 3490079)) (node (lf 119307280507029) (lf 16845873339) (lf 123709890978005) (lf 3285391)) (node (lf 53328528793629) (lf 106115691389105) (lf 827465) (lf 100066161770526))) (node (node (node (lf 13745036271623) (lf 15435874371) (lf 13745036271623) (lf 13745036271623)) (lf 792726454291169416) (lf 1925325) (lf 16846119099)) (node (lf 99516339658901) (lf 1482805) (lf 134705007239381) (lf 3408183)) (node (lf 1269787) (lf 139101174472891) (lf 8265136760400524181660) (lf 86871082516496)) (node (lf 106113677910161) (lf 811075) (lf 139104127590573) (lf 13422362659))) (node (node (node (lf 110512261243017) (lf 125358553464916) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 15906611405) (lf 16779231470)) (node (lf 47830433718291) (lf 1396149973036711958) (lf 9076770979996205891734) (lf 3408201)) (node (lf 981886983818403986) (lf 9298023808194401697948) (lf 123709890896033) (lf 92369177608216)) (node (lf 417827) (lf 125907840311429) (lf 15973843152) (lf 123156577386536)))) (node (node (node (node (lf 1409359877) (lf 109963377180726) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 7896134315035445444742) (lf 2056403)) (node (node (lf 97317584773257) (lf 138553901154406) (lf 97317584773257) (lf 97317584773257)) (lf 16040452239) (lf 123709085556937) (lf 3383707)) (node (lf 6715326495144419672198) (lf 101716973658265) (lf 6376087635) (lf 3539287)) (node (lf 86440483642843358226989070) (lf 105015642808479) (lf 6913024071) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 15772155968) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 7969930299079227113608) (lf 16577781975)) (node (lf 29138736029715) (lf 7084346957107568115856) (lf 14295916691) (lf 3309863)) (node (lf 88520954912905) (lf 16845856923) (lf 121510733455517) (lf 3252619)) (node (lf 53328528793617) (lf 106115557171361) (lf 1007723) (lf 116558836432926))) (node (node (node (lf 79791760605864921497911300) (lf 16912449603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876591) (lf 1794243) (lf 8389500989)) (node (lf 117110136316053) (lf 1387141674136010772) (lf 9003002018649834406036) (lf 3326269)) (node (lf 10404369013426501148690) (lf 106115557138605) (lf 9298167940976408625308) (lf 105562780467216)) (node (lf 123705863938201) (lf 1859779) (lf 16040911055) (lf 15301640227))) (node (node (node (lf 24740957921293) (lf 123159664394326) (lf 24740957921293) (lf 24740957921293)) (lf 15906349229) (lf 6375989319) (lf 16510730430)) (node (lf 47832447000599) (lf 105015777091751) (lf 119311441764553) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 123709823844512) (lf 10201096216)) (node (lf 55528894341157) (lf 8412670172895966150788) (lf 15973613744) (lf 15771959336)))) (node (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 1646665) (lf 1728691)) (node (lf 82814444134824463330082835) (lf 106114751783081) (lf 15101206729) (lf 3408153)) (node (lf 7896026205551422750854) (lf 864792845495894168) (lf 14698569883) (lf 3277151)) (node (lf 105014166282395) (lf 7084410014100092207262) (lf 1108016365720846502) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 101716168335525) (lf 972891882211803272) (lf 8389615707)) (node (lf 46730922074117) (lf 3691405331) (lf 8043744303020015894674) (lf 3326251)) (node (lf 119307817394313) (lf 68723570860085) (lf 123709890928797) (lf 3219847)) (node (lf 53328528777233) (lf 869299194305118368) (lf 2056427) (lf 126454441230366))) (node (node (node (lf 110512261111943) (lf 123158724870216) (lf 110512261111943) (lf 110512261111943)) (lf 1925293) (lf 6241755205) (lf 139104127525053)) (node (lf 117110136283269) (lf 6936804533563976614036) (lf 1761367) (lf 3375425)) (node (lf 120407060603027) (lf 139101174472877) (lf 52232641437727) (lf 116557896908816)) (node (lf 106113677861009) (lf 97926681079912863791333380) (lf 16040714415) (lf 98967321215016))) (node (node (node (lf 918820095555379332) (lf 138552827412566) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243495) (lf 16040714439) (lf 794689)) (node (lf 87421443301523) (lf 9076653869361651925158) (lf 119311441666201) (lf 3539277)) (node (lf 121506572230805) (lf 106115691405495) (lf 15504023779) (lf 117657945423896)) (node (lf 125905692598437) (lf 56630687883271) (lf 679987) (lf 12080144436))))) (node (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 127008023060679) (lf 2007251)) (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 53331750363153) (lf 3227907)) (node (lf 100615582834823) (lf 106115288719541) (lf 1008925627905638600) (lf 3473749)) (node (lf 8117288054694580748428) (lf 12953575607) (lf 130307497435301) (lf 138548666662936))) (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 119310502125765) (lf 16443547861)) (node (lf 10403111059) (lf 106114751766697) (lf 5839167571) (lf 3326235)) (node (lf 1261025489527685128) (lf 12819341499) (lf 53332555767837) (lf 3514795)) (node (lf 18144022470681) (lf 106115691421881) (lf 843849) (lf 10603487262))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 101716168319113) (lf 1695949) (lf 16980598971)) (node (lf 99516339626131) (lf 12282388627) (lf 12544200348022960848916) (lf 3506485)) (node (lf 7969822186296669536392) (lf 95509714830349899919622172) (lf 121510330736797) (lf 3383707)) (node (lf 123705863954589) (lf 565315) (lf 16980484301) (lf 12885426211))) (node (node (node (lf 92919001391241) (lf 138551887888456) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 14832738501) (lf 1139544861982818492)) (node (lf 7822230220957885309060) (lf 9002857885867424645268) (lf 1108004270019068102) (lf 3260741)) (node (lf 837756402579759250) (lf 139100905906333) (lf 12986944728738600452128) (lf 85772107743256)) (node (lf 8264866511433774596240) (lf 117111478853765) (lf 16040960177) (lf 109962437656616)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 1026915284316102788) (lf 118211393151111) (lf 2023635)) (node (node (lf 927837190414786694) (lf 138553766936676) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 15101206735) (lf 3416479)) (node (lf 100615985488007) (lf 101717107875993) (lf 1008925627771322520) (lf 3408215)) (node (lf 8117414157133615890572) (lf 105015911309471) (lf 1099004218327990436) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (lf 819750800968704134) (lf 119311039013061) (lf 2023655)) (node (lf 14161240211) (lf 12953460905) (lf 5839151123) (lf 3522847)) (node (lf 88520954929289) (lf 12819325107) (lf 139103322218715) (lf 3482023)) (node (lf 18144022437905) (lf 106115691389089) (lf 827433) (lf 105563719991326))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 828755251310133384) (lf 1695939) (lf 2072701)) (node (lf 117108525703317) (lf 1387141674136125476) (lf 121510599237781) (lf 3506487)) (node (lf 32437673631771) (lf 103916399665309) (lf 9298167940976811344028) (lf 9663963152)) (node (lf 123705863954577) (lf 1614019) (lf 9298226494919463764140) (lf 14227767331))) (node (node (node (lf 6198790635083801870468) (lf 126458065109076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 14832738445) (lf 137455464202430)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 1108004270018969750) (lf 3457353)) (node (lf 981886983952621714) (lf 9298023808194401632412) (lf 123709622460577) (lf 98966247473176)) (node (lf 811043) (lf 125908377182341) (lf 15973843120) (lf 125355600674856)))) (node (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 8486430125394151096454) (lf 2056371)) (node (node (lf 7674638256168252850316) (lf 16912449643) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 14027432137) (lf 3326217)) (node (lf 7895918115861830975622) (lf 106115288604825) (lf 14832853203) (lf 3178845)) (node (lf 86441664369572614550798358) (lf 12819292335) (lf 6912794663) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 138551351017536) (lf 9597689991) (lf 9597689991)) (lf 2751782949) (lf 936859236700815496) (lf 16577781943)) (node (lf 46730922074131) (lf 1466419) (lf 14698602707) (lf 3195179)) (node (lf 101715631349909) (lf 9224227824150620029082) (lf 139103053766813) (lf 3449251)) (node (lf 18143888220177) (lf 106115557105825) (lf 1941739) (lf 117658348077086))) (node (node (node (lf 110510650499207) (lf 16913031292) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 1925339) (lf 8389369917)) (node (lf 99516339626117) (lf 103916265447589) (lf 9002984002601856041108) (lf 3277119)) (node (lf 87421711769747) (lf 106115557138589) (lf 53332690001999) (lf 9664225296)) (node (lf 106113677893777) (lf 1613893) (lf 16040911023) (lf 15435874339))) (node (node (node (lf 42333143965709) (lf 125358687682646) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 14027448519) (lf 137455464202430)) (node (lf 47832446984211) (lf 101717107859607) (lf 119311441764505) (lf 3293515)) (node (lf 85837127663780156267462668) (lf 35738356211743) (lf 123709823778976) (lf 13087473688)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 15839396016) (lf 138549740404776)))) (node (node (node (node (lf 9463472261) (lf 126456051843126) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 40136939708425) (lf 9224480056518695862450)) (node (lf 10134659219) (lf 11879702697) (lf 123709085524113) (lf 3473689)) (node (lf 1253401) (lf 1531963) (lf 16846119067) (lf 3318163)) (node (lf 7010483411371519295630) (lf 1581121) (lf 1108012517094375590) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 92919941079177) (lf 745549) (lf 8389615675)) (node (lf 46732801155093) (lf 12282405043) (lf 1744981) (lf 3359023)) (node (lf 119309428072601) (lf 35738221977629) (lf 139103322218701) (lf 3342715)) (node (lf 35736342700049) (lf 869299194305052832) (lf 1941613) (lf 138549069316126))) (node (node (node (lf 110510650499205) (lf 125357748158536) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 100344827939109294114897932) (lf 1139548161054703836)) (node (lf 6641530511650192507012) (lf 9002857885867424759972) (lf 1540282755446358086) (lf 3440961)) (node (lf 120409073885339) (lf 139101174472861) (lf 12913153249393756454942) (lf 117657408552976)) (node (lf 123705863905425) (lf 117111747322053) (lf 16040911055) (lf 100066832859176))) (node (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154436111) (lf 13893165199) (lf 211114554818624)) (node (lf 100615582834835) (lf 9076653869361651925142) (lf 123709622493385) (lf 3260753)) (node (lf 121508719730843) (lf 106115691405471) (lf 1053968771944571074) (lf 123155503644696)) (node (lf 99517145063557) (lf 98531217785703672605851654) (lf 1666398938913718322) (lf 13087703092))))) (node (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 118210990497927) (lf 2007219)) (node (node (lf 96217938911367) (lf 126459138850916) (lf 96217938911367) (lf 96217938911367)) (lf 16040468655) (lf 12396644407632502259728) (lf 3293443)) (node (lf 118207768879239) (lf 101717107974297) (lf 1008925627905638552) (lf 3490133)) (node (lf 8117414157133615939732) (lf 106115691307167) (lf 1099008066820260036) (lf 86871887822876))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 110514274869385) (lf 16443547829)) (node (lf 12013723795) (lf 11879686313) (lf 6107603027) (lf 3490077)) (node (lf 1261025489527668744) (lf 12685107379) (lf 68725718556701) (lf 3391845)) (node (lf 18144022470673) (lf 106115691421873) (lf 843817) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6789194545579406164104) (lf 1679555) (lf 2056411)) (node (lf 117108525670547) (lf 12550824083) (lf 1531274456545656852) (lf 3522869)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 139103053717661) (lf 3211649)) (node (lf 106113677910169) (lf 581699) (lf 16980484269) (lf 548899))) (node (node (node (lf 110511187435657) (lf 117661971955796) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 15906480325) (lf 16846282943)) (node (lf 1237015) (lf 1499191) (lf 972895731106496662) (lf 3293511)) (node (lf 981871590655615122) (lf 7084401006900703232156) (lf 123709890961617) (lf 86871619387416)) (node (lf 303139) (lf 125907571875973) (lf 16040730801) (lf 116559507521576)))) (node (node (node (node (lf 106662426886276) (lf 12214362166) (lf 106662426886276) (lf 106662426886276)) (lf 1026919682362613892) (lf 127008023044231) (lf 2023603)) (node (node (lf 927837191354318991) (lf 15435915366) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226767) (lf 123709085573265) (lf 3514795)) (node (lf 118208171532423) (lf 106115288703145) (lf 1794139) (lf 3473751)) (node (lf 1302559) (lf 12819325111) (lf 1099008066820014244) (lf 100066027552796))) (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 1035923583082487942) (lf 114912455598217) (lf 2023639)) (node (lf 7748434236364146507923) (lf 11879653521) (lf 14430150867) (lf 3309861)) (node (lf 101715631349911) (lf 12819325083) (lf 123709890977949) (lf 3359091)) (node (lf 35736342749209) (lf 106115691323553) (lf 598057) (lf 10603749406))) (node (node (node (lf 40133852274697) (lf 876611) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802173576) (lf 1794255) (lf 8389615709)) (node (lf 99516071190661) (lf 1387141674136125460) (lf 9003002018649834406084) (lf 3522871)) (node (lf 50029859676187) (lf 139100906021045) (lf 9298167940976811278492) (lf 92368640737296)) (node (lf 123708011454623) (lf 1630403) (lf 1957999) (lf 14362001443))) (node (node (node (lf 7379382255801213173892) (lf 15772319828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185293) (lf 15906480269) (lf 16779231422)) (node (lf 47830836387863) (lf 1396149973036613654) (lf 1108003719927611542) (lf 3162443)) (node (lf 1286173) (lf 9298010295745849426076) (lf 123709823844560) (lf 100065759117336)) (node (lf 1351717) (lf 7822338331541218279556) (lf 130857723101360) (lf 126455112319016)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 8486466154191170060422) (lf 1859795)) (node (node (lf 7674638256168252850312) (lf 16913358972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 15101206733) (lf 3490067)) (node (lf 7896026205551489900690) (lf 864792845495992472) (lf 16846135515) (lf 3277149)) (node (lf 88521357615255) (lf 12819292319) (lf 13208364209366475784230) (lf 109961632350236))) (node (node (node (lf 10134560903) (lf 13422362691) (lf 10134560903) (lf 10134560903)) (lf 2751782921) (lf 972888033719779464) (lf 16577650871)) (node (lf 29139004497941) (lf 3691421747) (lf 14430134419) (lf 3260715)) (node (lf 119307817394325) (lf 1548349) (lf 123709890928845) (lf 3162491)) (node (lf 35736342732825) (lf 106115288670369) (lf 1958123) (lf 123155906297886))) (node (node (node (lf 92919001325703) (lf 116561655005256) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 1053962173398220994) (lf 14020088513050138345532)) (node (lf 117108525670533) (lf 101716973625493) (lf 9003002017000365523092) (lf 3326271)) (node (lf 102815008792731) (lf 139101174472885) (lf 53332690001951) (lf 13087408144)) (node (lf 123705863938193) (lf 55531042054213) (lf 1958095) (lf 1925155))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488437388) (lf 16040730831) (lf 1024097)) (node (lf 47832447049751) (lf 135802102669479) (lf 123709622509769) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 34638307647519) (lf 123709555343520) (lf 109961363914776)) (node (lf 99517413531813) (lf 47834058006599) (lf 1007699) (lf 100067638165556)))) (node (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 4899528713) (lf 16980549861)) (node (lf 10403094675) (lf 106114751783057) (lf 14027399313) (lf 3490073)) (node (lf 10330320810210796666888) (lf 4228358203) (lf 1126020867820241050) (lf 3342687)) (node (lf 855771900802187414) (lf 4362592317) (lf 1108016365720617126) (lf 125354795368476))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 101716705222823) (lf 745551) (lf 13946297033705294348346)) (node (lf 46732801187861) (lf 12550840499) (lf 1531274456545771588) (lf 3375413)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 123709890863261) (lf 3391869)) (node (lf 53328528744465) (lf 869299194036617376) (lf 16980484325) (lf 11274616867))) (node (node (node (lf 92919001325701) (lf 126457259802696) (lf 92919001325701) (lf 92919001325701)) (lf 128655344124076) (lf 14027432133) (lf 1139548161054703804)) (node (lf 7822122132367603810436) (lf 9002857885867424759956) (lf 1540282755446358038) (lf 3547567)) (node (lf 102815008776339) (lf 103915996946589) (lf 1843297) (lf 123154966773776)) (node (lf 123708011454617) (lf 125907840344261) (lf 16040911023) (lf 105564391079976))) (node (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 16040714383) (lf 3162371)) (node (lf 118207768879251) (lf 9076626847213796245654) (lf 123709622493337) (lf 3375445)) (node (lf 121506840682645) (lf 12953575611) (lf 1876069) (lf 125354526933016)) (node (lf 125906229469349) (lf 118211393167559) (lf 2023669) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137231fc5b30c7d 0xc0226ec3f90aaa 0xb9217cc2f90c1e 0xbf216dc2db0c0e) (w 0x129426f4301857a 0xdfc1c4825e8aab 0x1c9e3a087269133 0x1a64349870b09c5)) (q (w 0x22762ab81251137 0x198e33286010cc5 0xb3a332c55709c5 0xb7a44fc2b7017a) (w 0x228e1aa88a18622 0x1c2a452c62f09c9 0x1d1436448a78e8a 0xbac455c6991153))) (q (q (w 0x2f4456c2b70242 0x1cfe3a0873e915f 0x162e2c586030b1d 0x166a046c2930119) (w 0x4822c7c60f0c32 0x184c33548b181e6 0xac1f848b38c1a 0x197426784d30b7e)) (q (w 0x22d625886210c86 0x6140c6832902d9 0x22e64538698916f 0x134245dc5fb09bd) (w 0x134a268c4d90c0a 0x1366310865d0c26 0x3dc45ec2b705d5 0x1884320865c917f)))) (q (q (q (w 0x230e31784e89183 0x1294462c0f709c1 0x139c30684ec918f 0x1352276c3ff09cf) (w 0xb3a464c0db07ca 0x3bc33248cb816e 0xa2417982308ccb 0x202c2df8806919b)) (q (w 0x21c42df886a919f 0xc4c18887de91a3 0xdf41c3825e91a7 0xe1e320866086fb) (w 0x1bfa46ac0d309a5 0x15ba385c70b0e8a 0xe2c0ce48d78936 0x23663118386833b))) (q (q (w 0x1c2c26148db86ae 0x1a4c39785fc91bb 0x19041b086608e5f 0x23861cc825e91bf) (w 0x238e42d850110d1 0x238c28184ff10ad 0x1b0e39a86c291c7 0x21ca472c4af1185)) (q (w 0x2162473c85b09f6 0x239e47384f90a06 0x19ba474c407008d 0x22a435f48eb8716) (w 0x23be2e8866c91db 0x18d4478c641070a 0x18c41cb82fc91e7 0x23de3a0870091eb))))) (q (q (q (q (w 0x209a47cc5bf0b0d 0x203247dc8250a02 0x1f7247ec7df061a 0x23f647e830b062a) (w 0x1dbc3b583090ee1 0x1b2417448fd91fa 0x1b2434986be8d93 0x1014275469385a2)) (q (w 0x1c0e39a87028d93 0x1dc20cec1c70339 0x1cd6469876b061e 0x197a47fc3dd099d) (w 0x18a446a49018c82 0x240e20384e691ab 0x1a8a482c5a110f9 0x1b0c16946a38e76))) (q (q (w 0x97a36ec3a30dba 0x183c16f490783ee 0x242e152825e9213 0x24363c883150f15) (w 0x9f613f827d05d1 0xf0213fc3dd09a1 0x126c2bc490f855a 0x1e5c281879c9223)) (q (w 0x245615b82d09227 0x197a48bc5bf0cc5 0x1a9a48cc6070c2a 0xc543ed468f8d1e) (w 0x1bd2353c8d30ff2 0x95422186b90e3a 0x246e2ec825e91a7 0xd2c1ad891d8b6e)))) (q (q (q (w 0xb7a48fc65f0bda 0xee2490c0c90582 0x101c0074923855a 0x249e2ec85ec924b) (w 0x188433049298b7e 0x24b61ab86609257 0xe2c1df492f8c46 0x1a2c35d4931838e)) (q (w 0x12bc26946bb84aa 0x1a4e15b86929267 0x68249ac63105f9 0x22641dc49378716) (w 0x24ee1ab81f71273 0xd8e1b186230cc1 0x10e249ec62109a5 0x97a49fc43708be))) (q (q (w 0x1d04360494184ca 0x15242e286629287 0x1c1c39286c4928b 0x252626182d1128f) (w 0x252e2a3864106c5 0x97a4a6c21d05f1 0x1c94383494f871e 0x24961e789248e0f)) (q (w 0x254643981df1051 0x7fc4a9c2ad04a1 0x74c0e8882a92ab 0x72429c857292af) (w 0x256e135825e92b3 0x147a394c7450e51 0x14f42b7495d8c86 0x25862df85ec92bf)))))) (q (q (q (q (q (w 0x15da35cc6b904a9 0x14642b949638392 0x259e113824e92cb 0x17aa1b1c54106c5) (w 0x56c28f496988ce 0xa9c128496b8972 0xa940fb825092db 0x171c15385f492df)) (q (w 0x24de0e7893692e3 0x1b04175868d0d95 0x5224b9c915056e 0x17b24bac1d10196) (w 0x93a4bbc25104e2 0xd741e04979855a 0x1b0c3a1497b83a2 0x9fe2a2827e8d87))) (q (q (w 0x18724bec3e30b19 0x1904335464b8c96 0x1a16399868492ff 0x26061a7836104bd) (w 0x110c00086850de5 0x241e48382e08d0b 0xba2379c7330de5 0xd9412f4733856e)) (q (w 0x7fc2c4498386a2 0x1a263458688930b 0x1872345c2c1015d 0x1c9438849878586) (w 0x97a4c4c6cd0e23 0x2fc260498b8586 0xdec1dd498d8a4a 0x264619b83bc931f)))) (q (q (q (w 0x17b423a85c908ad 0x17aa4c9c3cf0be6 0x17344cac5f304d6 0x192412f49978bd6) (w 0x266e4c482ec9333 0x1a8244ec0ef1139 0x2e43c646a18d22 0x1c0e3818742933b)) (q (w 0x1d0e14482830771 0x17b42f984630b99 0x26860268124933f 0xbf2325c4b50c95) (w 0xb724d1c2291316 0x1a4436749a5857a 0x269e110825e8d9f 0x1b1a4d4c0bd1229))) (q (q (w 0xb1c30e46918d22 0xd1c12f42c78c92 0xd7c1a6825e8d8f 0xd7e4198791069b) (w 0x16ec30a832b120d 0x191c0ac851e920f 0x1b043a0869a9357 0x26b613682de8d83)) (q (w 0x1bb24d7c0bd05a1 0x2f44ce46ed8e5a 0x26c62e58588933b 0x130c4d9c8f70d35) (w 0x24dbc127136b 0x130233fc6810cfe 0x1302340c68d0e02 0x22e4270468d8a4a))))) (q (q (q (q (w 0x129407987019162 0x266e4cd84e09373 0x26624ddc0f3056e 0x26cc09049998b76) (w 0x26cc26049bd8982 0x79c0f589ae937f 0x27061ea84be935f 0xcd244ec1b11139)) (q (w 0xdd417749c38586 0x271e320866c938b 0xbb24e4c0ef0f55 0xfb42c649cb856e) (w 0x273e1cb8674939b 0x19d24e8c3ed09a1 0x12bc27449d38722 0x274e32489d293ab))) (q (q (w 0x1e424ebc06b0291 0x262427049d98686 0x1b1e1a986c69313 0xdc24edc26d06d9) (w 0xb3a1b5c36b04b2 0x11d42b8437191da 0x17cc23185ec8ae3 0xeec14f86c693bb)) (q (w 0x2e43c749df877e 0x278e13282dc93c3 0x234a4f2c5270981 0x13920a6c14d029e) (w 0x12dc275414f896a 0xb6a469c6370216 0x19ba4f3c3c104ca 0x27ae31b89e9870a)))) (q (q (q (w 0x27b62aa870b0981 0x27be1ab88970d8d 0x27c61a4835904bd 0x60c0c6852f02d9) (w 0x9a60ec83c104d2 0xb7208fc9bf023d 0x26fe12c82bf041a 0x166a4f9c1d90781)) (q (w 0x1c2c27049f58af6 0x52401082e093ef 0xa841df49f9819e 0x14f4249857893f7) (w 0x1c0e381865693fb 0xeec1e082ab06f9 0x2806246857693ff 0x8ba501c52f0ae5))) (q (q (w 0xbec17e8283020a 0x51c00f8142940b 0xb7c19289da940f 0xa0c1df49db85c2) (w 0xd4c363837d1413 0xf04154837c9417 0x21414a42a98776 0x1b1c505837d053e)) (q (w 0x97a14fc2a906a6 0xf041bd83810556 0x55c19a4a0b8776 0x275627889d4941b) (w 0x283e00f802105b5 0x217a508c33504bd 0x197a509c5af0b4e 0x197c44b4a158b7e))))))) (q (q (q (q (q (q (w 0x25061428940942f 0xb7c17282bf0782 0x286606984d485cb 0xb7250dc0230b19) (w 0x19c250ec6030c32 0x18641704a1f8c22 0x12bc50c4a218c06 0xa1c3364a238c52)) (q (w 0x289e44c83bf144b 0x2514c49b0be5 0x1cc0a646898d12 0x1ce0d3817302ee) (w 0xa841df82910be1 0xe0450482fa829b 0x17642e8822e834f 0x2826318866d05f6))) (q (q (w 0xdb24a7c395129d 0x8241704a2b84ba 0x12342f94a2d8c4e 0x28c631a8300945f) (w 0x46a4d6c9ad05c1 0x1872519c0050006 0x18c41804a358656 0x26643364301870a)) (q (w 0x28e61f1820c946f 0x10e251dc2e109aa 0x2408b4a3d8936 0xdf41df41178232) (w 0x37a51fc1cf0233 0x279206fc0090006 0x14e42694a41894a 0xd6c1a5825e9487)))) (q (q (q (w 0x291e05f89e4948b 0x292612b825d06dd 0x292e5228287138d 0x27b2526c57b0b31) (w 0x8c26a49ed894a 0x1ab636f86ac949f 0x2662528c4091479 0x294e339866f0bb2)) (q (w 0x18e417583730cdd 0x1bcc3714a558bf2 0x294a371c3db0886 0x17444e986f391c2) (w 0x3dc40f48e18c5a 0xaac1e04a578f7a 0xe443374a5986a6 0x197a52dc99904be))) (q (q (w 0xb7c17286150b6a 0x19ca172c3570776 0x2072338c6710c12 0x46a339c7bb01ee) (w 0x23252ec2bd0582 0xf3c20c408d88fe 0x10461e784108833 0x15f220ac3cf0829)) (q (w 0xf3c209447f87a6 0x12ee1e884ba8827 0xfba1f9c3cd07e5 0xf341f843ef879a) (w 0x13b627b84ec87e3 0x173220bc3cf082d 0xc14180457d8b6a 0x173627a8a228603))))) (q (q (q (q (w 0x86a065c0cb1145 0xf141ed421b83d2 0xff61e383fc87b7 0x237a0fac1e703e9) (w 0xc444ba48a38c46 0x259e02d896691bf 0x25f24b7c30f12dd 0x187c4d849758c4a)) (q (w 0x26c631289cc92fb 0x27124e6c6291431 0xa9c4bb49c581ee 0x268e31a89a292ef) (w 0x241a12dc25b1325 0x72c15449078c02 0x22d622988b48553 0x9a214fc1cb053d))) (q (q (w 0x1a1c000426984b2 0x634180008d0f 0x95204dc6970135 0x1adc12a46838d6a) (w 0xa0635e828084ab 0x110a34bc6ef0885 0x1bd422146b58de2 0x110e37b84428d6f)) (q (w 0x117235ec6f908b9 0x1cc42fe445d8df6 0x1bbe39e863e8bfb 0xa0231fc7370c7d) (w 0x1d042fe42818e8a 0x1af639686bc8bfb 0x1aaa34fc7250d3d 0x1c9404d46ab8e4a)))) (q (q (q (w 0x1aa636f86a88137 0x18fa34bc7390d2d 0x1cec000463f8e72 0x1a0e39d86828003) (w 0x1b9235ac73b0d69 0x1cac37e46df8e56 0x95639582548dcb 0x1a1a373c71d0dcd)) (q (w 0x1c7435b46878e3a 0x1b5e36c86d68d6f 0x1a52352c6d90d49 0x1b6436946958db2) (w 0x1136226800e8da7 0x3a1e8c3d1001d 0x1f2400743cd879a 0xf0e1e1800e8db3))) (q (q (w 0x3a1e7c3cf001d 0x111c00743d387a6 0x114e229800e888f 0x3a378c7e3001d) (w 0x20e400746f59092 0x1be641e800e8def 0x3a37dc823001d 0x210400746fd90aa)) (q (w 0x1c96408800e8e3b 0x3a395c84d001d 0x2114007472d8eea 0x1cde3fe800e8e63) (w 0x3a39cc757001d 0x3422b400f8f2a 0x1e0038456801b 0xbe2005c00b08ad)))))) (q (q (q (q (q (w 0x112445a44579346 0xe9e1d38a4a8e77 0x9a239ec30f1275 0x1c1e8426986b2) (w 0x12cc45985d70016 0x41407e86fa8e83 0x16d42e287408e8b 0x14e426984d90962)) (q (w 0x16452847418c42 0x12cc1f283d08eaf 0x188429c84d309a2 0xcf419f87a28eeb) (w 0x16bc2d6885c8f2b 0x1f8e1f1843a8f93 0x8410647fd8936 0x10ea408c2e1135a))) (q (q (w 0xf32411c49b07ce 0xbaa41cc10501fa 0x167241ec37501ee 0xbaa420c2250c6a) (w 0xa9c1b348458d9e 0x198c32e85f50c8a 0xdb2424c61f0b7e 0xb842c482bf0b86)) (q (w 0x7fc3138a2105b6 0x170424b85ea909b 0x22d6139866090ab 0x19244d6836d05bd) (w 0xb04170436d8c2a 0x253c49a493b83fe 0x264e2e885ec926b 0x25fc33782910735)))) (q (q (q (w 0x156435b49a38c82 0x7f417046b78ab6 0x206c2d588129433 0x21ac2d588569447) (w 0xdb6300836c9497 0x201a52fc48d0add 0x2192530c7ff0b56 0x2502531c88d0b56)) (q (w 0x93c12682fb071e 0x89431885d10b1e 0xadc1b888be871f 0x8844cc458f86ea) (w 0x264c336859b0b86 0x29962bd862d0ba2 0xe9c533c389077d 0xe041df43a7948a))) (q (q (w 0xe9e1d383ba94d3 0xafc535c02905b9 0x129c34249bf937e 0x26cc26344a98952) (w 0x19ba536c1270d0b 0x26fc16f4a6f8c82 0xafc50649bf857e 0x29c6235854a941b)) (q (w 0x3a607482bb05d5 0x1eaa539c62f14dd 0xbaa53ac3850716 0x22a42608a778bf6) (w 0x48434d869911ee 0x19143304a7981da 0x29f61c58a7294f7 0x49253fc46900fd))))) (q (q (q (q (w 0xb41f84a8181da 0x36c1e14a8388ce 0xffc4524a858192 0x2a262a188fe950f) (w 0x1c005800d0df5 0x2a3629084c09517 0xbaa547c38b0779 0x43c4814a9181da)) (q (w 0xde412a86d49527 0xdcc1de4255863e 0x1b5631488c8863f 0x23261e483c5097d) (w 0x29ca54ac5c71201 0x2a5e48085c71132 0x2a3a54cc5c71131 0x101427241c38386))) (q (q (w 0xc1416f4a9b8c66 0x13cc2744a9d857a 0x17444bf4a9f895e 0xe5c5374aa18c66) (w 0x16dc14689809547 0x2a9e1a98a52954b 0x2aa618283850772 0x2a5a555c1cb151d)) (q (w 0x1e8a556c62306ae 0x19ba557c35706aa 0x16d454c4ab18c5e 0x17ca55ac9011567) (w 0x2a644e34ab78ba2 0x188c1ab89a49533 0x23c44254305860a 0xee2478c8531042)))) (q (q (q (w 0x174433849a5870a 0x2aee31488709573 0x174455ec4050b31 0x2b0601683cc957f) (w 0x1c006800b0de9 0x171c44c8a6e9587 0x19dc556888c958b 0x188c55d4aad9116)) (q (w 0x2b1e06d86fc9577 0x2b2631785d10b3d 0x209a565c2a104bd 0x20cc5454acd8cf6) (w 0x2b3e2ec86709517 0x2b4633d86771069 0x153a475c8eb0f79 0x25fa569c4d508ca))) (q (q (w 0xd8454a4ad58bae 0x11ac48043618c46 0x2b5e00683ce952b 0x2ab42d6867b1059) (w 0x8a42cd4aad8b5a 0xaac5294ad98baa 0x2aa631883851552 0x34003800b0e39)) (q (w 0x16b443a487990f2 0x1662556caad15b7 0x10142e884ef0c2e 0x3244d68a3a95bb) (w 0x28ee36a86290582 0x19041b0894f0cdd 0x129e25384be95bf 0x28da570c89914a5)))))))) (q (q (q (q (q (q (q (w 0x2b8e15582a11132 0x2b9615881cb0779 0x2b8c573c5d113b9 0x12bc54d4ae98ba2) (w 0x101421c4a9b89e6 0x135423283f095d7 0x140648aed89a6 0x2bc6322865e95df)) (q (w 0x29cc4bf829114b5 0x171c32f4af386c2 0x2b0257ac25f1302 0x1c1f84af78016) (w 0x2bee1cc8a5295f3 0x22ae09288ab05dd 0x1b1a57ec0b914f1 0xaa414f89df0522))) (q (q (w 0xaac56541cb8396 0x16dc2dd866a853f 0x277e1b088988553 0xee2565c61505c1) (w 0x177c3384aff853e 0x2c061a986c71132 0x2b5e1ff840715ad 0x1b52581c0c9079d)) (q (w 0xfcc21b4b05895e 0xa341164b07927e 0x11fa584c59d0b32 0x8c218447f8b72) (w 0xfcc21845b98872 0x2c3606484d49617 0xf42535ca6b05bd 0x175c4cb4b0f896e)))) (q (q (q (w 0x2c4e2ec866c9623 0x2c562e285431181 0x2c5e2ec83990cd9 0x2bfa58cc0ed0f69) (w 0x232441d4aff937e 0xa9c14e825e9637 0xbaa58ec5ef13a6 0xfc258fc0ed06ea)) (q (w 0x174458e4b2188ce 0x2c8e118824a963b 0x2b2620282251591 0x5b255fc62f157d) (w 0x11242a64b25814a 0x7403f45538aa6 0x15da00ec095012e 0x33c0a440958912))) (q (q (w 0xd4c4f34b2780c2 0x188c17249e79132 0x2ca631889c685cb 0xe9a595c5bf0cb9) (w 0x195a1d3c3850c62 0x170c44c4b2d8bee 0x2b8a597c5ed077e 0x13a2598c62d0ba2)) (q (w 0x17d2599c4f90206 0x17445974b358b82 0x2cde08484e8965f 0x29141dc85e51201) (w 0x271c3108b398bb2 0x2ce659c89c69677 0x289e1ac8a2713e1 0xeea59ec05907a1))))) (q (q (q (q (w 0x155259fca591132 0x16943f74b4181ee 0xdc0a44b438fca 0xf9451c4b458286) (w 0x2d1e510858c9473 0x19fe33f86e107b5 0x135a370c9ad0419 0x7441dd4b498962)) (q (w 0x170c10285889697 0x2d3e2bd8588969b 0x2ce25a8c4af09d5 0x151c1c34b5393be) (w 0x9ac1dc4b5586ba 0x2d5e25784ce84d7 0x2d6627e83e3099d 0x278e30a89e31331))) (q (q (w 0x17d25adc5390cc5 0x12242b74b5d8936 0x2d8624d857696bf 0x144c2604b6389ee) (w 0x7ac17445118a22 0x3cc27042e983d2 0x108402787548a27 0xf141e384830942)) (q (w 0x2d9e187890e96cb 0xf041dd832f1281 0x1340d68a809283 0xac40ab87550f5e) (w 0x1872540c851053e 0xac2694b698af6 0x1a140904b6b899e 0x2e40dc85250d0b)))) (q (q (q (w 0xb7c1608ac096db 0x2dc0904b6f85b6 0x2e429284c696e3 0x2dce04f83c2898f) (w 0x2dd61e483c70a25 0xb3a5bbc5271191 0x2fc4c68b79928e 0x2df61c48ace96f7)) (q (w 0x29125b9c0d116e5 0x19844288b7f96fa 0x2e0642985190a3a 0xb3c19b8ac50cc5) (w 0x214426187090d22 0x97a5c1c3c50792 0x1dc4288b8596fa 0x5741ae818d0786))) (q (q (w 0x2fc3c981d102b6 0x1fec15b8b830162 0x17fc31086231076 0x2e0628c88531702) (w 0x2e025c3c3150fc1 0x2940a14b818cee 0xc4459383c3013e 0x19c4250808c964f)) (q (w 0x39c3d789370716 0xf1c45384e1118e 0x46c09f408d8792 0x1e4c18a815902b6) (w 0x12405880bf0fc2 0x1bfc21084c30b5e 0x15d4241808d0dd2 0x140c41f883b106e)))))) (q (q (q (q (q (w 0xf1c2b984f909fe 0x210c0ef83c50792 0x23640785191702 0x1243f08955108d) (w 0xf1c21085af0b56 0x2ddc3c94937878a 0x1ebc172815910a6 0x229c26188c70162)) (q (w 0x24dc37586e911ee 0x140c41f883b106e 0x15cc24184f909fe 0xf141e483c70aea) (w 0x56618881df0a32 0x1fea375c4ff11a9 0x2e04421808d02b2 0x1dc5c2408d901e))) (q (q (w 0xd540ec83c3031a 0x2e43c9815b02ba 0x214437f84c30162 0x56628c83c50792) (w 0x63403b862f15c1 0xd540ec83c301aa 0x1de28c885102b6 0xe2c3d781a514f1)) (q (w 0x149c317866f06e6 0x24bc429415b8172 0x147403b879302b6 0x229c5ba883f0a32) (w 0x2c0416d407782b2 0x211c42581ff061e 0x16bc2d585a50fc2 0x18a426984fd106e)))) (q (q (q (w 0x214403b883b150a 0x20da03bc5190a36 0x134c0acc5a509fa 0xb3c31680b11096) (w 0x1a442fe865114aa 0x144c389870d0d9e 0xf2c1e483c701e6 0x294089415b856e)) (q (w 0x13c42b988c3039e 0x17f2497c5190a36 0x1c342ff86cf14aa 0x3cc289815b0e26) (w 0xf241e3892f107e 0xadc28c851b0796 0x2343b980770ff6 0x194444f415b901e))) (q (q (w 0x1c2437f86910e5e 0x56c41d80bd0986 0xadc1e583c50792 0x2343b980770ff6) (w 0x13dc2b7415b901e 0x16ac41b892f8936 0x20fc330861f108e 0x229c44f8b75066e)) (q (w 0x130c38486ff0d22 0x2c061e283c9017a 0x133c04f802b01b9 0x2e0628c851b09a6) (w 0x13c45c2c513107d 0x1afc4538b811713 0xd743c980b7059e 0x20ec3108661066e))))) (q (q (q (q (w 0xf1c0ad88531602 0xadc28c851d0792 0x2343b980770ff6 0x2dc3c94077901e) (w 0x17fc562408d859e 0x214c52286610cc6 0x1dc421867716fa 0x1de28c851d10a2)) (q (w 0xadc167833d0f25 0x2a141e187fb01ae 0x211a0adc0b1013e 0x2e062df8ac58b56) (w 0x18b45c5c5a11095 0x2e3642385d90cd6 0xca413985bf04be 0x147442886610cba))) (q (q (w 0x7fc1714b8f8a32 0x2e4e5c788529723 0x13a25cac4a10ae9 0xbac41f80e709f2) (w 0x268a41ec375107a 0x130c05f879302ba 0x1ebc41e86cb11ee 0x208428d83c50792)) (q (w 0x14645808773056e 0x20da41ec80f0a3a 0x2e662818b978b56 0x1dcc41e81c90ae6) (w 0x203c28e85191602 0x2e6e24d8836907b 0x20ec423883d0ff5 0x17fc310861f0c46)))) (q (q (q (w 0x214c33d88431726 0x20fa5c9c0771042 0x231e1e384f9118e 0x23161e483c71189) (w 0x1dc41086791725 0x23be31688ee80ef 0x19044288acf15e9 0x177420085989727)) (q (w 0x211a5cfc62d173b 0x2e8e3f08ba18b5a 0x2e9618981ff05b5 0x2e9e31685d10cd5) (w 0x2ea632085a71096 0x210a5d5c67b1041 0x2ebe4108bad8cf6 0x19725d8c67910a5))) (q (q (w 0x1e445b4bb39702 0x21441e18167000e 0x230c27280a50ae2 0x1e63178b3309f2) (w 0x74c0b380a51185 0x18bc27c8b3300f2 0x74c0e4816680f3 0x12dc45bc5730ae3)) (q (w 0x22da03cc4f900f2 0x1e627c8079013e 0x214a45bc6331579 0x22fc33c87fb11b2) (w 0x138255ec3750d9e 0xca407b8abd0e26 0x74c0e481690f5e 0x1e441f83c9078e))))))) (q (q (q (q (q (q (w 0x2af62d787e080f3 0x12340034b3380be 0x1e44288575092e 0x1dc4078baf1042) (w 0x125c246800c976b 0x2ed41e188510aea 0x1dc4108baf00f2 0x18b458e4079901e)) (q (w 0x214c3f0884b1702 0x1ebc33c85af0b4a 0x232437f88a7118e 0x140c2b3883b106e) (w 0x2c76290885109fe 0x264c2c482390b35 0x187c2bd862d0ba2 0x211c3f0884b176b))) (q (q (w 0x2e042d585af0b4a 0x2ee62eb8670976f 0x59c0b4800d065e 0x20dc24d89631777) (w 0x214c2a0853d176e 0x2eea5dec8510cf2 0x23225ddc5410a7a 0x13a2385c8c50e16)) (q (w 0x15dc2b880ad014a 0x1ebc385883f0c5e 0x1c1e14bbf92c6 0x2f0e2468bc1801a) (w 0x1e45decb1d1779 0x1dc4078821175e 0x2ebe29c883a80f3 0x4e42bb84790341)))) (q (q (q (w 0x14f400383bb0252 0xadc167834310a6 0xca419786910ff6 0x5ac3c98709019e) (w 0x5ec26283c302ce 0xf2442880b1013e 0x4a60ef8521078a 0x211c23cc61f1429)) (q (w 0xc543f081f1142b 0xb3c1a188530776 0x13143848691122a 0xf141e482b7017e) (w 0xeea0f8c1df0a42 0xcbc0f887fb0622 0x1e4c0b583290666 0x250416d41f183be))) (q (q (w 0x4fa4a0c311098b 0x2ccc07385af170e 0x20fc37f88a709c2 0x140c27c88c9106e) (w 0x2f160ef83c9078e 0x1c5e2848d177d 0x21441e181f10a7e 0x1eba0f8c1290a42)) (q (w 0x20da5e2c83f0e16 0x50c5c385af012a 0x2edc2a84bc783be 0x231c41b87af02aa) (w 0x21440068bc70a06 0xb3a463c0a51076 0x1e4c1a18bc7817e 0x231c29e853f10a6))))) (q (q (q (q (w 0x1c2437f8691114e 0xf2425f82b71076 0x231e41d8521078a 0x211c5e4c6271275) (w 0x1ebc0e585ab00e2 0x13e441b883f0e16 0xc4409f81430a06 0x1405288c70ff6)) (q (w 0x21440ef812903e2 0x2af2094c83b0a42 0x1d540ed813f00ca 0x72e1888937090a) (w 0x71c0aa82e50a99 0x20ec290870b0f5e 0xb7a0f8c311013e 0x15340b486230696))) (q (q (w 0x13ec59381d1038e 0x72c41b81f1107e 0x232438286ed0622 0x20ec29081291086) (w 0x72e05580a5013e 0x9f41bb82150501 0xab42e786bb0fc2 0x17d42f586ef052e)) (q (w 0x11ac230831d0682 0x152c3d7816916f6 0x1f1c0e881c70f26 0x1c243678441109e) (w 0xf2c1e482b70e5e 0x148446486770dfe 0x212a0f8c8431076 0x1ac20287e10b4e)))) (q (q (q (w 0x13ec317814109d6 0xa7c5228a8e842b 0x1c2c3d7815f16fa 0x20dc0f88215107e) (w 0x1fec33b8853176e 0x27c05680a50396 0x1484094884310a2 0x2ea45c341cb9076)) (q (w 0xf1c27080e7027e 0x39c52a42158792 0x20fc27d862f0282 0x10ea10ac061042a) (w 0xcdc23089ff0272 0xac16781670a96 0x18410a80b102f6 0x19dc4298bb7106e))) (q (q (w 0x214415b81f10e5e 0x1a4436783cb0792 0x232437f88a70e12 0x4e641d85211086) (w 0x5ee194835502d5 0xb6c10481fd1745 0x33c18881f182f6 0x72c1e181390ff6)) (q (w 0x16b43f041298252 0x2dcc0f883c28273 0x19dc42141cb8622 0x71c0a184ff03e3) (w 0xca41ab816910a6 0x29405582df0196 0x2dcc31483110396 0x214414f89308397)))))) (q (q (q (q (q (w 0xca40be821582d2 0x214c5c0890084fb 0x210c41b82818cee 0xb9627f85010996) (w 0x229c46288c3107d 0xf1c24284210dd2 0x18bc59d431d878a 0x1086428867710a6)) (q (w 0x85c4258b310771 0x108441f80f71336 0xc7441b806b0fc2 0x76c02488430eaa) (w 0xb940a1814503be 0x1ebc1e48851078e 0xadc10a832f02be 0x1fec052827d015a))) (q (q (w 0xb9633b8852842b 0x14ec2a3831d9086 0x16fc4804215842a 0x132c13e82808843) (w 0x140441b84ff1086 0x1dc03c812904fb 0x2ccc41b4281901e 0x46c0e3814900c2)) (q (w 0x59a08dc4db0786 0x50a242c1d1038e 0xa0408d427d84fa 0x72c10a848504fa) (w 0x1e4407812916e6 0x14ec18e411b80ee 0x40c26a81670c42 0x13d40a48a070046)))) (q (q (q (w 0x121408d883f095e 0x72c5b982150786 0x203c03b80790252 0x10142bd8b088237) (w 0x20dc42588470c66 0x1f842d785a70b5a 0x9f6138820a842b 0x1ff44ba858700c2)) (q (w 0x211c2bd862507c6 0x1f842d385ad1096 0x19dc2df88528503 0x15ec31288430b0e) (w 0x212c423828107c6 0x16bc2d385ad106e 0x203c03b81290396 0x1e408d83150fc2))) (q (q (w 0xa062d788368397 0xc543f081cb0a02 0x203c03b81290236 0xab44bd411b80f2) (w 0x72e0e381428253 0x1b22265c06b0289 0x19045d9454d8c66 0x16ac42988470c3e)) (q (w 0x13ec42188370cee 0x13fc2b946bb89f2 0xe1a374c1df0d93 0x19dc429862116fe) (w 0x1f1e42886e91086 0x15d4427c4971785 0xe1a463c1df10a2 0x2e0c52289378bfe))))) (q (q (q (q (w 0x236c3fd885116fa 0xef24cdc67710a6 0x168444c884b1662 0x245c33188470b8e) (w 0x2fc3c981d106ba 0x236c3fd82b71336 0x231c421867710a6 0x1dc42887c71076)) (q (w 0x1e608d8079101e 0x46e33b88db10a5 0x1b1c0b4829b147d 0x1314194835506a6) (w 0xc3c16d44c590a2 0x10845d047c783fe 0x188c16d830f0fc2 0x7f409c48c786ae))) (q (q (w 0xc3c09c499b8786 0x211c4cd80ab05be 0x13524ffc3570c46 0x10844ff4a0787c6) (w 0x231e3118357118e 0x27fe24d8b31156d 0x16bc2d388371096 0x7fc3f086771086)) (q (w 0x2956463885310a2 0x73c0ec832902d1 0x7c418784c505be 0x2e4293868483e3) (w 0x7643d7879301da 0x210c26281a3039e 0x7c4314883b0cee 0x2ac2d687e1061e)))) (q (q (q (w 0x211c4cd8847078a 0x1dc03c877314aa 0x2ae4638853101e 0x210a0f8c5a1108d) (w 0x7c4425867713fe 0x214c4288ac5106e 0xe9456786c683e3 0x131642882e105c6)) (q (w 0x5b414f817b0385 0x131415f82c102d6 0x231c05581f10c4e 0x7c2055c07710a2) (w 0xc3c53586230c4e 0x229c289883f042a 0x130c0b586ff0662 0xf0c0bd883b01aa))) (q (q (w 0x2ac058809f150a 0x1dc1e283c9078e 0x2ae40780790ee6 0xc6206ac32f0cdd) (w 0x73c54783bb055a 0x212a0bdc6771086 0x16ac2d088371536 0x85627e8b9683e3)) (q (w 0x210c0ec853b0ae6 0x2e0441b43318cee 0x1a163108b54898b 0xcc6423833110a6) (w 0x18b44c985d11531 0x21442d0884b1662 0x7c45c248c7908e 0xd0c16786bf114e))))))))) (q (q (q (q (q (q (q (q (w 0x1e4c05b88c710a6 0x1dcc1e483c70662 0x1fec40782b700f2 0x2c2a0f8c8470156) (w 0x126c27b85c50b72 0x39c56e433196ba 0x2db41a248c78c66 0x210c31f86d1118e)) (q (w 0x212c15684050662 0x16ac2d08853106e 0xc84328883f0fc2 0x227c5ba85ad03e6) (w 0x1a44453872f1352 0x2f426187090dfe 0xf2442381f11076 0x1dcc22083cb078a))) (q (q (w 0x203c15b839d00f2 0x5a20f8c0ab0ff6 0xca41ae8a45162e 0x187c320862f0842) (w 0x7ce428867710a6 0x187c320835b0cbd 0x13bc5b184148663 0x5b459281d9015a)) (q (w 0xe2c2eb85d102d2 0x18fe317866f0cd6 0xef4076837305d5 0x1b460e181d90f5e) (w 0x1b440b4838b02f5 0x203c3fd82b70ee6 0xcdc1ac808c82f7 0x1cbc36586bf02f6)))) (q (q (q (w 0x214c31f86390bfa 0x96415585c30662 0xf24428862f15c2 0xadc03c87730796) (w 0x210c05587fb101e 0x23603b81f103e6 0x212a0bdc5cb0661 0xab4532857302b2)) (q (w 0x1e4c3f081d90a76 0xb3c16680b7046a 0x193c32888431636 0x2d543c941598cee) (w 0x227c167883b016e 0xcdc2104235856e 0x564429861f046a 0x23dc2fe82eb06e6))) (q (q (w 0x1c4c38686cf0d22 0x20fc4dd851301e6 0xf2c1e483c7011a 0x203c15b80790ee6) (w 0x2360f880ab0ff6 0x2082055cb651735 0xd8a0acc08d1762 0x19ec42181f18c82)) (q (w 0xca41c342359042 0x2e4a198c1691776 0xcc40af8af50732 0x214433d88430c82) (w 0x2114389415f8c46 0x18fe2d2884a8663 0x208403b823502bd 0x134a0afc159011a))))) (q (q (q (q (w 0x20ec38886211712 0x3b458f88af0d9a 0x15043d78375035e 0x27c1e483c702aa) (w 0x24f20aac2b7015a 0x20fc290883b09e2 0x1c1c28981730986 0x1afc36288a70d1e)) (q (w 0x6dc19e80b7059e 0xf241e381550f26 0x2b404f814b078a 0x1fec33d8843056e) (w 0x203c03c877302be 0x27e0ac808d1042 0x135c1f68215108d 0x144c389869102b6))) (q (q (w 0xf1c5b584f1107e 0x2cac42341558792 0x57e29c8621042a 0x57c3ba84c509b1) (w 0x144c389869102b6 0x55430984af107e 0xf241e386210a72 0x2edc41b41558786)) (q (w 0xd8c3c9415b89ee 0x130c05e80b90ff6 0x20fc289870d11ee 0xf241e3864102b6) (w 0x29cc41f415b878a 0x6dc05c832f1372 0x8561e3879302d6 0x125c4a281790af1)))) (q (q (q (w 0x8542a08a5f000e 0x21440aa883b02b6 0x203c03c877300ee 0xf0c0ac808d1042) (w 0x2344108bad013e 0x1e6393858280ef 0xf2c1e486390e5d 0x27e3208b16811b)) (q (w 0x2f404686ff0985 0x55615b83c50792 0x256a0acc1df0285 0x21441dd83c1050a) (w 0xf241e384e082b7 0x8d605c89b8842b 0x1c02262c2b71521 0x3cc1e483c70372))) (q (q (w 0x134c23284d489b3 0x1a3e56984d28b07 0x1bca368c40b1149 0x214442746f390a2) (w 0x35619980d48e03 0x13a2199c1d90ae9 0x139a393c4e50086 0x2c087840d881a)) (q (w 0x242a0853d02ce 0x21161f7858c8eeb 0xf141e480bd0985 0x15c408081a0909f) (w 0xc54127493d8012 0x1894503495b80ae 0x13cc3108a889337 0x14740b549bb895e)))))) (q (q (q (q (q (w 0xd0c1674a078c8a 0x2a163118b5294ab 0x20da544c917108d 0x18145c084eb080e) (w 0x41c35d86610cc6 0x2a66245843a8d77 0x2b4e001800b07e6 0x1645698407127d)) (q (w 0x2edc0f9883709f6 0x214c25e88510a32 0x2dec3c941f38cee 0xcdc1ae893f856e) (w 0x7cc08d86bb0ff6 0xf2433b88530c82 0x13d446141f38c5e 0x41c0f9883b095e))) (q (q (w 0x7ce40780771756 0xd5c1ae893f0ff5 0xf2419b867b1042 0xe1c2ff8ae08d77) (w 0x214433d88210b8e 0x2a3a35dc6bb0cc6 0x20843f08485055a 0x5aa242c67b1752)) (q (w 0x1ebc242832902fa 0x1aec29085190e16 0x121641f82e50012 0x19c448085e50779) (w 0x2df41c58621148a 0x19dc4108853038e 0x1aee41d88510cf6 0x59c1948519070d)))) (q (q (q (w 0x214c3108b5502ca 0x19ec410893f8cee 0x7cc242883b0d76 0x7ce40780770012) (w 0x150c1c58bb90015 0x24fc08d88530a32 0x46e00488510cee 0x2dc53984d9107d)) (q (w 0x214c1c58b550f26 0x46c3fd8677127e 0xb9208dc7730012 0xe1a08dc11b0c42) (w 0x23dc1ae88c90a42 0x2dd45b6870d0f26 0x19dc42983c501e6 0xd744288a9685cb))) (q (q (w 0xb9441f867710a6 0x197c28c8a70890b 0x1aa40b983370cc2 0x6e429280b90e12) (w 0x12143c98a07098e 0x157c004814b078a 0x5ce41d867710a6 0x168441b8abf1095)) (q (w 0x229c5ba883f0b56 0x1fec423884f0dfe 0x5cc30186230c3e 0x46c41d867710a6) (w 0x16fc5c6411b8ee6 0x7cc08d8baa82e7 0x5aa08dc80f00ee 0x281c3308329171e))))) (q (q (q (q (w 0x10da0f9c6210a72 0x240f944858812 0x7ce08d884300ee 0xf2405c88dd16e9) (w 0x187c59544c7878a 0x20dc2d5884709b3 0x1aee0ef85730a06 0x2c19780891279)) (q (w 0x1aec28c853d02d6 0x1bfc45388c50f5e 0xf141e488510986 0x131c3b98009140e) (w 0xd5c4a046bb8f26 0x1aec05880bf0ff6 0x131c3b9885103be 0x14645de46bb8f26))) (q (q (w 0x4041cc81a09193 0x26040b280870392 0x1fec00488510652 0x19843c9883b017e) (w 0x281c05f87fb0c46 0x1aec41088c90012 0x20ec3c984c70ee6 0x187c42340879086)) (q (w 0x20dc00585ab171e 0x15d4246849b092e 0x229c46287af0392 0x232404384c30dfe) (w 0x131c3b986bb1042 0x21443c981f31076 0x203c03b83c50792 0x198a043c11b1086)))) (q (q (q (w 0x5b437985e306ca 0x150406a866b0aea 0x187c3fd8847107a 0x242ff86010c46) (w 0x210c04381d300ee 0x260a0f9c39d0236 0x19041c3865d02e6 0x21c2a0885103e6)) (q (w 0xeea0b9c11b1086 0x2a220adc15b065e 0x56c18a87e10b5a 0x5cc410835d0cc6) (w 0x210c04381d30a82 0x1b2441d415b8236 0x21c2a081d302b6 0x15ba0adc11b1086))) (q (q (w 0x1fec427883b02be 0x150432080ab06c6 0x1c3c376870d11ee 0x57e1e383c90a26) (w 0x1dca0b9c6130cc1 0x203c043815b02be 0x20ea043c11b1086 0x19843fd86211602)) (q (w 0x7ce58087fa82b7 0x43c19780890341 0x14f40b3816b0016 0x2428c87750ad2) (w 0x6861978a728113 0x230a2b4c00902d6 0x43c2b486bb8a36 0x43e00481a102ca))))))) (q (q (q (q (q (q (w 0x1fec2b4c62f15e5 0x43c278883b1602 0x281c04481a102ca 0x2263b9800910a2) (w 0x1504320836303e5 0x2243b984f11076 0x203c03b8087107e 0x1c9a087c11b1086)) (q (w 0x56a0d0c6090c26 0x15042b9836302f2 0x2243b9810f0342 0x46c4218087107e) (w 0x15ca044c80f00ee 0x2442885710eea 0x77c2b9410f89f2 0x41c35d810e82b7))) (q (q (w 0x21c41f808909f2 0x21e08d884300ee 0x2ec2044c2b7059d 0x15c55e410f810e) (w 0x41c10a883e8343 0xe2c53241f381ce 0x169415688471096 0x229c46287af0b56)) (q (w 0xf141e484c30dfe 0x13e441f85af0fc2 0x27c210ac4ff1076 0x22641dd83bf0536) (w 0x1c2c293879304d2 0x2c409f81010f5e 0x13fc41f883b042a 0x77c004885109f2)))) (q (q (q (w 0x6842d787e1062a 0x1e4c15b8a54842b 0x20ec06980cd0ff6 0x1c3434888f70986) (w 0x5240f980b10e26 0x1f8418a8215028e 0xf141e481a10b5e 0xca41dd41a183be)) (q (w 0x404175816506e6 0x7ce004814701ce 0x1f842d687fd108d 0x1afc45481f3062a) (w 0x1e4c15b8343059e 0x2c406980cd0ff6 0x20dc281805903be 0x14ec2b941f38342))) (q (q (w 0x4044b28167042b 0x77c00481f30282 0x68441b850300b2 0x2efc244800a83e7) (w 0x25942b985210a7e 0x20dc28181df10a2 0x9a60f9883b0342 0x51c0a0831101c5)) (q (w 0x41c0808bc481c7 0x9a43c9852701c6 0x16428181f31076 0x240ef81a1106e) (w 0x146446b40e38006 0x68629b85728283 0x131c04a883b0016 0x2a4c41f41f390a2))))) (q (q (q (q (w 0x5040b381cf03e6 0x38c3b980090f26 0x21c429810f1042 0x203c03b811b1086) (w 0x2c29f857283e7 0x1f8204ac851012a 0x1c4c15686a11502 0xf241e38513077a)) (q (w 0x252134c32f0652 0x20840f981d90282 0x1dc08d8843021e 0xa7c0be81c2812b) (w 0x55c0e788510ae6 0x15dc2f383bc8283 0x5ac1c586710652 0x240e7814112ca))) (q (q (w 0x1bb4055856e8283 0x1d5402781250d3a 0x69428c896503c2 0x1ebc41b879302ce) (w 0x35631780d482af 0x5ae290853b1635 0x5b413480d5107d 0x3b40ab81d912ca)) (q (w 0x2404a81410f5e 0x43c41080e30ee6 0x46c421808710a6 0x18fa04ac80f00ee) (w 0x147433581418ba2 0x20dc06a862f02da 0x15d437680aa81ab 0x1424289853b0e1e)))) (q (q (q (w 0xf241e380d5107e 0x15d206ac1d90ee6 0x20ec38585210936 0x35427b84fd107e) (w 0x20ea06ac7af03b2 0x13dc27e883f098e 0x2b84316863e82af 0x59412c8157106e)) (q (w 0x1dcc42880d50f26 0xe2c0a0867081ab 0x1e4c0ab8141906e 0x50406a41578ee6) (w 0x506004885301c6 0x23dc24d816b0ae9 0x13dc41f85130e1a 0x3540e781570282))) (q (q (w 0x20840718773012a 0x210c0438853021e 0xf1c03b80090236 0x61a03bc80f0792) (w 0x214a043c1d906aa 0x21c410867902be 0x130c42780b10ff6 0x1c343c988f702d6)) (q (w 0x20fc41d8513098e 0xf241e384f709fa 0x2564078077078a 0x20dc33c8bb710a5) (w 0x21c3c940d5812a 0x148405880b90ff6 0xf2458d84c3109e 0x17d2043c83b078a)))))) (q (q (q (q (q (w 0xab455b40e3855a 0x16943f0884b021f 0x2ae37680ab0b5e 0x13c441f85130e1e) (w 0x46e41b83c9078e 0x46c04380ab0e09 0x25441b880f00ee 0x2cba043c0d51042)) (q (w 0x212c18a82ad10a2 0x16bc2d288470fc2 0x140c41b81df0b56 0x9c0c2884c812b) (w 0x119c2df83ef019e 0x189c0ff858d0b12 0x23435f82cc8157 0xcdc2c4865d03de))) (q (q (w 0xadc48b861f0b7e 0x212c2bd8b1d1762 0x20842d588470b4a 0x1dcc2818837012a) (w 0x2aa06ac80f010e 0x1dc06a87fb0626 0x2544108b1d09fe 0x15ec2d787e1101e)) (q (w 0x16ac42385a51096 0x21c3b98503106e 0x16fc4c288488157 0x74c33c88530c3e) (w 0x212c2bd80ab0ada 0x16bc2d288470fc2 0x2544108b1d0b56 0x21c3b98503106e)))) (q (q (q (w 0x11451e4087901e 0x4cc1e183ef049a 0x213406080cf01a6 0x16242c684670b7e) (w 0x74c313831303fe 0x19e4410409583be 0x17aa06ac1df0157 0x16fc4c08b5d050e)) (q (w 0x126c06a8853122e 0x2543f0828110a2 0xec1e84095810e 0x25d401084310966) (w 0x126c3fe83e316b2 0x48208dc5af106e 0x5061e283c9136a 0x1d5405c804d136d))) (q (q (w 0xf240e281cd0f26 0x2caa0abc1a3078a 0x19e4429815f8c82 0x2e43c981d91042) (w 0x55c3d780ed0282 0x46e0d1811b1076 0x2e43c981d90155 0x203c0d180ed0282)) (q (w 0x1ebc0e780aa82af 0xe403740ab82ae 0x78418782510492 0x26c433c8821055a) (w 0x214c055883b12ea 0x1f840ff85890b7e 0x21c04a87730236 0x1c02037c627101e))))) (q (q (q (q (w 0x1bc2b940958016 0x21c46b406f810e 0x2ac2d288368157 0x1be037857b1096) (w 0x30416084b7015d 0x7243d7411b81fe 0xf1c28988c50ee6 0x12cc26941578792)) (q (w 0x211c0558b9682d7 0x15ac087406f80de 0x504463883e8157 0x1e4c41d80b9046a) (w 0x68c1e385410a72 0x2eba0a0cbb1101e 0x19e441f88530e16 0x72403587af15d6))) (q (q (w 0x2ac41081410ee6 0x16b441b884b0fc2 0x148404385ab0b42 0x2ae407806f0ad6) (w 0x17ac14389811201 0x189c42885bf0bea 0x1bc2b580ab108e 0x1b1c50841419762)) (q (w 0x2b842ec86090c1e 0x17d42f985c31132 0xafc19a417d90a2 0xed414f83af13c6) (w 0x5f442883b70542 0x211c0a088210c4e 0x1bc03b856b0156 0x5060058bc08157)))) (q (q (q (w 0xa741248289077d 0x7fc1878b670d8e 0x126c41b85af0fc2 0x2ac04388510aee) (w 0x6162df8af082fb 0x25624688510129 0x2520e6c52d1761 0x21c2bb409588c2)) (q (w 0x20840e680950156 0x17aa0bec06f02fa 0x2542bb41e18ba2 0xefa0e6c1cd03e7) (w 0xc3c52c82359132 0x208409c8851055a 0x2ac0be8847039a 0x502037c06f010e))) (q (q (w 0x41c20640ab90a2 0x50603088228273 0x266a0bec1071205 0x15ec2c641cd8966) (w 0xa062d58a1484d3 0x2bac41f81570aed 0x16843f0884b00d6 0x11e424d88470b5a)) (q (w 0xfca0abc281106e 0x7c21880e5128a 0x212c41f8aeb080a 0x211c3b985a10a26) (w 0x20dc23c849b02ae 0xcdc32888530502 0x229c39782cf0c72 0x130c38486ff0d22)))))))) (q (q (q (q (q (q (q (w 0xf141e483c70162 0x20ec3fd82b70796 0xfcc0d189fc81cb 0x1240318431024e) (w 0x144c41f8aeb080a 0x1c2435081570ee6 0xf141e483c70986 0x1f842d0884b1076)) (q (w 0x126c23c88470b5a 0x61a0abc281106e 0x1e4c1dbc1d30a82 0xf0e05e80bf0ee6) (w 0x1bfc453808d02ad 0xf141e483c30986 0x20ec3fd82b700ee 0x203c043806f01ca))) (q (q (w 0xf245bc84c2811b 0x15042b940e5878a 0x2fc3b9879303a6 0x23419b80e5017a) (w 0x1fec40782b7010e 0x7ca046c83b00de 0x1e4c0ef85730a5e 0x55e05e80bf0ee6)) (q (w 0x39437f86510e5d 0x19e441081570986 0xf141e4808d10a6 0x203c15b80870796) (w 0x23641d806f0ff6 0x19e4058874110a5 0x3b4366869f0242 0x1dcc41087af163e)))) (q (q (q (w 0x68c0e981d9038a 0xadc043853b0ae6 0x23403787fb101e 0x7ce323851e82af) (w 0x23403b83c38962 0x2ac24b856e80ef 0x1de043807714be 0x1ebc26280b706e1)) (q (w 0x3540e783730ee6 0x20842eb85770ce2 0x214c05586790686 0x14e42958537012a) (w 0x203c15b808700ee 0x1e4c046806f0ff6 0x11dc338406f82ae 0x21e200843080ef))) (q (q (w 0x15da046c5fd0d95 0x12d4393409583be 0x55e19f82cc81ab 0x11e219fc4b70a99) (w 0x231c5b643718c82 0x1b4c2d083451096 0x20fc3778837108e 0xc84140847904c6)) (q (w 0x1cbc19b89a916ea 0x39433d8691114e 0x2f40aa87090dfe 0xf141e482b7109e) (w 0x19dc42984410796 0x3960378843101e 0x18bc3f0830f1671 0x20fc2108aad13be))))) (q (q (q (q (w 0x188c42882e506ae 0x19dc42980e50ff6 0x3960378843101e 0x20820aac06f1759) (w 0x2ee2072c15501ca 0x14c42e380ab1132 0x21441c389010a86 0x122c2f941558c42)) (q (w 0x3940aa883a8503 0x2084428885316fe 0x19ec03788430cee 0x10c2072c06f1086) (w 0x5561ff848b07c6 0x139a172c5db0bd9 0x10542724321820e 0x160c2a7844f068b))) (q (q (w 0x103603b85f08797 0x22642e389931715 0x1f8418a82ad0772 0x214423c88470b5a) (w 0x19ec41080e50ee6 0x210c33b88530c82 0x1bc18e40e580de 0x20845bf80e4863b)) (q (w 0x1bc42188510cf6 0x13d4499406f863a 0xf8c5ab40e581a6 0x108625a84e8863b) (w 0x161a220c4b71185 0x187c59c44c58c2e 0x2084429830b070a 0x1bc428867b0cee)))) (q (q (q (w 0x163413e8586898f 0x10ea13ec6050c2e 0x18c4263451d8936 0xb0c50244c780de) (w 0xefc598829f055a 0x1bc4288631070a 0x30e06181cc8a9b 0x15322b6c61f11f1)) (q (w 0x153603781df0616 0x14b433585d70155 0x19042df865d0a7a 0x208433c88530c3e) (w 0x18c426388430a9a 0x187c0af40ab80de 0x19dc33d88f082bf 0x1684037884b0c6a))) (q (q (w 0xbe2263c0ab108e 0x1ac21d4571870a 0x16b441b87e10936 0x210c05588470b56) (w 0x1534410463f898e 0x153626388430cf2 0x1a7629c8621099d 0x18fa35dc5391181)) (q (w 0x211c26388431732 0x18c456f463f8156 0xbfe11282fe8d93 0x1b4e069862905c1) (w 0x1bb6011802b0289 0x19742e3894f14a5 0x210c31886410a72 0x188403788510cf6)))))) (q (q (q (q (q (w 0x2402377c54d10a6 0xa34522825f04d6 0x271c17e82f90586 0x20841858631070a) (w 0x188403788510dde 0x2b12135c54d10a6 0x20e41f2883707da 0x9ae31f806f04d6)) (q (w 0xb822a6c29104bd 0x1bbe31381ff0182 0x2d72379c26704a1 0xb82380c5c3054e) (w 0x1fec42982bd0c46 0x1e4c26180bf16ee 0x52438681d311ee 0x2b04011802b09c2))) (q (q (w 0x41407e8839107e 0xf241e380e70212 0x20ec31f806f078a 0x131c421850304d6) (w 0x117c232856e878b 0x140c1e286ed07e6 0x2ac13584c71086 0x2e5c423426b8c7e)) (q (w 0x82a135c0ab04d6 0x2ac423426f84de 0x9ac18687e10b5a 0x18c44e740ab80de) (w 0xf1605e88b084d7 0x131e222848d1621 0x11e42f682a11489 0x22ec176463f8b7e)))) (q (q (q (w 0x1c00686f88e17 0x2832387c86f0016 0x253c51b47558722 0x2c3a3bac631054e) (w 0x18cc27384e9081e 0x7fc15f82dc8f27 0x1fee14d890a8f5f 0x260c2ea829d0bd9)) (q (w 0xa74127480f8cc6 0x18d417d48218442 0x11ec01d84189047 0x166241bc4310876) (w 0x18d44c348398c5a 0x167e316859e9077 0xb4105483d8ba2 0x944141824c907f))) (q (q (w 0x2a3a425c98105b2 0x34396484f839e 0x21463c180070016 0x21be25980c90d15) (w 0x231629684b512b9 0xbaa463c94f1651 0x229c45480f31176 0x9cc192825e9193)) (q (w 0x2dc246ec6610cba 0x189418e48f1834a 0x23e6317814e863b 0x240e03585010291) (w 0x69a47fc53711fd 0xeec4f88a270c2a 0x69e318830b070a 0x55e0f381eb02ad))))) (q (q (q (q (w 0x15c02f893b0db1 0x24ce1fa84e29217 0x24f631480db1431 0x1f4249fc4f31609) (w 0x19ec3e249418cee 0x30406786d892bb 0x261633c87d892cb 0x4524c3c5ab0f95)) (q (w 0x1b524dac223014a 0x8a44fa49b78a02 0x278e2e88a28939f 0x282a4fac9ff0fa1) (w 0x15ec55f49fd83be 0x1f144fe87d093ff 0x27f63eb86790cee 0x1f5c33c86c90fb1))) (q (q (w 0x281455487c4940b 0x7fc2df8b4e940b 0x16ac2d287d30faa 0xdcc5394a078c46) (w 0x186c1704a0b85d2 0x26044b28b6e941b 0x1ac41087570876 0x16843e587d50936)) (q (w 0x284631187d70b56 0x288450e806b1095 0x16fc50385890f96 0x1f4c0ff86230fae) (w 0x26045b7484b9422 0x17ac4b285870baa 0x126c2bd87570b7e 0x16b43e587d50fa6)))) (q (q (q (w 0x212c3df85af0b4e 0x1b623abc6230fae 0x212e003800b001a 0x7760ee84a10aed) (w 0x8142ea818504bd 0x16fc2c485eb05aa 0x1f543e9849b0af6 0x16bc2d385ad0f96)) (q (w 0x1f5c3ab83130f7e 0x281c3df47578c46 0x28463e58a078b5e 0x1f3a3abc7570a06) (w 0x7a450582ed01e6 0x15a43d24a1583d6 0x48445880ed0f9e 0xd8c3c481b70172))) (q (q (w 0x1b3434f87d70c82 0x1f0c3ab8769142a 0x16c5284569940a 0x3243df87d50db2) (w 0x1f4c52185ad0b42 0x188c18e84af127e 0x15ba49fc4fd0a72 0x1f3427e849b0a72)) (q (w 0x1b2a2b4ca110ad2 0xbb43e983d500f2 0x184c0798b590d3a 0x24fc49685bd0f9e) (w 0x7a429c8b5b09fa 0x188c0f681e703d6 0x28143e187570ed2 0x1f2c2b487c506ae))))))) (q (q (q (q (q (w 0x15342f94079940e 0x1fec24d85c70772 0x1f5c2d687bf061e 0xd5c3318a070f96) (w 0x1f14311892d0c8a 0x16fc3e9454d8ad2 0x1f141ab86630a9a 0xa845ae454d8ad2)) (q (w 0x19142c4820504be 0x1f5c2df865f0c22 0x15a43e283570c46 0x1e92496ca070f96) (w 0x68c0e7837314f2 0xc3c1568b670772 0x24b43e985ad0f7e 0x14842a087890172))) (q (q (w 0xd5c03c87cd0a9a 0x28143e185690f8a 0xbb203cc7570ed2 0x8144be454d81e6) (w 0x1d5e0e383ba8ad3 0x24b625784f31335 0x11e43df85ad0fa5 0x19ec3e28357061e)) (q (w 0x24fe03c87d10c82 0x28162e8862d138d 0xee423c82ad15fd 0x24fc31187d706ae) (w 0x257432087d713be 0x1f5203cc0790fa2 0x119c1f7493f8b4e 0x7ac25285fc92bb)))) (q (q (q (w 0x165c3ea45fd83da 0x2612503c5cf0ba2 0x2594485498580f2 0x1b1c3d7825e9217) (w 0x9242c482210b86 0x189c2bd830f03fe 0x16bc3e987bf055a 0x26143e287d70b56)) (q (w 0x77c069890292cb 0x28462e8899e9207 0x1f643eb867713e9 0x1f2c4c287c500f2) (w 0x12cc51d496592ca 0x189c1a387ae93eb 0x6d40934a15861e 0x189c02b890a9433))) (q (q (w 0x242e4c287c5061e 0x24ec5108a1b0db1 0x92412880390c4e 0xc3c3eb8a150ff6) (w 0x24ee0ff89850f8a 0x162c4f285bd1659 0x1a6c1ea88f70e7e 0x1d340da812714da)) (q (w 0x149c2d287cb00d2 0x31416e8789066e 0x1b6416080c90f9a 0x1da449d80b1003e) (w 0x92402480391216 0x7fc50a87fb04a2 0x1e43ec87d7061e 0x25943ea89850f8a))))) (q (q (q (q (w 0x13ec0be40798c4e 0x5f62d387be818b 0x1e64b287d500f2 0x1e439fc5a10fa5) (w 0x27ea03cc9650faa 0x2cfc52c86c71132 0x24ee18589fc9217 0x55e03c81570f81)) (q (w 0x259631283e309ad 0xb32140c5d70501 0x126c4b146518ca2 0x279617687c2930b) (w 0x166c24682270825 0x174459885f31072 0x15ec33c87c50c5a 0x16ac3ea87bf0fa6))) (q (q (w 0x1f5c3e585a50b5e 0x27ee33b87d109b6 0x20dc2d083e30fa5 0x1efa4fec5d10faa) (w 0x17cc1568b31127e 0x1f5c33c87c513fa 0x1f4424d87cd09b6 0x27ec27e89fb0cee)) (q (w 0x24fe3e686770fa2 0x15360f581e90a99 0x1f444c2c5031309 0xbb407b87a50cee) (w 0x27ee4fd81eb03d2 0x1b2c4a186510bf9 0x1f040f381eb13f6 0xbea2fec93f00f2)))) (q (w 0xcdc49d46518586 0x7ac0ab82cd0f8a 0x1f0c03c87c103ce 0x69c3e241578bfa) (w 0x19dc3c4867912ae 0x55c3628707148e 0x129403c87c10fae 0x55e49f85fd0f86)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(14,515044718053547161499015979150),(55,1491011),(57,25942836127355921462632720756362311845709443399697),(59,14027448510),(60,1482787),(67,8523368653936427344068),(68,1387141674270367764),(70,1400686560898859058),(74,1013428677374386329),(77,129660319644891343849947155),(79,139104731127967),(85,1253443),(97,8449581680389965160595),(98,118210990121095),(101,9002880402216092672153),(106,1108005919353659527),(111,954848893111279751),(113,129756332302505),(114,9003002018100078354585),(116,1396149973036507155),(135,127007553233065),(139,963870386419859607),(140,70729281719427358610686111),(141,968373436022988947),(143,227806659927586938473215590408),(148,9334921797191528063129),(156,972895730904801415),(160,8449622214435878936709),(166,8707800057628622971040),(167,1108005919353659590),(170,8449581681490282537161),(171,84121028845603),(172,68010047216058627024666772),(173,1013430876934512793),(175,16980418780),(181,9003002018649833898131),(185,1139544860909002940),(189,139103590424749),(190,11275132963),(194,1139544861512794299),(206,7121159369465303056526),(208,1013428677710028960),(225,869298093987979421),(229,65289115531152180200521876),(230,8449581680389965119635),(238,123709554892945),(240,15839584464),(248,139103321890973),(249,120960977617050),(250,10773348923201055662084),(266,1013428677709660317),(269,10847144907794660253702),(282,8633945522391034986656),(298,262462633466178950501803245598),(301,1071976571437711533),(308,1099005318040944804),(309,137454926880927),(311,810740302977540228),(318,8449559153044570308740),(319,7969952819276588228756),(320,13893181616),(335,128655813984433),(340,2015467),(355,9076897086833086128275),(365,846777897163456660),(370,129756265054383),(372,170428463505443),(380,855785096552431766),(383,74357461130824696754151574),(384,106115154485398),(386,1139516820879220900),(398,8449599696438682099913),(399,869298093987987519),(400,972895730300821639),(408,1544768760739938326),(409,1013430876397641885),(415,8523368657784314970259),(418,609136020532996765652872659078),(422,1053946228801650845),(431,7084401004151520624668),(432,16980025517),(433,1139548159779184797),(437,1135012671898681500),(438,76171587766038935874273428),(440,16980418748),(446,1053948428495978655),(451,139104597278908),(455,8634116659177344802952),(467,9335106449725059424416),(475,76472859972221516542845076),(481,120960977641626),(482,84628017489329076144701465),(485,188591260563660391971849729519568700899147969467678854),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(493,11953940561512800755716),(503,954875284611965060),(504,1026932878649892996),(505,1026937276964839556),(510,12027736546106405347334),(518,1071986467579347120),(520,1035945575865450695),(521,963883583378350214),(522,1035941177416278150),(523,1035945575462789254),(524,1035945575865442438),(528,1108005919353659542),(544,118761685434515),(545,15053020595190753755202),(547,112709740839044),(550,113809252466820),(553,120406322233476),(555,70730683699002957085638806),(558,130567973429475023482552332),(572,139105000005820),(575,15436906723),(578,8523368650087397916807),(595,1531274456948449348),(596,2150145892881844370974053398265860),(605,981902380739747986),(610,1099008066820137156),(611,1135035764260479183),(613,65289410679062857111486612),(616,990910679573102740),(620,139105000005852),(622,12618036870511105556559),(627,118761685827734),(630,1013428127551529110),(648,1531276106215890964),(649,12617964804669589348377),(654,1013428676904648840),(678,1396163716931936281),(681,1135030266232471708),(682,1540282755446382614),(692,1139536614974202029),(694,139103590695108),(696,869295895434543254),(702,1135037413527748780),(705,9002984002601856114836),(709,129757741613220),(711,26296534923593984560586772),(719,130857387475110),(732,972891882211819653),(742,968391031027835033),(799,9335178532061464797377),(805,74357940935341591244529842),(808,9076653871010986516646),(817,139104060407996),(818,12618009843414641926169),(824,1949886),(825,8486322015906839584791),(831,2028429149014349121198275170451460),(832,1878051627853299732),(833,14499618255385133416482),(834,139102516682909),(835,14942159955973048942596),(836,15089733908562725355524),(837,7748447747163028619411),(838,12544222866021097381908),(839,5111771402567281864138860839272596),(840,3547445),(841,2287643992259098345492),(842,3350793),(843,14352044320389790793794),(846,9335065929974743187652),(847,3514649),(848,3547417),(849,3219739),(850,3350811),(851,833250047998459944),(852,3547421),(853,3514655),(854,3547423),(858,14499618272979467206722),(859,122407650373614628820762655),(860,14905446625006743552034),(861,139104060448981),(862,128452353245149422426816524),(864,2531609),(865,3121461),(867,1053948428361834670),(868,139103925887157),(871,3547447),(872,1040450275608510671),(873,7859141737249454194841),(874,7969952822025367494789),(875,3350847),(876,80273342496803),(878,160950945671151468505186172948),(879,3285317),(880,4949472499566187942209211931459716),(881,2150183033198643116711202311913476),(882,3285329),(883,3318087),(884,1013430876733186201),(885,8302025742199402438809),(886,7969880750134456926341),(887,69217792390006045798506643),(888,756685010740740136),(889,6973698017312745226376),(890,1026900988382969956),(891,900800198816596040),(892,954843394345042004),(893,864771401797632064),(894,1134987379439861884),(896,1031448023216267433),(897,12581242475300793319484),(899,3514709),(901,103374594981762691779313686),(903,981901280825409620),(904,3514711),(910,963850593599782998),(914,819735405523927094),(915,1108004270019068039),(916,3383655),(917,1035908187637710950),(918,684627416702812184),(919,1860053722890649650),(920,1008886589873487968),(921,1396149973036736550),(922,833265441161150488),(923,810728206269186100),(924,657604719426961424),(925,9335043413626075128008),(926,76473192036146037067686053),(927,15301664803),(928,1139534415280119956),(929,869298094524981415),(930,7084373967159050666048),(938,9224218816401206665373),(939,7121298999747529662617),(954,8781704122015744901289),(969,1040450275608019076),(970,1134992872366907445),(983,73752924452057685264081065),(995,8449478083853298245780),(996,15302459433),(1009,8449581680390435315848),(1021,1053948428160475305),(1022,8449622214436684636296),(1031,76473266007797407371567261),(1032,604183654732200676539210301577),(1040,1040432680737775752),(1041,8523251547150365376678),(1051,72241804197143180798927044),(1052,130857387704518),(1053,75566866777478066511241399),(1054,15503769766),(1055,887308094182588581),(1056,1040455772025577641),(1058,604183958513321708272353575044),(1060,626466878999079603339101806748),(1061,1053962173398220835),(1062,623990997887383082222459519124),(1063,1013416031648350367),(1064,981897982155882520),(1066,130857253478605),(1079,959366236768223379),(1084,981902380337037398),(1100,128655814025388),(1101,1265563178176659478),(1102,3579060201952221798408),(1103,11363577188362450542617),(1104,73751596286481079238598804),(1105,139102986346669),(1106,118761685926086),(1107,3383639),(1108,3383607),(1109,18740379517029239962648584),(1110,18740379584583234373206036),(1111,25691961310803128658108438),(1112,10330568524683647590420),(1113,1949907),(1114,9335178535360200933549),(1115,1071983720075550921),(1116,2810137),(1117,1540282755446104086),(1118,1396149973036736534),(1119,11437373172956055117855),(1120,139104060408021),(1121,118761685926038),(1122,1139534415481462938),(1123,1139541563313414316),(1124,15237433991081979469849),(1125,11363464594523139842073),(1126,1035932930072174726),(1127,1067452076055625780),(1128,1067469668241670228),(1129,972895730301067411),(1130,8117540287063797440665),(1131,123709823844553),(1132,139102986404021),(1133,139102986444981),(1134,76473782561669116780339374),(1135,7969862734086948462728),(1136,128658364006559),(1137,977365238222061640),(1138,118761685950614),(1139,977365238222078024),(1140,64987179143083960426365063),(1141,9298285048309339881502),(1142,2548021),(1143,16779108542),(1144,10330415389101976133654),(1145,139103724642487),(1146,828762948696793238),(1147,3416405),(1148,120411020517574),(1149,8006751703236677795904),(1150,833201119059836952),(1151,73752777004220180550230217),(1152,139104597409980),(1153,557137400394776016234699104409),(1154,125359358795872),(1155,75867068878839691840135316),(1156,9113790554088039424148),(1157,1053948428026290336),(1158,6825997952931338715164),(1159,869298094524932256),(1160,1013430876934578336),(1161,8006589573650897764380),(1162,1387138925356941332),(1163,139103590645948),(1164,139104060145843),(1165,131407344517292),(1166,16040542380),(1167,9335178535360133603504),(1168,9002970478057333629075),(1169,869299194305118377),(1170,968384434159108228),(1171,15839133871),(1172,139103590285487),(1173,1139548159443902652),(1174,1031442526463664276),(1175,123709823836361),(1176,869295894964723865),(1177,1540340480276619286),(1178,8633904989444767056022),(1179,139104798605500),(1180,8633945524590595145900),(1182,7859141737249454235781),(1183,68725315895331),(1184,15033409571),(1185,3416373),(1186,139101979771037),(1187,2793781),(1188,25692699239112873404039188),(1189,139102516584605),(1190,7010591510958125162646),(1191,128655679742124),(1192,7895931627206777421888),(1193,869295894495002760),(1194,8449478081654274990216),(1195,725165861937872960),(1196,9335065929974742769817),(1197,7121235938906178003079),(1198,1067469673342738564),(1199,1139534415280079053),(1200,139104194699440),(1201,1013428677374107801),(1202,8449599694789079015572),(1203,8523301086745796616327),(1204,130855844028613),(1205,1126020867819806867),(1206,828757450534715528),(1207,869294245496037512),(1208,139102180974761),(1209,2287643992258964013076),(1210,1031448573777617060),(1211,1071957877995151496),(1212,869295894495019144),(1213,9334921797191997825177),(1214,1139536614974136484),(1215,16980558062),(1216,1139539361270243502),(1217,1139539361270186141),(1218,123708548309145),(1219,13422600227),(1220,1400667318371532822),(1221,1053942930132549804),(1222,12544222866021097578525),(1223,7121289991998519304352),(1224,869299193499615293),(1225,15839584432),(1226,15973613741),(1227,9298230998519091167436),(1228,16845750444),(1229,8449581680390569533588),(1230,810733700538114069),(1231,9298230998519090905260),(1232,10330361346455935041553),(1233,9335160492370966266014),(1234,869298094525046960),(1235,8634116660276118233255),(1236,11363577185613537116185),(1237,990912328638914717),(1238,9002839869819446468756),(1239,1387155418031349785),(1240,1031448573777313925),(1241,2793753),(1242,529893651406141811864989008023),(1243,7859258841835083341957),(1244,26297272838392927807021076),(1245,1139528917520589001),(1246,27808430166941764950343700),(1247,73752887558569537844977832),(1248,1531332181376016466),(1249,9224227824150620070042),(1250,11437373174605322436639),(1251,139104731644094),(1252,6715326459403781218327),(1253,1396146124611698710),(1254,7969952822025031950489),(1255,9076870067985376010415),(1256,8449599696438547349637),(1257,135255903658143),(1258,1108009217821417622),(1259,65289410679062857581273236),(1260,7084252354570109820981),(1261,5111771392894879038909064716451988),(1262,15973589168),(1263,1139539361538760885),(1264,6715317451105014849557),(1265,127008694149296),(1266,11437801008322444550166),(1267,70729281750956954652770452),(1268,137455463833783),(1269,137453383458999),(1270,3468402264857574031380),(1271,869298644079460476),(1272,1053948428361777309),(1273,8301904131263823216797),(1274,65289853477490068022427795),(1275,1535775307192647702),(1276,604180027954741832651149353093),(1279,127008962699465),(1280,123709555335328),(1281,1013430327178428573),(1282,16980435134),(1283,13208945170967748198435),(1284,75564874317425281745617030),(1285,1396254987134623779),(1286,9002961468658854166676),(1287,846777897163235461),(1288,9298212982471313981612),(1289,15436677161),(1290,1031430430090764457),(1291,9224471044921998409852),(1292,10330307299411780313096),(1294,1022420481855627428),(1295,15973769406),(1296,1022418282630906004),(1297,125357748830262),(1298,1126035159524974767),(1300,130856984846512),(1301,9298023808193663434908),(1302,8449437547608159715461),(1303,130856984895664),(1304,8523251547150365401238),(1305,963870386419851397),(1306,74357940935336641697374386),(1308,7859218307238809895077),(1310,1013428676904665224),(1311,70730462351584870983368863),(1312,12544348967910376710164),(1313,76473561115161943271424148),(1314,1139539361538744494),(1315,12544348966810663952413),(1316,1135011022027219100),(1317,125358554284116),(1318,1108016365720871110),(1319,73752444949314401467441285),(1321,16510337196),(1323,9297978755151536250903),(1324,869295895300382880),(1325,1108014162871943327),(1326,7896021713497137275014),(1327,123709823844559),(1328,125357748813876),(1329,138553767559292),(1330,1040457420756091049),(1331,869295894964854944),(1332,7121271975400449630368),(1333,9002857885867424759941),(1335,16980558014),(1337,16980304062),(1338,106115690315806),(1339,1396161518378606614),(1340,227806659189820762165157765140),(1341,1139544860908814523),(1342,139102650900639),(1343,887303695062114436),(1345,1067478469435760805),(1346,9335160515461180227765),(1347,972895731106570441),(1349,981897982156210240),(1350,1531345375045763092),(1352,11437260579116744433689),(1354,1139544860976062652),(1356,972891332455989384),(1357,127008023158985),(1358,9002880406064719110292),(1359,1108003720128962710),(1360,16980435159),(1361,139104731193503),(1362,1139542110049312935),(1363,1107991623957455029),(1364,12953510069),(1365,869298093987979409),(1367,869298644079050780),(1368,16778977470),(1369,139104127295679),(1370,1139544859096899772),(1371,15503851696),(1372,1892542),(1373,134702322122836),(1375,127008761372873),(1377,8634103167071704154212),(1379,76170185763930494244798588),(1380,1040449724912951465),(1381,9261364504478491115668),(1382,116561118240852),(1383,1556655),(1384,16913006689),(1386,16980558031),(1387,70730204196258027646017668),(1388,1108012517094252719),(1389,125358687567913),(1392,135255635271852),(1393,1108016365921902769),(1394,869299194304913553),(1395,15503827120),(1396,1108014166697418945),(1398,604183655912936430039030988932),(1399,604183655912936430039031259283),(1402,76473782561669114498556078),(1403,70730204155725630730969234),(1404,70730573144651400432124101),(1405,135251675676831),(1406,227806659189820762165157797913),(1409,7859209291241918349444),(1411,68916741666347340694356100),(1414,73752444949314404689027219),(1417,137455463809199),(1418,16980287693),(1419,137455463686303),(1420,7895918079571503816727),(1424,1067478469435760772),(1425,569507430690105025281710424198),(1426,981886983952621719),(1432,128658364178609),(1434,125908041703600),(1435,9076770979996205768857),(1436,76473634987716525291978936),(1438,7785431306752970793092),(1440,12617996332616766644255),(1441,126457260343336),(1442,7969822190145161560199),(1443,73752924488084832814137492),(1444,9003002020299101733012),(1445,7121298999747529646233),(1446,1099004218327867565),(1447,1099008066954502308),(1448,9076770979996407218326),(1452,73752924618709015365042377),(1454,129757473218736),(1455,1013430876934627529),(1456,123709555286176),(1457,123709488177312),(1459,869298094323605664),(1460,75566940623003906559590578),(1461,9003002018649834406021),(1463,73751743860435318383739014),(1468,1535760461839351828),(1469,29319587441475446460792861),(1480,73752924452054386326446228),(1482,123709823385745),(1486,1108012517094449353),(1487,127008761307337),(1490,8449455562006065258644),(1491,2048231),(1498,1139540463600836777),(1500,1695934),(1507,11363577188362316300317),(1508,8449437547607555735699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970120,get4 s1970120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc383864f0981 0x2f44d786bf0d8a 0x24fc25281570ed2 0x1e43e081ed03d6) (w 0x19ec47987c482af 0xe543ba85f2834f 0x126c3eb8a050ba2 0x1f2c3ea81a70fa2)) (q (w 0x55c3ec85ab0b42 0x17f6454854d0f86 0x18e43ec84d90fa5 0x17f42d687be8c9f) (w 0x2f426085210c9e 0x7b40f5872f02ae 0x17f625280790f82 0x19742c385211381))) (q (q (w 0x1f5430f85bf0af6 0x1dd62d685a70fa6 0x23ce3e1837305d1 0x18e40ab87750fb1) (w 0x12940f681eb0e5e 0x1f0c1cf87329277 0x7a418a830d0f8a 0x1f1249fc0790f82)) (q (w 0xcdc1b9839f1696 0x7444c787fa9383 0x1e224c7c7d712f6 0x1e43e0898d0252) (w 0x23cc1dd49fb862a 0x23ce18a835d131e 0x1f2c488c5031221 0x193c50dc5ab13fb)))) (q (q (q (w 0x1e2405f84c10a42 0x27ec3e881df11e6 0x23ce3ec80790f82 0x147603585030a39) (w 0xf5432785ab0f96 0x193e26084c30a42 0x1f543e985bf101d 0x24443e585a50b56)) (q (w 0x2fc3c481d30a82 0x1f1433d87d10c9e 0x1f5c49d87bf11e6 0x1cbc45481570fb2) (w 0x1e43e081ed03d6 0x17f62fe8769094a 0x150426080bf0f11 0x193e03c87c10a42))) (q (q (w 0x1412479c50313ad 0x14160a1813f00d6 0x27ec3df86410ee9 0x24462d789fc8eeb) (w 0x25ec1dd832f0ff5 0x61c48887bf062a 0x7443ba87d10c9e 0x286c3e941878fae)) (q (w 0x190423c864f03a6 0x1f12327c67b0fa2 0x1e2432780b1030e 0xb343b480bf066e) (w 0x17f435f89af05a2 0x55c3ec81e703d6 0x61e03c87c1094a 0x17f62d684790fa5))))) (q (q (q (q (w 0x74c47989870fa5 0x1f1433d87d108f2 0x270417487c3131e 0x1e242fe87bf127e) (w 0x1da405880bf066e 0x7ac4d782d1059a 0x18e403c87c103ce 0x1bfc36786910e5e)) (q (w 0x7b40f581870e12 0x61e25281570fb2 0xcdc3c485410cc1 0x7ac16882cd017e) (w 0x17f603c87c103ce 0x18e633085470f11 0x1982327c3150ead 0x13fc4ac47578a8e))) (q (q (w 0x55c3ec867b0fa2 0x3dc3d281870f9a 0x1dd60f581e905da 0x11e43d2c5d91489) (w 0x18fe3eb86410c7e 0x1f643ba88f38f8a 0x28143ea477582ae 0x1dd43e985a11223)) (q (w 0xba41b981570fb2 0x5cc52142e98ed2 0x5ce31084ff0a72 0x171c2d088991221) (w 0x1f1431f89010fa6 0x5cc3e887758cf6 0x245416680b1066e 0x7ac17486cb1286)))) (q (q (q (w 0x1f3431081e70fae 0x1f040ab87d9030e 0x2ce2174c76900f2 0x1f141858631070a) (w 0x1884488c7d70cf6 0x55c3ec81870f9a 0x24ee17487c30ed2 0x1e2419e815b0f89)) (q (w 0x1f0419b8173019a 0x56e29c84ff00f2 0x2304139894f14dd 0x18843eb8631070e) (w 0x24ec3e881738a72 0x61c3e681570fb2 0x273a174c2e90f86 0x5cc3e1493b8c6a))) (q (q (w 0xb3435f88a90a9a 0x7ac29c8387066e 0x61c3e6862103ce 0x1e43e081570fb2) (w 0x16843ea417385d2 0x271c31f85d10fa6 0x1f0c3e28631070a 0x1afc454854d0cf6)) (q (w 0x1f4417481570fb2 0xcdc31c417382e6 0x5cc16882cd016e 0x79c0f582e90c82) (w 0x1f640c387cd0c42 0x55e03c87c102ae 0x13020b9c9110fa1 0x74c2b94187928e)))))) (q (q (q (q (q (w 0x15363eb884a85d3 0x1f3c2d08abf0fa9 0x4244f2463982ae 0x18e43e5484b81ce) (w 0x187c3e986030b56 0xf9c03084368c73 0xcfe07f833e927f 0x24fc19f83210db1)) (q (w 0xcfe0ab87cf080a 0x1f3c0f581e91095 0x184c27446d982ae 0x56c3e685fd0c12) (w 0x79c16681570f9e 0x18260f580790f82 0x16bc3e9833f0f95 0x77c0b9433f8b5a))) (q (q (w 0x18e43eb830b074e 0xe9e1b98a0482e7 0x2c40a2805f0f25 0x1efc18a83a70d26) (w 0x1f040f381e9067e 0x1f0c0ab87cf00f2 0x18fc1f8433f82e6 0x17c25784d50b06)) (q (w 0x2fc0a287cd00d6 0x1f3c03c87c10162 0x25ec3c4863902ae 0x2ce21d3c315055a) (w 0xe9c34983730c5e 0x79c3eb81e9062a 0x55c3e780790f82 0x5ce0b987c30c72)))) (q (q (q (w 0xdcc0ab8a730f9d 0x1f540b9817c874f 0x19ec3e84173867e 0x1ccc36589430c12) (w 0x5f603c87c103d2 0xfd43358729140d 0x190430484e70d7e 0x1f0c31b89110fa2)) (q (w 0x1f3c0f681e902fa 0x5cc3e2863902ae 0x1f5c3ba4173874e 0x1e2459283b682fb) (w 0x17f405f86450c86 0x5f43e8815b0f9a 0xb4416680b1066e 0x40c36c86cb1286))) (q (q (w 0x79c0f5863902e6 0x1e43e081570f9e 0x18fc2d587d282b7 0x13e43e8867b0f8a) (w 0x1f3c0ad84fb0f96 0x18843ab415b82ae 0xb344d783370f9a 0x1e43e081e703d6)) (q (w 0x1f2c56487be82e7 0x55c3e785ab0b5a 0x260c2e3866282fb 0x15045398395129e) (w 0xcfe0ab87cf0fae 0x1f143ea863f0e7d 0xcfc3e8867b034e 0x282c4768172834f))))) (q (q (q (q (w 0x1f3c0d387c30c82 0x5ce0ad876902ae 0x2d742cb841f0f95 0xa5c2e885c70faa) (w 0xcf40db81270dba 0x1f0c4f5894f0f8a 0x19ac1b985cf0d26 0x7b43eb81e914de)) (q (w 0x1b1434f86bf0e52 0x5cc3c480b705a2 0x1f040f5815b0ed2 0x1f3c31781e700f2) (w 0x264a0d3c64102ae 0x16ac3ea87d30b7e 0x1d343df82af0b4a 0x6e4093804f00a2))) (q (q (w 0x7ac16886c50d3e 0x5cc3c480b703ce 0x69c3e880790f82 0x1f0a028c15b0ed2) (w 0xdcc3e9869302fa 0x1f3c0f48a0513fe 0x2dc02887cb02ae 0x1e43e081730f12)) (q (w 0x1460ad876903ce 0x16843e9867b11e5 0x69c3e880510faa 0x56e1ae894480a3) (w 0x19e4028c0510fb1 0x19ac2e8841482e7 0x153432388f901aa 0x5f62bb8a01092e)))) (q (q (q (w 0x1f440ef84f916c6 0x5cc3e280510cee 0x69e0ab87cf0c5e 0x1f3c5b1862f02f9) (w 0xdcc349417d82ae 0x7a44f5866f0f86 0x18bc03c87c103ce 0x16220f5c1570f9e)) (q (w 0x170c15583bd04da 0x1f3c31787d715c2 0x7b60b987c502ae 0xdcc1c286930f85) (w 0x7ac300861103da 0x1f3405e85ab0fa6 0x2d8c3e5817d09e2 0x55c3e781e703d2))) (q (q (w 0x69c3b481730f8a 0x1444a080790f82 0x55c55887ce82fb 0x1e240ec894083d7) (w 0xe143e18693016e 0x1f040f381e906e6 0x17242fa407980f2 0x19c42eb854d092e)) (q (w 0x55c3e7862f15c2 0x7ac324829f0c8e 0x69c3b4817d00f2 0x5cc3e287d700a2) (w 0x1dca028c0511282 0x13cc18e40798156 0x30e28080c28157 0x1ff2072c62901c9))))))) (q (q (q (q (q (q (w 0xac4555415789fa 0x5f63128b5882e7 0x5020c2c61f0309 0x13cc0aa41418a06) (w 0x69e31387ae82ab 0x1cea0f3c3130ddd 0x19041b641e98a62 0x7b63148aee83d7)) (q (w 0x131a18ec4f716bd 0x18b4574433f88a2 0xe563118af486db 0x7b20f3c2c103cd) (w 0x112c1b641ed8966 0x10dc0158b0686db 0x169c2d68886874f 0xc160fb8304876f))) (q (q (w 0x2d0a20fc00d15ed 0x177433544c79426 0x19fa2a6c6010bfe 0x251c169458380a2) (w 0x148419b84c10b2f 0x198a2e7c65d0cbe 0x229c38545fd88ce 0x126c28446099152)) (q (w 0x2a8a31cc5730aea 0x22e42aa463f8c62 0x15c1e8467f8242 0x1b6630d80211022) (w 0x2b0a36ec0f30245 0x13f42b746ef9116 0x88c126470b8936 0x1c642ae472980ae)))) (q (q (q (w 0x2c0a39dc6b50e67 0x1094269473f81b6 0x13ba212c73f09ae 0x12fa3a6c62f096a) (w 0x1a242c184430a46 0xaec176458380a2 0x3040a140f581ea 0x1b84369475781fe)) (q (w 0x522369c0d30c52 0xf2a370c4ff03be 0x28cc12386c70442 0x1a3c0e383b508aa) (w 0x18a40a48b6b028a 0xaf4307805f0006 0x7f416d835506ae 0x24f430d89b701a6))) (q (q (w 0xa3433643cb8622 0x1b1c2db866c8ed3 0xea41da82470ed2 0xb6c30a860f00be) (w 0xc4449e80d303fa 0x1fec14682468ee7 0x19b23bac5b70d8e 0xafc3ba86150c1e)) (q (w 0x24f415e8a330716 0x1dcc09f81fd05b6 0x34c02f83cb09ea 0x153c26b43cb8622) (w 0x1dce2238453079a 0x242a3c4c3f109ad 0xc4433b87af912e 0x27ba3dfc13106ae))))) (q (q (q (q (w 0xed4123821f0cee 0x186c3b98057027e 0x18a40f381ff05c2 0xd5c1e5831101a6) (w 0x17c23e0c7bf06aa 0x112c22885b50946 0xed4123821f0d8e 0x15c09f877503b6)) (q (w 0xb8430d82c10ee6 0xf2c18880d30c52 0xd541a383570a02 0x4fc1d4866c88a3) (w 0x135c30684b30db2 0x112c22a83f10a9e 0x34c31485bb0b6e 0xd541ab85010622))) (q (q (w 0xf4410f895a87e3 0x176c20880468897 0x87c023c6710526 0x18a422587731042) (w 0xd541ab84f50a02 0xf2c1f887fb0d8e 0xea43e08451068e 0x34c3df8311027e)) (q (w 0x112428c87888527 0x1046259886f02d2 0x18a409f81c70526 0x14041e5831101a6) (w 0x1f043df8355068e 0xa4e3148410827f 0x34c31486d90ee5 0x104408c82928823)))) (q (q (q (w 0x1fec09f813b00ae 0x1efc3e0845107e2 0xd4c1ab834706aa 0x14041e5831101a6) (w 0x16d433b8a16827f 0x4fc18882df0c2a 0xab449c862901a6 0x34c09f82db03ee)) (q (w 0x220c44c413f8622 0xafc0fb87fb0772 0x34c31482df05b6 0xfc609f88830622) (w 0x87c553862d008d 0xf2c06982930e62 0x1b1c1aa84f50a02 0xea409f8883068e))) (q (q (w 0x11e09d813107e2 0x1cc4149c21f048d 0x4ec02381e703fe 0x1fec36383cb0622) (w 0x4fc44183f1068e 0x1fec1a98311046a 0x4fc44183f1068e 0x1fec1a98118808f)) (q (w 0xfc402381c7068e 0x11e188813f1106 0xc44127895b0821 0x7fc1aa83570796) (w 0xed412181488233 0x46403581ec827f 0x11c09f81ff049e 0x97a08cc0d30622)))))) (q (q (q (q (q (w 0x115402b87fb0526 0x186c160868f0ee6 0xd4c1ab834706aa 0x34c31482db05c2) (w 0x4fe02383cb0622 0x267a11ac3d10ee5 0x1a3c22a825f051a 0xd5c1a382350966)) (q (w 0x7dc0ff83cb0c52 0x51402088df0472 0xc44069813f047a 0x173452e4235808e) (w 0x10411a82df16de 0x8f40a48145038e 0x11c18880d30c52 0x15c4bc4235827e))) (q (q (w 0x186c16084d5079a 0xc44069862905be 0x46411a80470796 0x1e1a023c13f046a) (w 0x1d2208cc74b0376 0x46608c81ab0366 0x4fe24b853f0ae9 0x7b20d9c4f10d39)) (q (w 0x139a0ddc0c91792 0x139a0f6c041008a 0x53a11ac0370076 0x137a0a7c633080a) (w 0x135a11ec0ef0ab2 0x1ca149c6030c2e 0x144000407380a2 0xf2e02884a88003)))) (q (q (q (w 0x1a1a1f8c0510d11 0x14435c441180a2 0x114602886828897 0x93a028c05104a9) (w 0x2072111c0570446 0x1aba12ac81b0b42 0x19fa0fac1f50822 0x2c398441181e6)) (q (w 0x1156441800d000e 0x27ca254c3f10885 0x1cd449144df93e2 0x1e022ddc39d0ed6) (w 0x277c50285bb0b46 0x11e43bf83570f06 0x25fa2ddc3570c82 0x16fc2fa46838c5e))) (q (q (w 0x11942fe46878936 0x198c321854a8bfb 0x1e944e3454b8cbe 0x93c01082488d13) (w 0x1abe05b87988d3b 0x9cc0c646b9817a 0x269c2cf46d984ea 0x7b411a88e88e93)) (q (w 0x5c0fa41ed820e 0x162a00bc2cd059e 0x3bc33f41f5840e 0x89c207859c840f) (w 0x8744c547738c66 0x19d217cc2f9126a 0xcf45e34675929e 0x8c01581488eeb))))) (q (q (q (q (w 0x18d417f478387de 0x34428084d085ff 0x7c219478987ca 0xbaa219c3e509a2) (w 0x1fca3d2c2b701e6 0x126c2f547bf855a 0xaa23e0c5b50b6e 0x186c4e642a98c5a)) (q (w 0x22442d387be8f87 0x6b409247bf8552 0x1f2e05e81228f8b 0x23c2369c9b70da5) (w 0x1f3e36287cd8d3e 0xfba3e8c903008d 0x17ec28947d38056 0x20fc2c347d585da))) (q (q (w 0x29dc28947d78b12 0x6ce25781b28fb3 0x220c3e085a510c5 0x22443df88330cf6) (w 0x19c21c42a98552 0xd1639383448f7f 0xb723dfc4fb0f7d 0x10523e0c5ff0c1e)) (q (w 0x3c41f847f3808a 0xbc3ea40eb81d6 0x542017c0f30062 0x114435840318646) (w 0x35c4e840f18436 0x16d42db85ec81af 0x13ec26541518552 0xfc41fd84e08553)))) (q (q (q (w 0x7c444940eb81d6 0x1062191c87f0f42 0x10d404b847d0106 0x10d424d85068107) (w 0x18b44bf4451886e 0x18fc3d6447d8ba2 0xc404d45b5901a 0x3a415d81b5035a)) (q (w 0x1a9434a83f100a6 0xf5c1ec802f0886 0x22c436e851108b6 0x144c23984c10986) (w 0xbe0798555094a 0xc60ec85410c71 0x1b22029c38b1409 0x1794338409b82a2))) (q (q (w 0x5420e86e281d3 0x1444270812308e6 0x1304261845b0aaa 0x43994015894a) (w 0x3439b400188e6 0x202a1ebc0070016 0x140c17443d98cee 0xfc633c878485d3)) (q (w 0x1e1220ec49b0861 0x1bf2221c76d0b76 0x57c403451180b2 0xc2c2b845b79016) (w 0x16ee33d87f88ae3 0x1a56185838505f9 0x1672180c301103d 0xe0412f459d8456)))))))) (q (q (q (q (q (q (q (w 0x1a960a882fd06f6 0x1d620ebc1d71729 0x16c439746b1972a 0x15ec41c45b18b66) (w 0x18c434a45b38ba2 0x1b7c1fb83da8d2b 0x14a438a87170d2e 0x54446343db88b6)) (q (w 0x14a60a8894e87ef 0x1a5e42d85410f2d 0x29ba364c5bf0b15 0x1b8e31886df8a52) (w 0x1c5641a815f1059 0x14e40480530f51 0x246a38bc31105b5 0x182c529897f064a))) (q (q (w 0x187c364858704da 0x54432084790b7e 0x1f562818b608e67 0x9ba174c54105d1) (w 0xe145374025804a 0x206c416826f8c62 0x20944ab87d48ffb 0x20ce3b887911056)) (q (w 0x18b42bd85d10b35 0x218e31889e89097 0x1df2441c8191056 0x41437e488b8c72) (w 0x14f456a83d69123 0x54440285b70a5a 0x16de23d85ea87af 0x225e3fb826f0ff1)))) (q (q (q (w 0x161a45cc6110b0d 0x212c40448c78c16 0x279c1dd48e9900e 0x23b60a8831103be) (w 0x1fe2479c5cb0415 0x15ec2c3405380a6 0x22660a888989207 0xdf212fc15104bd)) (q (w 0x54439e437d82a2 0x115e0a884568e7b 0x260a488c151133d 0x5441a6491b82a2) (w 0x1b1e0a886c6869b 0x265a49cc15113e1 0x544470493d82a2 0x24fe0a88a3e91c3))) (q (q (w 0x26024a0c1511489 0x54452d494582a2 0x24d60a88934929f 0x1a1c7c151071d) (w 0x544005400782a2 0x360a8800c8017 0xe524abc15115c5 0x544570439582a2)) (q (w 0x26060a88af892b3 0x2a124c1c15113cd 0x54459c498782a2 0xa7e0a8829e9317) (w 0x277a485c1511215 0x544598498f82a2 0x267e0a88ad6932f 0x1fea46ec15111b9))))) (q (q (q (q (w 0x54440747fb82a2 0x107e0a8841e901f 0x137a4d7c1511421 0x54433a44df82a2) (w 0x1d260a887488ceb 0x1a224d3c151134d 0x54417c468982a2 0xae615c872e82a3)) (q (w 0xae207dc0fb0df9 0x1c39b42b98c7a 0x14e029880a85f3 0x18f6003800d0e49) (w 0x1cbe31885290cdd 0x1bf24dbc6411146 0xd8447049c1801a 0x18b42ee897e91c3))) (q (q (w 0x34005872a939f 0x14f423e89d1800e 0x19dc3c249d78a5a 0x27962ec86c693bf) (w 0x279e1aa81d916cd 0xefc1dd829b1271 0x27a60ec8309070a 0x27ae1568a59127d)) (q (w 0x22624f2c9e50771 0x27c61df83c106a6 0xa9436388990775 0x2d1a4f8c9f10536) (w 0x24e24f9c1ff0c4e 0xab433881c30bb2 0x170c44c49fb8716 0x3400582f893fb)))) (q (q (q (w 0x7ec2e1858885f3 0x264c02b823093ff 0x7ec2e182510492 0xab418a88071132) (w 0x162a503c389070a 0x28460fd8a0b8b86 0x19aa50bc6cf117d 0xd3430786150bb2)) (q (w 0x189c5d2884d05c2 0x14a45294a1b83fe 0x162251bc631144f 0x19bc338860b0bca) (w 0x97c4cc81a7064a 0x934128821f054e 0x286c06786fb00ae 0x28ee0f381ff0c4e))) (q (q (w 0x12f440280311339 0x1cf415f87fa8063 0x188c1ab82db05be 0x243c1a587fa8e7b) (w 0x248a51fc1c71262 0x1bc2521c357131e 0xefa378c007001a 0xd6c1a588990ff6)) (q (w 0x29460ef8a45921e 0xf041dd837b0ff5 0x25043fd8a6894ab 0x2b3a52cca550696) (w 0x29a64a28a5b8732 0x26d2484c5ff1211 0xb0c19a82fb032e 0xbee318815104be)))))) (q (q (q (q (q (w 0x26d6003800b1381 0xe661cc839104bd 0x27063be80bd1009 0x29b6281806b1479) (w 0x26743b280bf0ed9 0x201c05e877e94e3 0x236653488d894ef 0x20aa534c6790ee1)) (q (w 0x19e44064a818cf2 0x189c0ff8268950b 0x2a2633c87ac84d3 0x97a547c6790df5) (w 0x92c549c29d054e 0xbc0798014952f 0x23c607788f0805f 0x1f7a3d5c1cf0f55))) (q (q (w 0x2a8e3fa87dd04de 0xe361c9838d04bd 0xbea1c9c4430ee1 0xe141dc829b054a) (w 0xc06180880a85f7 0x542553c47b0cd5 0x14d454541518a52 0x2a4c2ec85f09557)) (q (w 0x197c230834f128a 0x188c32085c50cba 0x34005800e8cbf 0x27843b74aad800e) (w 0x18b42ef89c693c3 0x2246448881e9563 0x2a2a17fc2c505fd 0x2c37845dd8bba)))) (q (q (q (w 0x18f6005863c8de3 0x290255ec37b04bd 0x9ec10d4a418172 0x1eae3d588188437) (w 0x2b0615688371451 0xdf2018c0310ed9 0xa9632783c1054a 0x15d21bec3811579)) (q (w 0x187c45c4381891a 0x922327c4d90b7e 0x1e5a45cc69d0422 0x4a641288650252) (w 0x291c29383430e05 0x2af620c84348e07 0x166a561c1fb12f9 0x26643aa4ac58baa))) (q (q (w 0x26cc458475584be 0x26624d9c4a50986 0x27943384ac9932a 0x176c2f849e5855a) (w 0x251432d829d15a7 0x2b7605889bc95af 0x23dc34f87110029 0x162256fc6cb0d9a)) (q (w 0x172c12f4ae18b7e 0x25f64be825e8b97 0x197e28e865f07e5 0x25140d38a1d12f9) (w 0x25f612682510506 0x27a571c1ff00d6 0xb6c17089450c1e 0x17c02b86fc813f))))) (q (q (q (q (w 0x2bae4ae858895d3 0xd3c1ab809f1345 0x27e170860f05b6 0x26ca4bec1ff12f9) (w 0x2572577c0b9036e 0x25762c685890056 0x2bc6305860f05c2 0xb6c15f81f704bd)) (q (w 0x9b41e04af385be 0x253a49fc1cf127e 0x123456b494f95f6 0x27de4fb84be95af) (w 0x2b8402f805707a5 0x79e0ff81e712fa 0x28a2376ca330dd9 0x162a4bec5d9053a))) (q (q (w 0x2a4a519c5c107be 0x28744ae4af58722 0x176448847c78f8e 0x2a488c93906b2) (w 0x14f417c4a1d8806 0x40407d4af78a5a 0x10ec23a841881f7 0xf9c2c54101886e)) (q (w 0xf7c21a4af98402 0x22ee45d82ce95f7 0x229c34f87070029 0x227c00ac6bf0d8a) (w 0x182c2c64aff81e6 0xa0c1184b018bfe 0x142581c251049a 0x6944de4b0584f6)))) (q (q (q (w 0x17d2584c527160f 0x64450b4b0b892a 0x13044f689bd0e12 0x285e07780bd094a) (w 0x2c3e02483f50869 0x22ba57fc0bd15fd 0x17d2588c1af06ea 0x24e44874b1b8b86)) (q (w 0x74449c83c0921f 0x243e0e8890e963b 0x243c1c4829b077d 0x98c028490f83a2) (w 0x12a2028c2ed04f6 0xf6a131c3fb07f2 0x130c26084e10036 0x23dc388877505a2))) (q (q (w 0xbac36586cd1286 0x155200dc2b7094a 0xdd400d427b8662 0x1844570401b8ab2) (w 0x1dd2168c61f09b2 0xb92198c0bf030e 0xd461a8891b1526 0x18641618ac504bd)) (q (w 0xf6e31a838d0606 0x190c2468497083d 0x136416888490c9e 0x1dd436083c487f3) (w 0x26421e2c2b7036e 0x190417d44a986e6 0x26f24c8c30914b2 0x20a58fc5250372))))))) (q (q (q (q (q (q (w 0x14f431e4b2580d2 0x246c3304b278a5a 0x15262a48aaa9653 0x2682555c17b1131) (w 0x174c2cf49a1837e 0xfce1f984349657 0x23dc4d485810985 0x1554389870d0d22)) (q (w 0x160605e84a501e6 0x26e2596c6c10245 0xdcc2ca83bb0346 0xb3c3d282ed066e) (w 0x3cc15b8adf002a 0x2ad45024b2f817a 0x2cc62e985f2956b 0x20fc1f7835b0bf9))) (q (q (w 0x16fc2c38589005a 0x167a41fc57b0c3e 0x23cc2c64b338506 0x17b2479c61f0b0e) (w 0x265c2e88a051566 0xf9c104858c9673 0x2cfe2fe83ee9677 0x120c4b84b438412)) (q (w 0x5ec44c8a6e968f 0x2d4e59c87809697 0xf7c20f848b0be9 0x16242c38643053e) (w 0x1fac2d6887c883f 0x2d5e2ea894096ab 0x93a5acc2c31045 0x184420f4b5b8ff6)))) (q (q (q (w 0x16fc30f8479030a 0x2d7e3168b4a883f 0x249a5b2c0f704f5 0x11e41a58941053e) (w 0x19041db89278b7e 0x15945a3815096cf 0x27b439180e70ce6 0x14944c6855711ee)) (q (w 0x77c3dd80bf10fe 0x291451f87a10346 0x2d9c3f78315121e 0x19ce2528b531672) (w 0x1c8e40385ad0fb5 0x2ce4487cb670fdd 0xc545218808968f 0x19cc1c98b471672))) (q (q (w 0xd5c5a146738c9a 0x16fc41f85890b0e 0x131c3f6861f0af6 0x80459f8586907f) (w 0x187c2bd8ae10b7e 0x1ddc20f877e967f 0x1f9420f87ec9687 0x1ec420f87b896a7)) (q (w 0x152c23085f496d7 0x152e30f85bf122e 0x2fc10981ef0d25 0x281c40d8b5b04a2) (w 0x263c1c2837f00d6 0xdcc2a5885d0f3e 0x25ec1e083b903be 0x2d4c18a84bd055a))))) (q (q (q (q (w 0x19cc2d385a11686 0x24364868764922f 0x25ee5ad828d0bd9 0x1fec03589410b7e) (w 0x19343c581290f3e 0x1faa094c35d0696 0x281e3f287ed0d0e 0x28a42f685bf10f9)) (q (w 0x2d0e0358b5b051a 0x14844458315140d 0xb3c36287070982 0x243415b80bf16f6) (w 0x12f41d983b111fa 0xd7419b84a509b6 0x19cc2d085a7122e 0x25043fd89288763))) (q (q (w 0xece1a5876b0efe 0x206a445c9290fd9 0x7bc2f689150b7e 0x2d6c128828d043a) (w 0x5dc03a8072851b 0x4643ac88610f62 0x1374146806500d6 0x1bfc34886a9114e)) (q (w 0x1294292898d0e12 0x19613c80bf0b42 0x1945a18a5110b5 0x169c14f888b147e) (w 0xd2c19b89410b42 0xec41d9812906ba 0x16842d3891700f2 0x1fec4bd40658ce6)))) (q (q (q (w 0x1a9c467806b1282 0x1943ff876d0fb6 0x245c1ab834b0c9a 0x169433985a10b4e) (w 0x226455840658ce6 0xdf2039c94106b6 0x107c40d4075860a 0x107c43e40799026)) (q (w 0x8cc5a3411990b6 0x2c37b41298b4e 0x1eaa0bbc00d000e 0x243a13cc0f301de) (w 0xa365a98b390b42 0x2072182cb391011 0x81c53a437d9672 0xc2452c83b90346))) (q (q (w 0xc1405e858106fa 0xc7a103c2ad0b42 0xadc208827b0346 0x1e44038a7701e6) (w 0x81c320899108f2 0x81e156811d09b6 0x81c13dc30f1485 0xc2103c129051a)) (q (w 0x2cba018c11d017a 0x2a8c13785a10632 0x1fc43f08b470fb6 0x194094811d0c9a) (w 0x15842b189bc863f 0x12942ab8053017a 0x213c3dd43b181e6 0xece1568b3910fe)))))) (q (q (q (q (q (w 0x171c1c385ff12b1 0xecc50b85210cc6 0x81c32683b1060a 0xec62d0831f00ca) (w 0xab41be83090771 0xec44c8837c8767 0x19408e84db0b42 0x2c7c3cf43b1863e)) (q (w 0x2dac4fd854b133a 0x155c2af84bd055a 0xec418f8207094a 0x26ca208c06501e6) (w 0x1ad43d2845b0322 0x156c2ac8a1715be 0x11e45b58889100e 0x19f4320884f0e8e))) (q (q (w 0xc7c32682ad0232 0xb9c03780f30762 0x136c10384110062 0x1443d2403180ca) (w 0x5456f8aff1352 0xadc173806f01e6 0x223c5af8888802b 0x5600a805280a3)) (q (w 0xdcc29089370cdd 0x14e32087a5142e 0xc403cc99100f1 0x19408e84db0762) (w 0x68c56e4031863e 0x236c522873d0a42 0x64618784a501e6 0x6441d9807506f9)))) (q (q (q (w 0x2d4a03ac5a1051a 0x4a4018807504f6 0x87445c403180ca 0x64640d80758612) (w 0x1bc4448aff100d 0x1b04169420785ce 0xb4e2d08304851b 0x16c434f8707005d)) (q (w 0x1afc36288a9114e 0xbe25282b7113e 0x1d403782d306fa 0x15fc2d08b470ff6) (w 0x2c7c4be880480eb 0xbc3ed87ff0f1a 0x129417380f300de 0xd5c1ae899d1282))) (q (q (w 0x17641fb42d3866e 0x64218fc7dd060b 0xb4c18f87fb1252 0xcdc094894100ea) (w 0xd744ce834b06b6 0xc6032803106ae 0x1d659f8b570bd9 0x298440488cf055a)) (q (w 0x16fc03a41298c9a 0x1d6156881b103a 0xb4e18781ff0f8d 0x14400a8adf00a5) (w 0x2f417380f300de 0x16bc41f85a50252 0xc420d864d0b56 0x1d200ac065097a))))) (q (q (q (q (w 0x47426d80151322 0x16ac41f85a500ca 0x12f4018841b0b5e 0xb9c037802e802b) (w 0x9bc03a402f817a 0x4a400a8337005e 0x16ac41f85a500ca 0x12f4018841b0b5e)) (q (w 0x16bc2d5883f04f6 0x5625e80310836 0x11e42f686430bb9 0x161c13682650bfa) (w 0x16fc2bd85890fae 0x169c416882f0c3e 0x2caa018c2330b5a 0x203c42440518802))) (q (q (w 0x8041f7845f08ca 0x187c2bd8ae10b0e 0x1694416882f0b7e 0xc43ef841b0b56) (w 0x1961a8854880a7 0x1d140a8826d0de5 0x1a44044880d11fa 0x1e4405f84c10e12)) (q (w 0x148457c833700ca 0x20b438a85bf08f2 0x1ac23e882f0b42 0x1fe432684a50ee2) (w 0x190441280310fbe 0x14e00a84bd00a6 0x168403acba7105d 0x16d2094c0150c82)))) (q (q (q (w 0x1e4438486a111e2 0xcdc03284c1005e 0x1c542df84790a42 0x14c05e8129105a) (w 0x1f7c3fc864d094a 0x14e00a86410062 0x18b412f89a71589 0xc7e2458b3080cb)) (q (w 0x2a2c2ea848b0bd5 0x11e40c2864304be 0x108c59941858b7e 0x25142ea85eb0bda) (w 0x15a42c383df030a 0x169c412882f0af6 0x6162df86230b5e 0x17d4552842f152d))) (q (q (w 0x169414e88250bda 0x11e44178945069e 0x1b242c486110af6 0x16fc0c287df03fe) (w 0x188c00a8129105a 0x171c12f401580a6 0x171c13385ec80a7 0x6160ae851e8253)) (q (w 0xc121a8c6050c02 0x246a1b2c91b06ca 0x187c3208901162e 0x9942c4437d8b7e) (w 0xd9453843b18fae 0x198c32285ca8767 0xd9a208c91b0cc2 0x1504208445b864a))))))))) (q (q (q (q (q (q (q (q (w 0x13762ef893a8823 0xcd4056851b0975 0x29fa056c2c31076 0x13dc0a7451b804e) (w 0x15261868728829f 0x7b22a5c3110fa1 0xc3411141ed89f6 0x156e30f8ae08447)) (q (w 0x2b622b4c6271675 0xf241e545818c6a 0x8f6255823c8793 0x25521e5c6310ce9) (w 0xd343aa44ab861e 0x172e1848a548b63 0x2b8a2eec30f13e1 0xc5451f45fd8626))) (q (q (w 0x79e18981e68ce7 0x1092208c61f0821 0xf5c40544258c52 0x19d618789e487af) (w 0xa9233ec30f13d5 0x17fc57842a5838e 0x98e1e382628d6b 0xb4a379c0ed1621)) (q (w 0x95c0c842d38c4e 0xbee17d85ca8323 0x286a2e5c3131475 0xf242c147158626) (w 0x61e380008793 0x19f20f3c61f03cd 0xc5415243c7839e 0x64614d8190854b)))) (q (q (q (w 0xbea1aec35d1221 0x79c2e542fb8612 0x79e0f387148b07 0x1984331864500a5) (w 0x176c2f940539236 0x2c9c0af45cb8916 0x2bd433845db95aa 0x2d9233ec5d70502)) (q (w 0x54238ac2b706ea 0xe3c4b884190086 0x2b54035849b14da 0x1bb428e438f8c62) (w 0x16dc20c465f8cbe 0x1bb651e849b0b7e 0x17f618985fd0cbd 0x197e311834f137d))) (q (q (w 0x2814394c2891095 0x17b414286708e7b 0x25142ec87458b7e 0x1e2a3a3c64108f2) (w 0x17ca3aac76b0172 0x1ffa3d5c8dd050a 0x1e823e3c797017e 0x2fc3cf47d1817e)) (q (w 0x1e82407c8070fc3 0x1f9241fc7810172 0x16843f747e58f92 0x21fa424c3b70fda) (w 0x22e63f5888b8b4e 0x1f243f285ab0fd9 0x1f9633d80148f93 0x264a3f6c47d1091))))) (q (q (q (q (w 0x15ec2df861f0762 0x1fb41d8c7470fda 0x233c33d88b8919f 0x186417e48cf802a) (w 0x169c37848fd8c16 0x14b429e85d713a2 0x131c24d815f0bd6 0x233c3f683b10b7e)) (q (w 0x2d3c13687d68763 0x96c03247ed8af6 0x168440448cf9526 0xc340a8490d900e) (w 0x2416482887e9223 0x245e23e80150cf6 0x246e24d8971144d 0xec42d585a110be))) (q (q (w 0x246c42e49378c62 0x18c449b88870b4a 0xf143d0491b8762 0x15d40e481c50f02) (w 0x217c24d867d13ae 0x542d585a1103a 0xbaa0e2c63f0762 0x3cc1038adf073e)) (q (w 0x81e15b8889017a 0x217410389850efd 0x714443881b0b4a 0x11f4486863f00de) (w 0x246a0e2c917002a 0x1e82103c91708fa 0x1b2c17489430eea 0xadc37988bf0f02)))) (q (q (q (w 0x207442f87bb06ea 0xf1600a85ab0b42 0x1dfc00d82e9101d 0x3dc379871510ba) (w 0x22243dc881b0b4a 0x81c03783c5110e 0x243448b855f038a 0x6e00a864d08fa)) (q (w 0x6c0e2c5bf1769 0x251c25f42078762 0x161c0f783d5059a 0xba62df861f0ab6) (w 0x182c1be83310f39 0xadc290833705d2 0x1f9440c815f1202 0x16fc30f84a50c7e))) (q (q (w 0x25b2198c0150036 0x14a4186837d80d6 0x1a844788a6f0efa 0x13042e7870903de) (w 0x216c290879d017e 0x57c480863106ca 0x21fc3db85a50c82 0x16fc30f84a50fca)) (q (w 0xcc410383b10036 0x268c1928a6e86cb 0x148419b82e90c16 0x20640af8901056e) (w 0x129419883650fca 0x16fc30f8015073a 0x19ec40243318036 0x2742198c0150662)))))) (q (q (q (q (q (w 0x18c4296853d15aa 0xf4c2ad436582be 0x7bc003800b001a 0x173c296853d15aa) (w 0x1294320815f0c62 0xcc400d85bf0c3e 0xecc186838e878b 0x2fc0af89010d2e)) (q (w 0x136c1b285a5078a 0xec400d85bf0c3e 0xd96198855f040e 0xba44e8860b15a9) (w 0x1484296853d066e 0x20740af8901056e 0x176a174c5bf0c3e 0x156c348860b0112))) (q (q (w 0x173c26081ef0e12 0xcdc0af85210c82 0xe3e2df861f1202 0x29b40358a1d0dd9) (w 0x2fc53887c71226 0x14b429e8541071e 0xd9417485a502be 0x6c1d884a509b6)) (q (w 0xba6198855f040e 0x10441fc85d715ed 0x126c34385eb053a 0xba440485a50ffe) (w 0x6c2df82070662 0x6e1d88015073a 0x81e3bf85a10f01 0x2512174c5a10f3d)))) (q (q (q (w 0x11e41a78a931252 0x6c0ff855b0c22 0x6a198c3b1122e 0x29ec12f409b8136) (w 0x217a1b2c623128a 0x221a1c7c5ab0b42 0xece1c7885d0b4a 0x78a191c2e90645)) (q (w 0x18e422888d900d2 0x26f41ea83f50a42 0xc8c0db8aef1372 0x193426d864106c6) (w 0xec41ce84a5097a 0x54198855f0036 0x26c12a80f30766 0xc8a00ac47d040e))) (q (q (w 0x2e42af864d03e2 0x6c23e8207002a 0x26142fe40158662 0x11f41d941f18a06) (w 0x26c00a81f10647 0x6c1d884bd09b6 0x1c1e940158662 0x2b5c04dc00b001a)) (q (w 0x14b429e861108f2 0x540ff82d10ab6 0x561d8801b0662 0x6e30886030cc1) (w 0x208c30c82c300c9 0x4820f8c2250a52 0x150c37842d19136 0xa426843318a62))))) (q (q (q (q (w 0x23021b1c3ed1362 0xec63108641116a 0xf16296853d0e1d 0x8421fcc57b12e9) (w 0x1046124869d04e2 0x2ab2228c28504bd 0x26c22adc5310a86 0x21022e7c57b0402)) (q (w 0x138a2edc3d3079e 0x3e607c82ed0066 0x17f631085471651 0xfa4005800d0799) (w 0xf4426b43e987da 0x2c0038981001a 0x18e64b5800c8c07 0xbe231fc0f31391))) (q (q (w 0xbfa343c5310a86 0x262a17fc30d01fa 0xc2e318830b070a 0x250432d83b515a5) (w 0x183430786d28d2f 0xf8c262899a8da7 0x133a262c6210b7e 0x1bb631085310962)) (q (w 0x1e9417683411609 0x1a644a188a90112 0x3cc15b81210d36 0x1cc55a46f3816e) (w 0x16543328b6a80e7 0x229c04482ed066e 0x16842d289431152 0x6e4090869b0d32)))) (q (q (q (w 0xb9c31f82b7016e 0x48436080888ccb 0x156c2eb85ec8e2b 0xba6174815f0b7e) (w 0x1dd615686850cca 0xce407c837701e1 0x229c46486090682 0x2dc34c87151152)) (q (w 0x1e842ab81ab11e2 0x18fc15b888f0f76 0x1dd43c540f185ce 0x2d9c34280f10cca) (w 0x190423c820681f3 0x18242ca84e28673 0xdde35f8341914e 0x14c432d840d10a1))) (q (q (w 0x183404480b109a6 0x250444c85d90d12 0xab419c833706b6 0x1e041bb8b150c42) (w 0xce42d3876a8673 0x1e043b3855701ee 0x1684444433981f2 0x1bcc19b888f08f2)) (q (w 0x3cc05b81b90e2a 0x1a1415682e8881b 0x10343d085a70f16 0xba60c786850c82) (w 0x25044288531070d 0x19c431085d90bae 0x2c5419c838b05d2 0xce6567894085d3))))))) (q (q (q (q (q (q (w 0x18264808ab30771 0x94403b842f0945 0x7bc2f9860d09aa 0xb342ec898b0162) (w 0xcdc4a083a90112 0xab452281db0c12 0xadc58a8621062a 0xcdc23c88488de7)) (q (w 0x131442447758c82 0x1dd404480b1098e 0x155c07b83770de6 0x16fc3dc46f38abe) (w 0x25042ec85a10bda 0x188418a82ad0c12 0x1dd42d387a68eeb 0xea456746f38de6))) (q (q (w 0xab452286091282 0x1f1e3108775862a 0xe1a379c6f3121e 0x188419883398672) (w 0xce23f2c38b1772 0x1f942d389d10a62 0x2ee458a86210ce6 0xba617486f30716)) (q (w 0x131419b80b10111 0x1694416882508f2 0x155c07b83770b42 0x19840b083668673) (w 0x1834298851f0762 0x18845dc866f1516 0x190458a8a5b0bfa 0x175c094890086cf)))) (q (q (q (w 0x14c412f8a8b0b8e 0x296c1b388dd0722 0xba441783390f5a 0x2c5432082cb0c42) (w 0x17644b081908253 0x16842d280791282 0x1e616584db055a 0x1e42d3826f0fb9)) (q (w 0x1f1c2d387dc80f3 0x64631080790616 0x4a40c8826f1039 0xba652d89408323) (w 0x20941f18a110dbd 0x16842d287df105a 0x20bc16586310062 0x2e9c0948191101a))) (q (q (w 0x25e2094c6410cf6 0x22ea0c8c31500d6 0x1a6c34c8943114e 0x16fc3f6430b8242) (w 0x3bc05b830a8673 0x1e943e686cc86cf 0x2264567437781ee 0x1bce1ad86df9282)) (q (w 0x2744428866500f1 0x136c28582ad0502 0xe1c2a185310abe 0x1822285c6210de6) (w 0x1bcc2858315055a 0x3e403c450b8c42 0x1dd434287a10eca 0x79203cc6210a16))))) (q (q (q (q (w 0xc6430483bb0562 0x171c44c8a6f0c62 0xb2c31086f31202 0x1e603c855f0d0a) (w 0x2264304813d0779 0x226407489010b8e 0x188437989010b8e 0x1e6310807300f2)) (q (w 0xe1c29885a713a1 0x2c5431087e505d2 0x2142074c38b1772 0x14c42ad863d081a) (w 0x19cc174838705f6 0x19041ce862109b6 0x2ee458a818f0d0a 0xe2c50280e90716))) (q (q (w 0x1f7a03cc12900f2 0x20ba074c2cb0062 0x16ac41640f98b4a 0x2d2209ec0f9038a) (w 0x172c2f98a8b085a 0x151c029829d0bb2 0xd9c18587910162 0x20943b880ef0362)) (q (w 0xcdc074813d11f6 0x155c58a8621002a 0x281407840538f5a 0xddc01885a106e6) (w 0x20342d588fb0ee2 0x1e4454585d707ee 0x171c2a38531105a 0x14c480866108f2)))) (q (q (q (w 0xb2c31080150f5a 0x23ea018cb150c82 0x1e4420687710b4a 0x16d452d882f0bfa) (w 0x19ec018818f174e 0x1e43208129002a 0x2c545dc82f88063 0x14c448085c71132)) (q (w 0x14e31086f3070e 0x1cc029827b1091 0x1884379864108f2 0xc3c1dc40538062) (w 0x1d144164079855a 0x1fe44a285d90b42 0xe4c47d88d481d3 0x5c43fc81210b56))) (q (q (w 0x1ab439081950aca 0x138c38988a70d42 0x196c1fa86170906 0x264c3a4859b0be6) (w 0xa2441685ad0fbe 0x281439e8373050a 0x1764074882f0c5a 0x54326834f128a)) (q (w 0x1e440d5855706c2 0x1eb407b87f91296 0x3c62d0882c81d3 0x3a403a864108f2) (w 0x1b8c40640758c82 0x14c3fc836100ea 0xb7203ac67b0062 0x2ee2074c30f03ee)))))) (q (q (q (q (q (w 0x14c41ca8a8b0722 0x190458a88d914b6 0x19ec03a80530ff2 0x226434440318062) (w 0x2c8426b405386b6 0x171c13385f080eb 0x3dc07987668253 0x95c12c839a827b)) (q (w 0x49e146812682e3 0x1364327864307d1 0x7962d1887e838b 0x1b7a13dc7eb10fa) (w 0x1aec29c83870b8e 0x1884039827b0c42 0xe945dc845484f7 0x57c48086bb0a62))) (q (q (w 0xa362df8621162a 0x2aac03b86970299 0x14c41a5845504be 0x5ec0af89010d76) (w 0xa342df8621162a 0x25fa0a6c03104f6 0x2d5213dc5d70c62 0xce445c428d8062)) (q (w 0x1884320828d08f2 0x2e9c42442e98062 0x19c2185c65905f7 0x14e431085d70f56) (w 0xc2c35d4319891a 0x14e4310838705d2 0x14e40af430b85d2 0xba6174830b0673)))) (q (q (q (w 0x462185c0d31141 0x4662bf83570b5e 0xa642f884910ebd 0x22a436d83a3052e) (w 0x1edc0d48375138a 0x21fc40c821714b6 0x11542ec873d04f6 0x24042988337128a)) (q (w 0x4644158b1502be 0x1fac3ce828d0b7e 0xba44a580310c42 0x34c27f87408233) (w 0x1406480748353 0x12c40f9870b02ca 0x236418c885100eb 0x197c3208b150d76))) (q (q (w 0x252c31081a90636 0x46417482e70a72 0xc141b2428d829a 0x14e445181a90ede) (w 0x6a608c82e9051a 0x236418c80750de1 0x18843208b150d76 0x27a03ac5391296)) (q (w 0x180c25884d71506 0x188418c874109fa 0x1aec58a86410a72 0xf0c2d686ee813f) (w 0x252c46c831902ca 0x32458a86410a72 0x47418d865f013e 0x27c29c89b6813f))))) (q (q (q (q (w 0x18841c3834f00ea 0xba408c81a90a72 0x1d608c8339029a 0x27e31080731209) (w 0x16ac482831f10b5 0xe2c5dc411990fa 0x27e018809e829b 0xc941088289152d)) (q (w 0x2814035878911ba 0x21f42d5890510b6 0x188432086610762 0x216c03588208353) (w 0xd9443e85ab120a 0x6a61d881a90626 0x1004035848b0871 0x16ac482885b11c6))) (q (q (w 0x6a4298845510fa 0x10420d4cb15002a 0x281446e82850512 0x18843718317120a) (w 0x84646083b10c82 0x19420486170849 0x16ac482874910b6 0x8441b2834f0bb2)) (q (w 0x21f431083b10cc2 0x3cc38a42118c82 0xcf405b8819051b 0x20ac0db880504f6) (w 0x21bc5358730836f 0x18644a28227047e 0x2a4c0288117065e 0x23845028b9f053a)))) (q (q (q (w 0x16ac482811910b6 0x175c0db836107ee 0x151c298879d08aa 0x2c540d4877d0422) (w 0x188426d887d013e 0x1152028c03100ea 0x27e0e285310a86 0x2b0c54982e504bd)) (q (w 0x45e2df86110c8a 0x17b403b83251525 0x45c23c85d70bd6 0xc402885bf013e) (w 0xe24338403180ea 0x27e05b808880a3 0xc429c870b0645 0x136408b81c48233))) (q (q (w 0x1d401885390232 0x1462f080508063 0x27406e40759282 0x13f4249856e822f) (w 0x6a618489a48233 0x6de00a80311495 0x22a445383f50fb1 0x49410986990b3e)) (q (w 0x249a0e2c0f31156 0x6dc33d88270c82 0xc443480150062 0x190448f4211802a) (w 0x19ec41388d1055a 0x8fe30f857f0c9a 0x57c48080750789 0x6dc10885bf0c3e)))))))) (q (q (q (q (q (q (q (w 0x116a03ac031002a 0x4a41928285072a 0x12342eb86710be2 0x57c4808541078a) (w 0x193403a88d10c82 0x187c2bf80150062 0x21aa03ac211036e 0x54094c7e70b5a)) (q (w 0x182c34441b78062 0x2aac3a3841f0fae 0x15fc32688d102f6 0x5403a81b70c3e) (w 0x544348acd0062 0x1684436417b8062 0xc44358b39036f 0x54434823f002a))) (q (q (w 0x21a4566817b0062 0x21aa0bdc0150062 0x175c1e242118b42 0x23440af849b0bd6) (w 0x6da11fc57f0c9a 0xc400a886b08fa 0x9ee0ef87d4836f 0x1d40bd823f036d)) (q (w 0x72018c031002a 0x1e0200ec2570546 0x10ea03ac7a10372 0x1f0a033c50100ce) (w 0x133a0bdc30b0a02 0x266a0dbc3e30a02 0x21400e423f8a02 0x19e1f18066803b)))) (q (q (q (w 0x1aca042c5010995 0xf8c21a42978dce 0xa8e078882e8533 0x1ffa172c00707a1) (w 0xc0a174c8090b4a 0x186430588fd0476 0x43608683d2860b 0xc2e5ad837b16b1)) (q (w 0x10c218bc4b11355 0x1a18cc43b0076 0x2ba18dc48b092a 0xc340f840af8966) (w 0xc8e27b84e483e3 0x28b219cc3851571 0x13c4272433d81b6 0x174c526434b895e))) (q (q (w 0xd8630284e4869f 0x21c4446815710c9 0x1141164365910a 0x195a1b3c59b0b32) (w 0x2fc29382cf0d86 0x2de452343758686 0x5e40b24377817e 0xe1e0cb80a50652)) (q (w 0x235a0f4c49b03d1 0x16ac43a43918a5a 0xa5412f439390b2 0x108427386330fe6) (w 0x17a42f18393089e 0x66c0cc839109b2 0x15cc0188161032e 0x197433082730ade))))) (q (q (q (q (w 0xe4a0ccc6430a5a 0x664462849b09b2 0x14b42b780310c86 0x13a424d83928333) (w 0x181430f851f032e 0x190c01881990bfe 0x65e29685730ade 0x59427380090829)) (q (w 0x10520ccc329070e 0x17fc1a2419b8e4e 0x2e9c0ccc1990cc2 0x65c25a88c5072b) (w 0x190c227857303a6 0x13641c983910a5a 0xe4400a852d0c86 0x10542c0825e8737))) (q (q (w 0x108427287270226 0x198433185ff0b8e 0x23140ae81790036 0x65c2b9844f096a) (w 0x5e6296864312d6 0x78c0bc80150725 0xe6c1c881970ae6 0x15bc250864309b2)) (q (w 0xbd42cd43a38a5a 0xdec2f485e30772 0x44c0b2801b0cc6 0x108439380a5070e) (w 0x12d446281990c66 0x65c2b78643089e 0x6e296857303b2 0xe4a052c5ab10b1)))) (q (q (q (w 0x190c26c83a30036 0xe441cd80150a5a 0x128400d81e28333 0x65c296856f0ae6) (w 0x74c1ca401b82f2 0x113c25a88c50036 0x65c29685730c86 0x7a401888668037)) (q (w 0x6c0cc852d0ade 0x6e296856f0936 0x5e62d084d910d5 0x1d2a0cbc5a510ed) (w 0x1d4a0ccc1bd035e 0x6660cc87ad035a 0x198a0d7c0450605 0x21d20dec5c706b6))) (q (q (w 0x2b6c3f441e38b7e 0x21e400a870e83d3 0xd6e30b84e485eb 0x10521bdc4770d05) (w 0x13921c3c4750016 0x22921c8c3cf07a2 0x2521c9c3cf07a2 0x17fc1b0409589f2)) (q (w 0xc8e317832286c3 0xc5a1cac0030225 0xd0c04f43178a66 0x4940098120813f) (w 0x1634011824a8027 0x14542a7439b8402 0xe8e31484d109aa 0xe962d980451095)))))) (q (q (q (q (q (w 0xec61f48537099d 0xeee1048a211361 0x176a08ac09d0229 0x894126854900be) (w 0x2bca126c2ff061a 0x200a186c30f0d8e 0x22cc19143c38062 0x175c20a84ee87ef)) (q (w 0x18bc33786710c26 0x104623a8414881b 0x15ca20fc53b09a1 0x18a426744258a56) (w 0x107e27f841e88b7 0x191c32488cf1071 0x12465d385d10c22 0x1352249c6291691))) (q (q (w 0xd0c1bb44cb81a2 0xd3e205834e86ef 0x135e4cd83e304f9 0x138e35282c304bd) (w 0x2dc48a80ed0f9d 0x14ac29b838689cf 0xaa21c3c5730aee 0x18a458642a98626)) (q (w 0x5b628c816c89df 0x10d2277c4b309dd 0x15624f840900aa 0x922285c4b309a9) (w 0x107228ac30f055a 0xf942654541880a 0x132e29984d287cb 0x1c0a20fc0cd083d)))) (q (q (q (w 0xdd22a1c5f90bf6 0xdd62a183770bee 0x28601480a1079d 0x1fc28d846f0b15) (w 0x11be2e48b0a80ff 0x146e222844f0a9d 0x156e4cf83ff000d 0x2322c0c52b05f1)) (q (w 0x23615d80f5095a 0x13aa148c29104bd 0xc06e42bb8ab6 0x168e08b8aec895b) (w 0x16d6246849705f1 0x17d42f982730521 0x24e41de4291864a 0x1de03b85768b97))) (q (q (w 0x176e0e88a671639 0x20222fbc6771009 0x19b22fcc5a70672 0xbe42fdc3890c8e) (w 0x2e7c57385d1045a 0x23a43168997074a 0x1ffc404857b0bf2 0x16b439185af0b4e)) (q (w 0x17dc40545f98466 0x18bc23789588bef 0x180e24a8b348bfb 0x15040a783dd05f1) (w 0x16022a0c4af0da2 0x1894055815511fe 0x13c42578541121a 0x18941d882f88a83))))) (q (q (q (q (w 0x108404e84d28763 0x173c39b83b10a56 0x1b4431287db0ee6 0x29842d786330af6) (w 0x13c42a087ff05d2 0x27427443b1895e 0x1e4c053861c89d3 0x12bc27484d30a2e)) (q (w 0x134e2bd86330c4a 0x240a1a7c633069d 0xbe41f484e98b82 0x173c39b84d3069e) (w 0x16bc2bd87db0ee6 0x134e31287ff05d2 0x2ac0aa868707b1 0x2a6c48640ab89a6))) (q (q (w 0x192055c0ab14c2 0x173c39b89ff058e 0x15ec31287db0ee6 0xba453085af0c66) (w 0x12bc05584f30ffe 0x1941d8880480cb 0x23e406a841480cb 0xb1e24d82e88157)) (q (w 0xec633b86831015 0xf0a269c20112e9 0x8c40c8437b86f6 0x76c251808f03da) (w 0x17e43ed86a70782 0x1744029886314fa 0x1fe42f385d90c5e 0x145c1e1867b0762)))) (q (q (q (w 0x2bdc402846105f2 0x18dc59b408f86f6 0xdcc53c87a883db 0x1fe43178a6f14fa) (w 0x6e41e1867b112e 0x1e34047876d14e2 0x2bdc29a8801100a 0x14841bd82f90d0e)) (q (w 0x13ec0f6408f88c2 0x16cc1d2841283db 0xec61748a6106f7 0x202a251c08f0bed) (w 0x160604785418cf2 0xefc1928a1106dd 0xab435383c10f06 0x67a2e7c7f90fb6))) (q (q (w 0x3cc3d487f70706 0x13c08f80e701de 0x173c3b68a71036a 0x16d429785190f1a) (w 0x14843ff8a610b5e 0x15ac2b3808f08c2 0x129425184a10ea2 0x16043fc88011006)) (q (w 0xbe2047c4a30936 0x1f6a08fc489029e 0x47c3ff85af0922 0x118425182c7011e) (w 0x23c29585b4811f 0x18c44ac408f8946 0x53e28b8ba6823f 0x11dc23a88b31149))))))) (q (q (q (q (w 0xe0e2e18902858f 0x2d2a23bc47d1219 0x18459e44898c5e 0x16062eb86828947) (w 0x15ca1ecc3c307b1 0xf622b9c577011e 0x18bc4ac43d989b6 0x16c20182988b6b)) (q (w 0x3460688a4e8533 0x12b22e7c53705f1 0x24741e544ad8012 0x173e29585ce8bef) (w 0x5e2304c32f08a1 0x19044338581078a 0x19ec43888690062 0x71c28241798cf2))) (q (q (w 0x11a41f741c7862a 0x19245494027804e 0x11421e2c5f30cd6 0x1e6a133c32504ce) (w 0x1146401877b016e 0x11a631a84090b39 0xc0c19285290159 0x189c15e857b0c6a)) (q (w 0x12dc259861304b2 0xbcc16f461f8152 0x32179c2bd064a 0x162423383ef173a) (w 0x2b451882d50b1a 0x14313857b0c6a 0x2a425b84b30c26 0xbcc30f40a98972)))) (q (q (w 0x2a631380a30152 0xaf405489990c39 0x97431386350af6 0x191c00640a984b2) (w 0x28c4ae861d173e 0x119c13982e30192 0x97c102858d0b12 0xaf42bd86350452)) (w 0x1872056c0a90c4e 0x27405183030cce 0x2b42cd8627057a 0x51c6350af6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,237713202851742565558676144132),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,1261025489527685125),(10,16979255381),(11,51177306242105847302383458256748167174),(13,139103322202328),(14,62871669679760696973426833),(18,98967322140813),(19,116561655931021),(23,26297272793356932942725145),(24,2072663),(35,8265100717857529208985),(40,13893116079),(41,139104731275453),(42,1040442027995701383),(50,118211795648564),(51,8449568166842303979665),(55,1491011),(57,139104597369025),(58,8486204919017993150497),(59,1013428677307252896),(60,869299194305093801),(63,8449383495065305981060),(65,38219645829515324900525405569062936712),(66,64382716314351885230456980),(67,8523368653936427344068),(68,1387141674270367764),(70,4501446954581060010003),(71,121510062096436),(74,1013428127618572441),(77,124809201172684),(79,11363757329598631878681),(80,896314743211597958),(81,8523427186985942556819),(82,117661166772310),(84,8523427189185100292243),(85,74357424394980680718205128),(87,7859114700806403817619),(97,1031441426146336915),(98,118210990121095),(101,9002880402216092672153),(104,73752444949314401802985605),(106,1108005919353659527),(107,8449599696438547423365),(111,954848893111279751),(113,129756332302505),(114,990910129817165977),(116,73751596286481079238762665),(117,8296352310013454361379438493581316),(120,125357211312192),(122,1396163716931960851),(124,126456722694208),(125,9297875169613139968124),(128,69521204585161854402232454),(134,8375646055617254277252),(135,127007553233065),(138,7895918115861831000198),(139,6641530511650326749316),(140,1013430876733284553),(141,968373436022988947),(143,12953510060),(147,18135842811238431282331656),(148,125358554021972),(156,972895730904801415),(158,711652309847171095),(159,123708816752797),(160,1031448023216103557),(166,13893116063),(167,15503958235),(168,828762948294221974),(170,1031442526463713481),(171,1031448024021803144),(172,68010047216058627024666772),(173,139101979811997),(175,16980418780),(181,9003002018649833898131),(182,995397782834733202),(184,864796144030818462),(185,106115489849489),(187,981897982156275784),(188,116555145445441),(189,604179121887633982428020121753),(190,8449622216635707965641),(194,9224362949183414952093),(195,1391662868097286164),(200,905329639316308121),(203,126458199195721),(204,864777999537676313),(205,609136020532996765652872659143),(206,7121159369465303056526),(208,1013428677710028960),(211,8449455565305607004329),(212,869298094457880745),(215,74356280566225577106915463),(217,1139534415213011140),(219,73752924596187168736092313),(221,65289853472986468395065491),(222,139102986444973),(225,869298093987979421),(226,589329277375936477927898816520),(227,4543789653634977961705397728493716),(229,65289115531152180200521876),(230,8449581680389965119635),(235,123709823361169),(238,123709554892945),(240,15839584464),(241,1139541012214743126),(242,1035951066376306729),(243,8449473576404574740628),(244,125358688239702),(245,9261130317297867784340),(246,968389382095954073),(248,1040432130780635289),(249,120960977617050),(250,1062975419295572101),(259,126459139260440),(264,125358553489492),(266,1013428677709660317),(269,10847144917140509089798),(273,824255500174696583),(282,118761685328007),(286,1540281106178498585),(287,8449568167941815607444),(294,1040432130579267737),(298,126459139506230),(301,1071976571437711533),(303,12483674284),(305,262474421489161483201370275844),(307,12819341489),(308,1040457421158785193),(309,137454926880927),(311,16980123831),(316,58337386136381010359820311),(317,123708548587673),(318,8449559153044570308740),(319,7969952819276588228756),(320,13893181616),(326,26296350433634148407255060),(328,114362028630192),(329,1022438075987951764),(331,2679079),(332,69218862422775455957721223),(335,12953534641),(337,126459139588160),(338,869298093518217369),(340,64987179210648400935698580),(348,15237573608719084118071),(349,609132393755537921765214331030),(355,118761685917903),(360,28412966809682178847457300),(361,69218825493250814065942697),(365,846777897163456660),(370,8043730788922128744582),(372,126457260441652),(378,9335034403677772824780),(380,981897982156111924),(381,16779083944),(383,1040432130579177619),(384,9298028290349390544948),(386,8375677594009993519254),(389,69822587354720234819076232),(390,9002880402215824334996),(395,120410818732189),(396,972891882211803271),(397,119860794826885),(398,1013430876867518665),(399,127007486189744),(400,972895730300821639),(401,1013428127752855750),(408,9335047913926496157736),(409,1013430876397641885),(412,15503728823),(414,8449568153646822473861),(415,138553767764175),(416,15237474527328594223126),(418,74357424381469331744735432),(421,1108009217821417670),(422,103915996954781),(423,127008962699471),(424,1103502869683200157),(429,1108010317400170694),(430,1026926830597570717),(431,7084401004151520624668),(432,134704671678662),(433,8449626720235536687237),(434,76167344708611022822998088),(435,74357719596934550942761128),(437,1135012671898681500),(438,15503827137),(440,16980418748),(442,563009332753899549),(443,4612068869479248314397),(445,1040457422366949576),(446,7416419875081774465177),(448,123709823770784),(449,1099005318040944813),(451,69521536635568977767620768),(454,105015642783903),(455,15436677221),(456,9076770979991910400132),(457,972895726811005060),(458,6715326495144419672197),(460,12819202207),(461,73752924623188422783451269),(465,5111721882547674288205326105936020),(466,15504023687),(467,68916741666347340694462600),(472,963883583378194484),(473,15436906696),(475,15436906537),(477,8449568153646822228101),(481,139102583685172),(482,135255903830185),(483,1013416031178530975),(484,3791296842547965798876687812898302277837701124),(485,137454926880940),(486,108311694327940),(487,109411205955716),(488,116008275722372),(489,124804368744580),(491,9076608800374458679348),(492,98962556772404),(493,8523220015354763010198),(498,73752444949314405024342149),(500,1031444175731146949),(503,954875284611965060),(504,138548666179608),(505,564564738657337360201624387716),(507,1071980420802355398),(508,1040457422299799716),(510,12027736546106405347334),(518,8486470657790193090694),(520,1035942826683719814),(521,963883583378350214),(522,1035941177416278150),(523,1035945575462789254),(524,1035945575865442438),(526,1013428676904665284),(527,1013427027301343385),(528,1108005919353659542),(530,1013430327178862752),(537,66498890031625530464845957),(544,118761685434515),(545,869278299288141848),(547,112709740839044),(549,1819512527466643500),(550,113809252466820),(552,7896017197252722999317),(553,120406322233476),(554,1008926177124515936),(555,8523251547150365327510),(557,8117540287063797563573),(558,130567973429475023482552332),(564,1040455772226904199),(567,112713432170669),(571,139103523209268),(572,139105000005820),(574,2072807),(575,15436906723),(578,8523368650087397916807),(580,139103590604993),(584,1892521),(585,8117553797861740028052),(593,950370032562618505),(595,1531274456948449348),(596,869291495843684413),(597,1031430429688012936),(598,810733705035423879),(605,981902380739747986),(610,9335083944373252595860),(611,15436677288),(613,73752555643291296035217556),(616,990910679573102740),(617,8449626716386238996613),(619,567041827846181653771925487748),(620,139105000005852),(622,127008962437295),(623,8301904129064263073949),(625,74356059178275094559817878),(627,2029380558681591226393),(628,1099005318041018564),(630,1013428127551529110),(631,972894630655205523),(642,4543789653634645920312620712378516),(645,9002984002600916123795),(648,76169742915970285777748092),(649,12617964804669589348377),(650,869294245227577508),(653,1135030266232430748),(654,1013420430231675033),(660,12819292332),(672,138550545227828),(673,4612172453919945285661),(676,824251651548455047),(677,7859218305040390627481),(678,16443564239),(681,1135030266232471708),(682,1540282755446382614),(685,981902929958609095),(692,1031448572972146821),(694,139103590695108),(696,869295344537772182),(697,1013428675495067700),(702,1135037413527748780),(704,16980304079),(705,8449473576404574740544),(709,129757741613220),(711,26296534923593984560586772),(715,1535760461839237140),(718,9076838540037124972679),(719,130857387475110),(721,332153477494243710764112797055557597061252),(728,815247201609703581),(729,15504023750),(730,14429986988),(731,129756332417223),(732,972891882211819653),(733,105565196656692),(741,7121298993149788815517),(742,968391031027835033),(743,8302030245798761365556),(749,869295894964707481),(750,106115020169376),(763,137451437220012),(764,106114952101929),(765,1108016364915269807),(766,968386633316966576),(769,125907840344240),(772,105015240130715),(796,9224362942036186472595),(798,981897982156128310),(799,819741999438700567),(805,74357940935341591244529842),(808,9076653871010986516646),(817,139104060407996),(824,1949886),(826,106115624247465),(830,113812943741087),(831,28412966877236173258014740),(832,1878051627853299732),(833,16980492503),(837,7748447747163028619411),(838,12544222866021097381908),(839,5111771402567281864138860839272596),(840,3547445),(841,2287643992259098345492),(842,869295345343078550),(846,828759099802173573),(847,3514649),(848,3547417),(849,3219739),(852,3547421),(853,3514655),(855,7822122094977765023765),(856,8302025735049220522000),(858,74659618924862195027583140),(859,122407650373614628820762655),(860,954848886466486293),(862,128452353245149422426816524),(864,2531609),(867,106115557138606),(868,139103590449316),(871,3547447),(873,611611296037914189755713912985),(874,7969952822025367494789),(875,3350847),(876,8744747577974843482260),(878,10330568524683177787400),(880,68009936535594184767340680),(882,3285329),(884,1013430876733186201),(885,8302025742199402438809),(886,1139531116745236676),(887,1026940575633997924),(888,981897982156013608),(890,1026900988382969956),(891,900800198816596040),(892,954843394345042004),(893,864771401797632064),(894,1134987379439861884),(896,1031448023216267433),(899,3514709),(901,123709823819977),(903,981901280825409620),(904,3514711),(906,18135916674775919785852948),(907,7121289988698641997972),(910,963850593599782998),(914,819735405523927094),(915,1108004270019068039),(916,127008962502831),(917,1035908187637710950),(918,684627416702812184),(919,16778715308),(920,1008886589873487968),(921,16980418756),(922,833265441161150488),(924,657604719426961424),(925,262472306053458110236139733022),(927,959376134184804486),(929,869298094524981415),(934,120410953269398),(938,6198808653876867432469),(939,65289927187903518518485139),(948,1126035159524958375),(970,1134992872366907445),(978,11437373172956055117849),(983,9298028309044914290812),(991,7933036810931807658129),(992,1112492474403037348),(994,10330316306611169271816),(996,15302459560),(997,10330559516384411435016),(1000,8486204891529061244949),(1001,954875284611965077),(1002,123708548317337),(1008,8412417914134711410709),(1009,8449581680390435315848),(1021,106115355779241),(1022,1139536056761712694),(1032,604183654732200676539210301577),(1040,1040432680737775752),(1049,7083982109455409184792),(1051,72241804197143180798927044),(1053,75566866777478066511241399),(1054,15503769766),(1055,8486204919017993052181),(1058,604183958513321708272353575044),(1060,15436906664),(1061,15504023718),(1062,623990997887383082222459519124),(1063,1013416031648350367),(1064,981897982155882520),(1066,130857253478605),(1073,16778797239),(1084,981902380337037398),(1089,1126023058587910198),(1093,126458870366249),(1096,76167972019532010070442038),(1100,12953575596),(1102,3579060201952221798408),(1103,11363577188362450542617),(1106,118761685926086),(1107,3383639),(1108,3383607),(1110,18740379584583234373206036),(1111,25691961310803128658108438),(1112,10330568524683647590420),(1113,1949907),(1115,1071983720075550921),(1116,126458870956128),(1118,1396149973036736534),(1119,11437373172956055117855),(1121,118761685926038),(1123,1112523264218669252),(1125,11363464594523139842073),(1126,1035932930072174726),(1129,972895730301067411),(1130,8117540287063797440665),(1133,139102986444981),(1135,7969862734086948462728),(1138,118761685950614),(1139,977365238222078024),(1141,9298285048309339881502),(1142,8301904131263621701780),(1143,16779108542),(1145,76473007717332334281031812),(1146,828762948696793238),(1147,3416405),(1148,120411020517574),(1150,1022421581367271574),(1153,1099008066954502340),(1154,126459139850336),(1155,75867068878839691840135316),(1156,1112492474403037332),(1157,106115221594272),(1158,126459139489844),(1160,824253301151441046),(1162,1387138925356941332),(1164,139104060145843),(1168,9002970478057333629075),(1169,869299194305118377),(1170,968384434159108228),(1171,139105000005825),(1173,1139548159443902652),(1174,1031442526463664276),(1175,123709823836361),(1176,869295894964723865),(1177,1540340480276619286),(1178,828762948696899734),(1180,106115557081245),(1181,1071983720276615343),(1182,1135037963283595468),(1183,8301904129064263000223),(1184,139101174472878),(1185,3416373),(1188,25692699239112873404039188),(1190,7010591510958125162646),(1191,16510189727),(1192,7895931627206777421888),(1193,869295894495002760),(1195,135255903707313),(1196,16510361772),(1197,7121235938906178003079),(1198,73752924623208216073109653),(1199,1139534415280079053),(1201,1013428677374107801),(1202,8449599694789079015572),(1203,8523301086745796616327),(1204,130855844028613),(1207,869294245496037512),(1209,2287643992258964013076),(1210,1031448573777617060),(1211,1071957877995151496),(1214,123708548440233),(1217,7121303501147932459156),(1218,123708548309145),(1219,1139545958608470197),(1220,1400667318371532822),(1223,139101174489269),(1225,15839584432),(1226,15973613741),(1227,15503728817),(1228,16845750444),(1229,8449581680390569533588),(1230,810733700538114069),(1232,10330613552982870114321),(1235,1040433780048076967),(1236,11363577185613537116185),(1238,9002839869819446468756),(1239,1135034114992636076),(1240,1031448573777313925),(1242,1135026966690889852),(1244,26297272838392927807021076),(1245,1139528917520589001),(1246,27808430166941764950343700),(1248,8264952076524132671509),(1249,9224227824150620070042),(1250,11437373174605322436639),(1251,139104731644094),(1253,1396146124611698710),(1254,7969952822025031950489),(1255,16980435151),(1256,1035947774888738918),(1257,135255903658143),(1258,1108009217821417622),(1260,7084252354570109820981),(1261,5111771392894879038909064716451988),(1262,15973589168),(1263,138548666441752),(1264,6715317487940734992405),(1265,127008694149296),(1267,1013416031178530973),(1268,1013416031312748701),(1270,3468402264857574031380),(1271,869298644079460476),(1273,8449491592453157101716),(1274,65289853477490068022427795),(1275,27808503967456349481631766),(1276,604180027954741832651149353093),(1278,130307497402559),(1279,1099004218327802025),(1280,123709555335328),(1281,1013430327178428573),(1282,16980435134),(1284,75564874317425281745617030),(1285,125907236135076),(1286,9002961468658854166676),(1287,846777897163235461),(1288,125907236135081),(1289,15436677161),(1290,1031430430090764457),(1292,10330307299411780313096),(1295,15973769406),(1296,1022418282630906004),(1297,125357748830262),(1298,1126035159524974767),(1299,16510279852),(1300,130856984846512),(1301,9298023808193663434908),(1303,130856984895664),(1305,125907840344228),(1306,74357940935336641697374386),(1307,1499308),(1308,7859218307238809895077),(1310,1013428676904665224),(1312,12544348967910376710169),(1315,12544348966810663952413),(1316,1135011022027219100),(1321,16510337196),(1323,9297978755151536250903),(1325,1433759),(1326,7896021713497137275014),(1327,123709823844559),(1329,138553767559292),(1330,1040457420756091049),(1332,105563317837848),(1334,1013420430365892761),(1336,810733705034899477),(1337,16980304062),(1338,106115690315806),(1339,8412526029114077519893),(1340,227806659189820762165157765140),(1342,139102650900639),(1344,123158188236896),(1346,105565331103798),(1347,972895731106570441),(1348,105563720491038),(1349,981897982156210240),(1350,1531345375045763092),(1351,864771401797632125),(1352,11437260579116744433689),(1353,12483698857),(1354,1139544860976062652),(1356,972891332455989384),(1358,9002880406064719110292),(1359,1108003720128962710),(1360,16980435159),(1363,137455463948487),(1364,12953510069),(1365,139103590424767),(1367,869298644079050780),(1371,15503851696),(1372,1892542),(1373,134702322122836),(1374,569517103277397695814928760966),(1375,127008761372873),(1376,4665511347147453021144332090482857),(1379,76170185763930494244798588),(1380,138004682899630),(1381,9261364504478491115668),(1383,1556655),(1384,16913006689),(1388,1108012517094252719),(1391,6308091860250353609142682482032660),(1394,869299194304913553),(1396,9297920205609078169724),(1397,604183958513321706073128992900),(1398,604183655912936430039030988932),(1405,8449545647194900054152),(1406,227806659189820762165157797913),(1408,135805055565988),(1409,69520023849408354581545094),(1411,227806659927582437072812818452),(1412,309510702520417535216155017236),(1415,936859236565573641),(1417,137455463809199),(1420,7895918079571503816727),(1421,125908041466029),(1425,569507430690105025281710424198),(1426,38219645829515324900525410516932485265),(1430,1391626030229389320),(1434,125908041703600),(1440,12617996332616766644255),(1442,7969822190145161560199),(1446,1099004218327867565),(1448,9076770979996407218326),(1450,125359359328352),(1454,129757473218736),(1456,123709555286176),(1457,123709488177312),(1460,75566940623003906559590578),(1463,73751743860435318383739014),(1480,73752924452054386326446228),(1482,123709823385745),(1486,1108012517094449353),(1487,127008761307337),(1490,8449455562006065258644),(1491,2048231),(1500,1695934),(1508,8449437547607555735699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970120 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8142c4827305c5 0x137412f40ad8c4e 0x15ec05480a3015a 0x12ec51a40a3857a) (w 0x170c22782e304be 0x15a42c4841312ba 0x2a631380030412 0xf3a114c67b0e61)) (q (w 0x166449d822b0152 0xaf42bd86350b36 0xf32054c5d10146 0x1634015895d08d2) (w 0xaf42bd8205015a 0x2d32056c0a30c4e 0x26c41e6425d8c4e 0xf3c10482d58b1a))) (q (q (w 0x15ec2cd85990456 0x18d405480a30c4e 0x17442cc40a98ba2 0x824179c3cf0457) (w 0x18d42bd80a305aa 0x103c2ce42d58c4e 0x18d411544678c6a 0x2b6412f422b8af6)) (q (w 0x16341f580070c96 0x18d405683cf0412 0xb540518627057a 0x8ac205857b08ce) (w 0x26b449a40a38152 0x276441a40a9857a 0x161a056c2cd0f2a 0x11c2115c62507d2)))) (q (q (q (w 0x14cc2564025804a 0xb3625884d5099e 0xb5629585370de1 0xe0e31283e30705) (w 0x86e1fe82970435 0xd3214bc0b71431 0x2e94426859b0442 0x189c0ff895d0d6a)) (q (w 0x1f7a1f4c3130af6 0x165417743eb8922 0x119e3128b6887fb 0xbba234c62f13a9) (w 0x11c625280f31312 0x3a225bc6291241 0x14dc08c40e986a6 0x6de31281b68233))) (q (q (w 0x218a1ddc0db0775 0x18a40bd44bb8c8e 0xa46133829082f7 0x224a019c0330435) (w 0x1ee210dc8650b4a 0x22322cec7bb0b42 0x207230fc8930b42 0xca319c8130b4a)) (q (w 0x2f4405403388e6 0x8dc01946438f0a 0x1c3436e85130aaa 0xce07984a50d36) (w 0x23dc44f86550981 0xbb417580331286 0x129405e82b715be 0x2c3c270403381e6))))) (q (q (q (q (w 0x1c3434d84a50f96 0x1e8c4be834c846f 0x28544d38514869b 0x14562bd825d03fe) (w 0x191615b8adf05d9 0x962e080251465 0x72324c2ab1635 0x2b9430186c706aa)) (q (w 0xf7c274401d8562 0x192e1e785b289d3 0x193e006800b000e 0xd9a32bc57b173e) (w 0x17be2f7859b0506 0x17ba32cc2b706ed 0x170427485ff0ba2 0x12442bd849b0cae))) (q (q (w 0x193c2e081e08bdf 0x126c2f78635173a 0x191c5d341e18af6 0x150e2a183768bdf) (w 0x224a0f0c5ef03c1 0x196e3fa86578b4e 0x26f232ec52f0665 0xcdc32a83bd0346)) (q (w 0x2854538878d005e 0x17d42e1825f1132 0x12943c5897d055a 0x197e079811d0936) (w 0x94c32986bd0e75 0x54c243837902ea 0x1a8c37286d70022 0x1c6438d871f01d6)))) (q (q (q (w 0xbbc07a82b907aa 0x16542c984350aba 0x144c02483f508e6 0x1a8435488a70dba) (w 0x1c140da81a50d9e 0x27b44de87090dfe 0x197c2938a410172 0x106c252855f0b4e)) (q (w 0x4633c80f30936 0x1d843dd838b0039 0x26f40d181b5034a 0xcc2938809003b) (w 0x4444787a1107e 0x126c20d84a50cba 0x1bc28781e10afe 0x1fa075c0f3023a))) (q (q (w 0x2640ff85c307ce 0x1fe41fa85f5086a 0x27c28982af00d2 0x6d434888a70ea6) (w 0x26f438486ff0346 0x1e442938a410172 0x19ba034c0f3094a 0xdcc0ff83d51602)) (q (w 0x23dc17787f90986 0x195434d8595005e 0x2b7c4de88b11372 0x20c4079857f094a) (w 0x1fe33c85a70fbe 0x186415f825d04bd 0x7fc1af809985c6 0x2c405e87f90c4e)))))) (q (q (q (q (q (w 0x14bc2ba81a300fe 0x1f7c4be806902de 0x19e4075882f0b4e 0x191c03781e10936) (w 0x160c32c87f880d3 0x20bc41985a70fbe 0x28543b640eb8ee2 0x16f42e1854304be)) (q (w 0x1dac4be82ad0bea 0x19743c087650b4e 0x3aa0a9c49b04f6 0x157c03481530cf2) (w 0x1a60f0841b094a 0xf5452b852113ed 0x14744c2856f07ea 0x129400a850314da))) (q (q (w 0x4c000416f8936 0x19d441a89c50742 0x3d41b982b71016 0x16541fd82ef05da) (w 0x1a8445383410a26 0x1fd438486ff0d9e 0x262000c0f30b4e 0x190c1a6862703fe)) (q (w 0x4e3c280b10172 0x19bc40581ff1601 0xbbc1768373056e 0x2642ca89b88133) (w 0x14841ea85750346 0x4c56f84c10986 0x5bc3c280f30002 0x224c2d387f512fa)))) (q (q (q (w 0x542af8069112a 0x7842bf849b094a 0x6323806f0a1e 0x58c47b8a8d03e5) (w 0x48c392869b0972 0x97c024806300b6 0x25f424d8a11086a 0x16f42a187f680d3)) (q (w 0x68c3c785f50bba 0x2034090865d055a 0x130c38486790d42 0x5440f849b094a) (w 0x1974520878e8133 0x19e4386880d11ee 0x207c24d84a509c2 0xf5403440f5802a))) (q (q (w 0x203432e89e10132 0x129407a83f50cf2 0x1f7400a881f0936 0x40f0881d0b4e) (w 0x14640cf4069823a 0x203413c838b0aea 0x1a4073863f0cf2 0x440f849b0abe)) (q (w 0x54c5424069802a 0x54000881f00d2 0x1f7a000c1e1094a 0x196a034c82f0b4e) (w 0x2d7415380690cf2 0x191c33785290b86 0x2c1a04cc6310976 0x26400040f581de))))) (q (q (q (q (w 0x289a000c1e1002a 0x175c4da83df1422 0x194204cc631078a 0x126c04c41238a52) (w 0x224c2d387f50002 0x26e204cc01503c2 0x19f40cc837307fa 0x175c15682af0ce2)) (q (w 0x1e920a9c0f30502 0x202c41a802f073e 0x28cc30181ff055a 0x3cc56f8153136a) (w 0x25f40b787850026 0x169c3fa8099103e 0x5444a88531126 0x4e00081e10afe))) (q (q (w 0x19e434889a90ff1 0x29a425285130e26 0x90c21a83f5150a 0x7fc0f783df055a) (w 0xa0442840999466 0x8dc32a868082a7 0x285417c802f017a 0x2a2c12f80f3079a)) (q (w 0x18f400680070016 0x4252897d0502 0x126c2fa85c30c06 0x180c0a980130cf2) (w 0x2e443fc41538002 0x66403f88af0162 0xdcc148832d0bfe 0x2a4c33883c50cfa)))) (q (q (q (w 0x20bc2eb80f31332 0x19e43b88a8b101a 0xab4037800103c2 0x26415782a7053a) (w 0x1fe0a9849b0026 0xa042eb83ab0ce1 0x11640a9c6f10133 0x2d43ed82631216)) (q (w 0x5be3f880bb017a 0x26f40bac5210665 0x16c43a787a7035a 0xef415082ab0562) (w 0xdcc15b87db06aa 0x5bc56f82ef05da 0x1fc424d84a50b2a 0x13020b7c1d901e6))) (q (q (w 0x1c3447b849b02ea 0x5d607984a509c2 0x1f6c485813f02a5 0x7640b78175017a) (w 0x19e43ef80010022 0x4c2bf81e10fde 0x1bc41b98bb88023 0xf2410c813f08e2)) (q (w 0x1e2c00c80b503b2 0x23dc52084a70982 0x425284e10e1a 0x1fc433c87df01e6) (w 0x106c2bf81e10fde 0x44291843d087e 0x53437840198026 0x229c11e87a7027e))))))) (q (q (q (q (q (q (w 0x2ec0ec83c90dfe 0x10fc3b587f10eaa 0x2bec37840b5887a 0x1e9c36e814d0092) (w 0x27b438485590d42 0xfec04680b50982 0x641fa85950b26 0x1f7c00885230c76)) (q (w 0x1dac3f780f30cf2 0x106c252807f0fba 0x40f0857f0936 0x2742008c06f0026) (w 0x764485813f0132 0x20fc293801c8033 0x1a400c87810f42 0xcc40480f30cf2))) (q (q (w 0x169c4478781103a 0x129403780110466 0x7842bf849b0836 0x20ba008c0130002) (w 0x126c33c8a370c92 0x66008801303c2 0xa9c1328a330de1 0x170c4ca8b5d0bae)) (q (w 0x762d38a370936 0x4600c80110002 0x9ec075801d1019 0x19e408e841b0abe) (w 0x4c00081e1094a 0x19e400940018022 0x4c13d882e8027 0x60f080110002)))) (q (q (q (w 0x460008015067d 0x4e0ec835d0779 0xdd440486c700f1 0x176444c80130f42) (w 0x28a400a861f0b92 0x212415685f50b7a 0x2c22009c49b0002 0x1eec32e87a1107e)) (q (w 0x9cc0d4884f0c7e 0x4400989d10afa 0x81c00a861f094a 0xab424d85f504f6) (w 0x1ee2008c0011092 0xdd448683c701ea 0x187c25285270172 0x16f413d8207002a))) (q (q (w 0x442482ad0bea 0x4e00885a10936 0xbc56f84a905d5 0x29dc40380f3056e) (w 0x7644f489e704aa 0x222442380130f3e 0xab410380110b42 0x442483b704f6)) (q (w 0x4433c82a28023 0x4600080150c3e 0x4e44685ad0fe9 0x265c3ef85ad1059) (w 0x660098679156e 0x14742e889691279 0x2ada00ec49b0032 0x19e43b8802f932e))))) (q (q (q (q (w 0x126c00a801d0f0a 0x62019c0110002 0x424d80150922 0xa0c2cd40018022) (w 0x4631686111332 0x5dc32785ab0ddd 0x17bc4ca848d092e 0xbdc33740198ba2)) (q (w 0x92c1288231119a 0xc00380230c8e 0x17d4246849707de 0xa9c2e18a1103f6) (w 0x95c00c84c70766 0x12f40008a370033 0x1f24394899880d3 0x17442488ba70ce2))) (q (q (w 0x236246848080ff 0x17cc2e082391089 0x29c434940998bd6 0x7fc11d8573028e) (w 0x159c2b5852f03de 0x2c1f781f30b1a 0x182c0468099092e 0xf4197866b0bfe)) (q (w 0xc01c8041008a 0xa24118825f1332 0xdcc45984bd0426 0x2fc3c3403d8ce2) (w 0x22a438388bf0982 0x14bc05686bf0d8a 0xadc25280150a42 0x74c5348784811b)))) (q (q (q (w 0x2c405e818d0133 0x295c07b8a88816b 0xda40b280b512e6 0xba404681f3065e) (w 0x19ac58081ef03fe 0x2c1f7807d0c8e 0x5424684970942 0x1fc31983b3098e)) (q (w 0x22641b988b300d2 0x400c86710732 0x2d60018009097a 0x245205dc08d03e5) (w 0x2640c140eb830e 0x154407580b1017a 0x295a04cc4bd0a42 0x3d617588bf1512))) (q (q (w 0x2b605686bf1152 0x297c2ba850903a6 0xadc05d800b0132 0x16340f781ff05d2) (w 0x17fc30583ef00fa 0xa442e082af0c12 0x2d42f585f3078a 0x129400a84db0006)) (q (w 0x1fc31983b3098e 0x22641b988b300d2 0x400c86710732 0x16940bb4099897a) (w 0xabc04540b593a2 0x123424085f3051e 0xadc00a80ac8117 0x2b40468638815b)))))) (q (q (q (q (q (w 0x7fc10082e908a6 0x18cc1d984c703de 0x3d2056c001016a 0xadc25f87090d9e) (w 0xb8c0f982e90a42 0xfbc1cd82670c12 0x183c2c6895d07aa 0x19ac2ff860b015a)) (q (w 0x215404580b50c8e 0xe6401e8099082e 0x19c445983731132 0x131c252801509b6) (w 0x6403f86330766 0xf60008069097a 0x22e3cb85a50f41 0x1e5433c858f0f79))) (q (q (w 0x20d204cc0bf002a 0x54045809906ee 0x62a04cc2b7094a 0x185c4ae858d004e) (w 0xcbc297835103e6 0xfc439a4027864a 0x178c2bb81a31162 0x1c2435087d30b16)) (q (w 0x185c0f985210982 0xc4c058895d0a12 0xba431381a705c6 0x5426d80270132) (w 0xecc50984c7094a 0x175c05a80690c66 0xcbc1cc889900fe 0x176412f832d064a)))) (q (q (q (w 0x425e8019007a 0x62c0e980e0804f 0x2340eb807d0312 0x2b417480090132) (w 0x9c0f781ff0402 0x22641cc832f064a 0x18cc1d984c706e6 0x17644cc825f00d2)) (q (w 0x1fc01e85d7016a 0x9e00084bd0032 0x15bc04c81df0a11 0x14640b0815d0aea) (w 0x1f600084bd09b6 0x14bc07580bf0115 0x178c03e81f30a42 0x80417483ef0b0e))) (q (q (w 0x131c25281ef03fe 0x97c03486330766 0xf42eb80b50bb2 0x183430585ff00fe) (w 0x12f400c802714a6 0xc591407d8002 0x16241f780230bca 0x17fc305807d1602)) (q (w 0x131c034802714a6 0x12f400c807f0766 0x9e01e85d90002 0x74c0e4809905d1) (w 0x15bc284813703ce 0x1a431984db0aea 0xecc24b8b35055a 0x6403f84c7004e))))) (q (q (q (q (w 0x3aa01ec001097a 0x7bc0ff82e9017e 0x14fc232808b0b16 0x9c2e0803d0a42) (w 0x1fc26383b30c66 0x129425e801900d2 0x7fc57540018002 0x9e2bd862704d2)) (q (w 0xf643285af0fe9 0x162401185e504a1 0x9a40ff802707d2 0xc4c28a857b0c4e) (w 0x1a612b8a2a804f 0x1f641380011051 0x1cc203fc3431195 0x5da046c0ff020e))) (q (q (w 0x1c9a04cc48f0932 0x31c0b540ad8c5e 0x25344ff825e816b 0x2ee17e82c311fa) (w 0x26d2070c0310fe9 0x3d6300864709d2 0x15ec425828b06cd 0x4c449862d0ba2)) (q (w 0x21ea09bc2330b4e 0x13e409fc8710002 0xdcc53c415389fe 0x5960cd836082bb) (w 0x5ae258852b02f9 0x7fc50a87fb0491 0x6fc3b1416f861e 0x6ec3ab813e82eb)))) (q (q (q (w 0x54c035812d15d2 0x54c0e48148827f 0x70c15585b0830f 0x6262ab87bd14b6) (w 0x62e07380f30601 0x1e603c896f1131 0x4dc04b849f0079 0x1d8c54e81d50562)) (q (w 0x1fd400989a10c4e 0x1a84092804900f2 0x6240c585550e26 0x2e432187a3155e) (w 0x444280b1017a 0x15844de4079823a 0x2ea04bc4a50cfe 0x1fd418488f50c0e))) (q (q (w 0xce4449861f0b4e 0x207c53a87bd0c62 0x25c07380f301de 0x44428ad100f2) (w 0x2b9452d893880f3 0x20d40df87630716 0x1ef40dc87a30382 0x444280790362)) (q (w 0x25e2ed8ad080f3 0xbb419b82a514ad 0x4de40f82b70112 0x94411381ff0c3d) (w 0x33c0608ae90dfa 0x2c410981371016 0x304075880a826f 0x1a7412486fd03de)))))))) (q (q (q (q (q (q (q (w 0x19ec41a813712b6 0x1a3438486cf0d22 0x129404b87a30a4a 0x1e43c28001110a) (w 0x2b4204bc81f0162 0x444280eb855a 0x9940a84097812e 0x1bf444885490446)) (q (w 0x4ac488413785ce 0x94410d8101054e 0xc014802b049a 0x2b42015cae9026e) (w 0xac07e82c50d2a 0x444284db012e 0x2b42015c0790f0a 0x22140158097862a))) (q (q (w 0xae03c87850002 0x1e1400080971109 0xdf410d409780f2 0xbfc30f4101849a) (w 0x4040fc81fb026e 0x4ae56888848203 0x80412841518002 0x187c5748137055a)) (q (w 0x40448881f101fa 0x176c524874281fb 0x12ac15680410462 0x86c30f806b0322) (w 0x27f4532410181fa 0x40409bc2ad1326 0x1e43c2809702a2 0x1ac4bb89ae8313)))) (q (q (q (w 0x62453182ad0ba2 0x25c03c87850202 0x174430f410182a2 0xf5424189f30be6) (w 0xab440584bf0aca 0x229c05f88f70e42 0x14945a089ed0e1a 0x1ef452b87a30aae)) (q (w 0x14140e381a303a2 0x54407e881f0202 0x12f426d802b012e 0x1e140008885094a) (w 0x17ec4da402b80f2 0x18b419c836d045a 0x212c5cf8ad10ba2 0x169c449857b074a))) (q (q (w 0xac3fa8013007a 0x1442015c001110a 0x191c337407980c2 0x298c00e861e812f) (w 0x20d4426867b110a 0x4fc370401d8626 0x21c400e8313008e 0x1a412f401d8056)) (q (w 0x1a2c25b89ad0652 0x4aa07ec4b30582 0x3f4574814502a6 0x21c4189801d1576) (w 0x54c0ac40fd8056 0xc4c00e80fd008e 0x224a00ec02b10e2 0x219414a85a90baa))))) (q (q (q (q (w 0xd601c8059006a 0xd437e80c300e1 0xcf44f783b50752 0x2aec438881105be) (w 0x76c0a287f50056 0x16401e40358286 0x186c16080d10dfa 0x2aec4388145006a)) (q (w 0x140401e40358056 0x740158871006a 0x11e2d6888c806b 0x743fa817b07c6) (w 0x19ba07ec02b10e2 0x1a3c4cd85170da6 0x21c400e8abb11aa 0x118421d41018056))) (q (q (w 0xb8451c83a309a2 0xd4c1d481010c36 0xd4098812d01fa 0xac4388abb003a) (w 0x1ebc00e803d03be 0x34430d89f881fb 0x16ca095c0fb0203 0x82c06481cd0856)) (q (w 0xe0c1fc805d0dfa 0xf400983e300aa 0x1763fa85a71126 0xb04098c62d08cd) (w 0x1cfc24986fd0a2e 0x12c41f1857b0ad2 0x1ef41cc88ee82a3 0xbc423341598aae)))) (q (q (q (w 0xe341ed84570c6a 0x3cc077881f0f7a 0x2dc0ac82d101ce 0x14cc28b87a30372) (w 0x202c105802912ca 0x21ec4da84b102a2 0x10d427983f50802 0x15402e843b06ca)) (q (w 0xfe41f1838309d2 0x16bc00984bd0c4a 0x127c2d388930b5a 0x21ea02ac7f5007a) (w 0x21c4015805d957e 0x15ec01e878500aa 0x4c3fa85a71126 0x3be20287be80ab))) (q (q (w 0x21ec015806710e1 0x4c24f805501de 0x1fd42d38893007a 0x12c4014899a80ab) (w 0x122c20489b50dfa 0x30c03c843b086e 0x13a41f183f90a02 0x10a42d940678c4a)) (q (w 0xf8c1fc802909aa 0x13a424589b50962 0x3be01588710c4a 0xdcc31680f50cd9) (w 0x82c051881f038a 0x178c44281bf01de 0xe0c1fc849b0916 0x1341f186251206)))))) (q (q (q (q (q (w 0x19c3c280550ec6 0x169c449802b10e2 0x28e009803d0fea 0x144e9826b0591) (w 0x227410584670f7a 0x26d41fa81510962 0xe942d985d101ea 0xfe42bd8b9f0c5a)) (q (w 0x13431284e90706 0x19c3c280550ec6 0x169c449802b10e2 0x136009803d0fea) (w 0x5ac27e80871369 0x13a4051804d110a 0xac438862507c6 0x169c449803d0026))) (q (q (w 0x224c2bd805d0fea 0x1fd4009803d0b4e 0x41c07f86fc8027 0x258c24689b4807b) (w 0x7240a981a1084a 0x12c429586ea809b 0x134422f856e80ab 0x17629b84ff01a6)) (q (w 0x1744da84ff14bd 0xaca033c88500aa 0x19c40b885f3050a 0x123427f85d703ba) (w 0xc44189804d010f 0x15402e89b5060e 0xb9c043404d910a 0x63c02a805d136a)))) (q (q (q (w 0x4144ed8a08810f 0x21c40f80a9057a 0x14ec06981eb0c52 0x21e026888500ce) (w 0x7240c3812b0285 0x221427f862901a6 0x260c03b40a3809a 0x13fc069808703be)) (q (w 0x221402a805d136a 0x1de05187bd009a 0x241c3178aa71149 0x7443d81df00d2) (w 0x50c09f814880d3 0x12bc09c8b6f00d2 0x1dc00e887b0b9a 0x26d4033853b009a))) (q (q (w 0x221427f805500ba 0x3f200ec62901a6 0x297433d88350196 0x40401e80fb10f6) (w 0x34c0a18b450292 0x20d2026c01d0c52 0x13402ac3110cf6 0x27d403c404d803a)) (q (w 0x1760698145010a 0x7402e831115a1 0x15602a801c80bb 0x1734011823500e1) (w 0x76c0e8803510f6 0x8e0698145009a 0x8c01acad10039 0x512011c05d00aa))))) (q (q (q (q (w 0x34c18981bb15d2 0x19ba011c05d0046 0xb8428b83a90c1e 0xf4016868f16de) (w 0x3942e684af020e 0xd446f80fd10f6 0x742af862901a6 0x134011812d025e)) (q (w 0x7633d801c8047 0x20d407e81d10f5d 0x13d443d80d3003a 0x86a00ec0550046) (w 0x8e00e8a63004e 0x101c03581ff074d 0x21ec27d80c10dfa 0x33c00e88710056))) (q (q (w 0x9442f388b6804f 0x2c0a01acb030b72 0x7f45108035080a 0xaa40848107007a) (w 0xac43d84fb0626 0xd6035801d10e2 0x28f444280eb04a1 0x1bf4203806b0626)) (q (w 0x21ec06784fb0182 0x9c00e88710056 0x1804565401d806a 0xd63028a0c804f) (w 0x110200ec01d0045 0x242a011c4f901fe 0x74009404d8622 0x1561d4866e803b)))) (q (q (q (w 0x150202ec2250615 0x18140b240678786 0xf9c031843a80d3 0x9f4010897480e3) (w 0x266441d40778c2e 0x11f4405407984be 0xf6440240858cf2 0x202c2448476810f)) (q (w 0x21c40188050cee 0xf5a043c8050b76 0x21c2af85a10cf2 0x19c40487f90c5e) (w 0x19e3fc80850ff2 0x2162eb89570be5 0x21c033808f0b9e 0x19c24680848147))) (q (q (w 0x1c2c1d84085810e 0x19404380a3010a 0xba40be890c80cb 0x265444c4085810e) (w 0x23c2e785d70ce2 0x194306862d010a 0x2432032c08700ce 0x19c2da80190e02)) (q (w 0x200400088030922 0x1942fc87db010e 0x125c59a406580ce 0x2162eb887880cf) (w 0x126c296853d0bd6 0x21d442c84d90b7e 0x21e32085a10b4a 0x171433182670be1))))))) (q (q (q (q (q (q (w 0x273c43c84970a7a 0x21dc50285ef0ba2 0x1340324087810e 0x23e2d08876809b) (w 0x23a051c49b0149 0x21d40f480a3021e 0x21c43d86791052 0x19c41bf829e8147)) (q (w 0x21da052c5d70502 0x126c01780a98b4e 0xdd449c879a8197 0x2d7444c85bd077a) (w 0xab44be870100ca 0x32e06587e90bba 0x1fa2075c137032d 0x32c42c80eb0b5e))) (q (q (w 0x3ae55c88768197 0x18b42e8857b06cd 0x1fa207ac0a901df 0x1b1c03240a98152) (w 0x3f62d387e881f7 0x2162080cab90151 0x21e40b581058b4a 0x175c08082ad00ce)) (q (w 0x2ae443b80cb10ce 0x3d43f440678ce2 0x1c0408288768197 0xe1444c80cb026e) (w 0x20a405180670712 0x19e043887b0cf2 0xdfc14f8993011d 0x22642e38aab10ea)))) (q (q (q (w 0x28c50280a88147 0x16840f185ec8153 0xab41de89410bb2 0x28c50288770152) (w 0x19ec33b882910f6 0x23a033c06710e6 0x249c43a408f88fa 0x2bf2047c641011e)) (q (w 0x8140f440a38a4e 0x18a416e80e90153 0x27c5488065056a 0x1a6c34c89431152) (w 0x28c43380ed0242 0xbe24d802e8197 0x22641d683a90195 0x1ed41b98385102e))) (q (q (w 0x21cc0ec879b039e 0xe7433b89510ef6 0x19c0d1808f10f6 0xc3405482da8197) (w 0x32c05884510c52 0x226440b80a310ce 0xea41d68389070a 0x25443bd81a306e6)) (q (w 0x1ed40ec879b073a 0x21ec33b8873039e 0x212051c067011e 0x1c2c08c86710a56) (w 0x1e6c05c8867020a 0x1dec43980a303b2 0x23c43d867712a2 0x192042c067073a))))) (q (q (q (q (w 0x27c12f80a9942a 0x21d44a1870112fa 0x169c2d0869b0fd2 0x7643cd81a30242) (w 0x1ed4082808501da 0x25443bd8873039e 0x21ec033839d0cee 0x126c5604067811e)) (q (w 0x6a41398a36810b 0x205c07e82ad16ba 0x21ec33b887300ce 0x28c0758105011e) (w 0x19e4043887a80cf 0x19c414867b10e6 0x21e1ab806480cf 0x23e018867710e1))) (q (q (w 0xe437e80c91791 0x1fec1dd816f04a2 0xc3c01881ff142a 0xc3425b8ac68147) (w 0x32e18786290d8e 0x1cfc21584270a15 0x1754031859f0dfa 0x259c06588210442)) (q (w 0x18a430f8a63055a 0x28e01880a3061e 0x97a065c0c9158d 0xac43840e98656) (w 0x1b0414b40eb90f6 0xa2411840f580fe 0x4060ec821481fb 0x10c2082c62f0841)))) (q (q (q (w 0x266419a412b8806 0x12aa097c25f1132 0xc2402e413980d6 0x4fe235857c80bb) (w 0x50e18e834b0aa1 0x28042bc853f000d 0x50a0a8c1d91406 0x50e222844f07fe)) (q (w 0x54e032899d0d5d 0x1c0acc2ab08dd 0x5440a184bb146e 0x126c13784f70c6e) (w 0x10d4017841882a3 0xc01084450936 0x4094416587c2 0x4a60b28a3303d2))) (q (q (w 0xc031805d1579 0x126c09483e1088a 0xcc3bd405d82a2 0xdb420c40338ef2) (w 0x17427e85370866 0x544001849b088a 0x12ec5dc800680bb 0x1e6202ec05d070a)) (q (w 0x1c3a094c79b0002 0x2ee40a8c8790002 0x1caa0b2c3850976 0xf3404286f10b4e) (w 0x2ee4005800d005e 0x59427e83850976 0x13dc1c8408580ba 0x234c210855a82cb)))))) (q (q (q (q (q (w 0x42e31b84f70216 0x44406a84ed0015 0x592088c63709ee 0x21408886370216) (w 0x4436405d80ba 0x2aa4032408590ee 0x1740ac811e8217 0xab459a83b280bb)) (q (w 0x15d2088c497098e 0x174088416f839e 0x2ee40bb41118672 0x17408883850976) (w 0x5433b802a80bb 0x5c633b885a8223 0x21ec07580a30025 0x5ee01888728147))) (q (q (w 0x5e16780b3002d 0x60a03cc4dd00f1 0x102c2cf40b382da 0x9cc2be416d8ba6) (w 0xb0406482e282fb 0x60e25884ca8193 0x2c620c3c0390b3d 0x2c172418981e6)) (q (w 0x2dc596807e8317 0xd0c0d2871480ff 0xb2c0a987990f66 0xd84553806882a7) (w 0xcc449540698c02 0x65e1aa8064831f 0xbea081c1030395 0x18bc029864108f2)))) (q (q (q (w 0x4443f486770fea 0x14c2c0818e8333 0x18bc33b87f50c82 0x1fa433b80e0831f) (w 0x3860cc87e7031e 0x13520c7c339098d 0x2ae20ccc6010c26 0x63c42580ef0512)) (q (w 0x16d20c7c4c70f92 0x1924424419b8032 0xbc00087e90b6a 0x3843f5818f0936) (w 0x29416a870a833f 0x1fac0c7819f0fce 0x36403240a581c2 0x1bc424b895e81b3))) (q (q (w 0x19e43fa801b0b02 0x29605287de8037 0x1744263401b8036 0x6e00d84f70d06) (w 0x1fa2070c6790149 0x3843fa80310036 0x1fac33d80a48037 0x113c055401b8036)) (q (w 0x2ae1608064814b 0x252070c31100c9 0xb5c1274095858e 0x80c032418f8496) (w 0x69e0fb8064833f 0x1920d4c2dd00c9 0xb7c03241bb85c2 0x7061a38064837f))))) (q (q (q (q (w 0x1920e1c35300c9 0xb8c03240d381a6 0x71e16d8064838b 0x19206ec2cb01b9) (w 0x33c03240c18182 0x36e06d8064819f 0x18aa0e4c62300c9 0x18a403241cb8596)) (q (w 0x7463138064839b 0x1920e9c30f00c9 0xb2c1b741d583fa 0x76e15f806483af) (w 0x1920eec1ff00c9 0x82403241e1840a 0x79e165820a83c7 0xdaa0f4c2cb041d))) (q (q (w 0xb6403241eb8596 0x7de507806483e3 0x1920fec9cd00c9 0x26b403241ff8b9a) (w 0x80e1658a488403 0x192102c9f500c9 0x236c03242098daa 0x83e4c180648417)) (q (w 0x19210ac98700c9 0x2dbc0324219931e 0x46e08d80648443 0x192111c2cb04f9) (w 0x1cfc03240e581ca 0x8b62a58064844b 0x19211bc7c100c9 0xb2c4e0423991da)))) (q (q (q (w 0x9361658a70847b 0x23ca129c90900c9 0xb4c03242578596 0x98e2b4806484bb) (w 0x45a134c6d300c9 0x1c5c03241178596 0x9be22d806484d7 0x168a13cc4ef00c9)) (q (w 0xb2c012427b8596 0x9f628a8064804b 0x12b2141c2cb0599 0x7403242858596) (w 0x9e0138064803b 0x19203bc2cb00ed 0x28c0324035806a 0x32606480648147))) (q (q (w 0x135a065c0cb00c9 0x4e4032428b8596 0x1960c780648273 0x63e2cd89dd0135) (w 0x2a1a0b4c51902d1 0xaea147c4af09e6 0x13dc39381130842 0x14ac147800c852f)) (q (w 0xc8a152c70b0a6e 0xa3c0058007079e 0x1c2c2958537054a 0x1c4009428f895e) (w 0x5e443640718c3e 0x18bc323866a82f3 0x186c0558296854b 0x5401542978c1e))))))))) (q (q (q (q (q (q (q (q (w 0x14dc2958a8a8057 0x17fc30781ba8553 0xd64059818c8377 0x17042c340b384b2) (w 0xa841dc418d87be 0x97c51283b88543 0xc6c21d42af9132 0x271c13385ec8563)) (q (w 0xace44c867084cf 0x19a066c0cd047d 0x14043f1423f8062 0x153a15ac0c30946) (w 0x11d40c542b988c2 0x18942c3843708c6 0x12c430b850107c6 0xad615a80c30946))) (q (q (w 0x10ec2188059079d 0x2b4454083648577 0x12f420d857f0322 0x118400585310936) (w 0x18941f282bb0916 0x11415a81b70186 0xf8c2808059086e 0x4e33b8012857b)) (q (w 0x3dc35f88a91395 0x20643db82170112 0x19e44158571033a 0xd9443f879d0686) (w 0xaf400988730fd6 0x101c0218045007e 0x121421b85190a62 0x106c2bf80590016)))) (q (q (q (w 0x266c05880cd097a 0x122c24d81b708c2 0x30c31283e50576 0xf8c28082b503fa) (w 0x153c0358256808b 0xf3c22983d3086e 0xaec230849b008a 0x7f406681b707ca)) (q (w 0x18940618501056a 0x16fc115404587c6 0x2b4202cc54f0136 0x6d409340898566) (w 0x1e743af877d0686 0x178c0f78089110a 0x114312858712ea 0x284424f849b0092))) (q (q (w 0xadc441408987c6 0x1d7c3be80f50cf2 0x2b42061c8850f3a 0x30c1f18a1112b2) (w 0x7c03680890c16 0x14c428b899b0162 0x127c24580590962 0x10c402484610936)) (q (w 0x22602283e3086e 0x145c4cd80a10261 0xfe4274854f0962 0xc4061c51b0832) (w 0x157c044862509b6 0x26ec3768058819b 0x79a07ac15507c6 0x180c0ac8029055a))))) (q (q (q (q (w 0x170c0fa40f79466 0x153c08285b5022e 0x24b407a8ad101ee 0x19c2af804507c6) (w 0x14e40bd40cd819a 0x22431280c281ef 0x17ca061c0cd01ee 0x79c006824308f6)) (q (w 0x266c010827101ba 0x182c3068b010b0e 0x126c02283e30c4a 0x3360ab853702d6) (w 0x2e74010800d079d 0xf1207bc57b07f2 0x24c2f941278936 0x114093806d0aee))) (q (q (w 0x3dc1f1849b106e 0x55c0b58537019a 0x266a044c0890186 0xf8c031801f00ee) (w 0x30c0ab808900ef 0x1dc08b88e48113 0x24e0448045125a 0x30e496809d11c9)) (q (w 0xa42c585e30549 0x10ec15c80c308a6 0x24b414780f50126 0x153a044c3e30112) (w 0x185c02d818d02ae 0xa0c4cd84c50516 0x18940448003050a 0x372044c04507c6)))) (q (q (q (w 0x134430b84b306c6 0xf8c3128089099e 0x2a640054089808a 0x88c1e8818d00b6) (w 0x35c05a86170962 0x2241f18625099e 0xf4424582988127 0xf8c259818b0446)) (q (w 0x2c245812a816b 0x9141e08ad08187 0x161c24f85e900da 0x1cc421b843112ea) (w 0x6040bf83cf07a6 0x189405a899b018e 0x30c2a3853b008a 0x22404985450a66))) (q (q (w 0x1dc158406d87c6 0x224049853300da 0x98c226406d87c6 0x60c30b818b0186) (w 0x189406c827f1336 0x1de1f1806d04f2 0x10c4137849b00b1 0xf3c223844d07a2)) (q (w 0x1dc1f1806d04f2 0x30c24a831880b3 0x98c30b820880ef 0xf8c03b80588113) (w 0x207a02cc06d0112 0x62440b40778cee 0x2a0444240938c7e 0x162c0f0895915a2)))))) (q (q (q (q (q (w 0x5ac305866b0bc6 0x12c413785170dda 0x22402c84530632 0x30e1f1806d04f2) (w 0x31e20481870909 0x178c06380131171 0x30c4ba858703ba 0x5ac37684530632)) (q (w 0x1b413c808900b2 0x4a02cc3e30c4a 0x1b602c84f3047e 0x19c44ac85e3118d) (w 0x30e44c89228113 0x222063c1750f09 0xc441a80899132 0x284431280670cf6))) (q (q (w 0x13cc33b83e300da 0x12c40c5406d80b2 0x14cc3ce40cd8966 0x1df405880b712ca) (w 0x22441540d7808a 0xf8c3128a110cf2 0x1b4279817b110a 0x222a044c05909fa)) (q (w 0x1b43f584290b66 0x1b6044805909fa 0x2a4146872f1031 0x1eda044c82b04be) (w 0x6d40d2875f164a 0x1df41a180890346 0x43c2798873008a 0x17cc2ec825f0152)))) (q (q (q (w 0x20ac1f18a11055a 0x612044c05909fa 0x35c044879d0a66 0x17cc2ec825f0152) (w 0x19e4323882b055a 0x13cc0bd888500da 0xf8c508805909fa 0x20ac15682808113)) (q (w 0x13cc0bd88850cf2 0x20aa054c05909fa 0x175c33c828112ae 0x13cc0bd888501af) (w 0x20aa06cc05909fa 0x11542e0867901c6 0x221403680890152 0x16427e84f302f6))) (q (q (w 0x134c05a81dc8113 0x185c2588975031a 0x222a044c6250112 0x12c40c6818b173a) (w 0x189430686170966 0x16427e80890fd6 0x10d4200888a8153 0xf8c2e181e70042)) (q (w 0x13f404487eb00da 0x16dc21a40e380b2 0x17d207ac3e30042 0x3d40f380f78556) (w 0x19e4415806d01c6 0x13cc0bd88850112 0x222a071c05909fa 0x2243f5862509d2))))) (q (q (q (q (w 0x22e207ac05909fa 0x45e02c84fd0112 0x79c014814f12c9 0x3d422a81170706) (w 0x16427e808901c6 0xfe444540a98152 0x13f404487eb0152 0xdc18140a980b2)) (q (w 0x1152071c4350072 0x3d63088647031a 0x1872021c043035d 0x98c06683cf0156) (w 0x15ec27483a50b66 0x189406c80f51172 0x2a4044805909fa 0x2a431688b88153))) (q (q (w 0x22602c84fd0112 0x4e04480310025 0x19a054c3e30e65 0x4e02c84f30026) (w 0x36602c84f300cd 0x2b4207ac5d7143d 0x284433780311132 0x182c30880890026)) (q (w 0x2d208bc0d907c6 0xcdc09740b58962 0x6e405b860f0e2a 0x14cc28c87a314a6) (w 0x158c1a041279132 0x1afc362869f0242 0x49c4b280b1122a 0x17cc44989b50bb2)))) (q (q (q (w 0x2b44156810f0502 0x22403680f30cee 0x36401883e31422 0x25d40ee80b503de) (w 0x45c0c6801309a6 0x36401889df0c4a 0x270a009c089008a 0x146408f85f703d6)) (q (w 0x36629486470a66 0x26a087c0a915a1 0x14a406c866d0bae 0x162c2e180770c22) (w 0x2c0451986c912ea 0x26e009808907c6 0x170c06cc2650be9 0x26e04d806d146e))) (q (q (w 0x26c40b803100ed 0x164009808909e6 0x2240858ad08137 0x1da04dc0a90136) (w 0x4c04d80778152 0x1dc044409b8112 0x19dc04440138026 0x2ee404b89b480ef)) (q (w 0xe5c31880a900ee 0x5842fb40778026 0x43204bc6470a3e 0x28cc0128305013a) (w 0xf8c3128077031a 0x4c1cb809b00da 0x25d407a8006804b 0x25c01280291466))))))) (q (q (q (q (q (q (w 0xe5c02c84c90136 0x3642c540258026 0x1de03683e30b86 0x10c0714025804a) (w 0xa5401f84348087 0x176414e821d00b6 0xb0c4ba825f03ce 0x1b41f180430c32)) (q (w 0x4c03b85290c62 0x10d40508302807f 0x79c05d82450476 0x18c403683e30c4a) (w 0x45400980770a52 0x1642798025007e 0x3d420c4043808a 0x904589822e812f))) (q (q (w 0x23f41818097086a 0x10c4ba86110c32 0x1141f1803f022a 0x18c4036805909e6) (w 0x4c03b8529004a 0x25d404b8434804b 0x940018029003e 0x1b402c84f307c6)) (q (w 0x7e00980770a52 0x1dc00f857b00f1 0x16426480130c4a 0x10d423d83ca803f) (w 0x33405a85c30042 0x25d42c3818d0c26 0x189400f829312ca 0x4c04d806d07c6)))) (q (q (q (w 0x7c085810e803f 0x712009c0890026 0x141ca401f8162 0x9618a801a800b) (w 0x2262014c5d3145d 0x7540e3403f8032 0x4c3bb404383a6 0x1662c882070b4a)) (q (w 0x205a036c31512a5 0x1de40c88150002 0xf34046840716a1 0x9a41028209051e) (w 0x7fc070822d008a 0x15203cc4af09ea 0x8840a480270376 0x2bb400180d1005a))) (q (q (w 0x13d406981cd01c2 0x19c03c81ff095e 0x7040b4811a805b 0x73411083cd032e) (w 0x13d408181ff01ca 0x51202ac0d301c2 0x34c0708107046a 0xfb4016407989ea)) (q (w 0x19c0ff807900aa 0x1560cf85b4805b 0x3ec1d4862f1625 0x52402a81c7004e) (w 0x6a02ac0cf01c2 0x4b4275407984a2 0x177c1438415077e 0x3ec44c866d0bc2))))) (q (q (q (q (w 0xd401381bb0386 0x15401081f700c2 0x6a01ac0cf01c2 0x9c3b440558b5e) (w 0x75402f829b048e 0x70c07d889900aa 0x15631780cf01c2 0x9ac02181e316a9)) (q (w 0xd447380cf00aa 0x83c337403580ce 0x52401080270376 0x33c01a81df09f2) (w 0x1bd2010c06701c2 0x16ac395801b04fa 0x132013c5a50b5e 0x21c0df403583be))) (q (q (w 0x70c2da40438392 0x384061820c80ab 0x69c5aa406184d6 0x9ac0df81d100c2) (w 0x1cc406080ab00aa 0x3840108067006a 0x21c54a820a8043 0x169443f40618392)) (q (w 0x101c207885b010f 0x22603380210642 0x16ac00d825d10f9 0x2b3c07d408d8b5e) (w 0x6c41080fa812f 0x4ec04385af011a 0x38404484fb11ce 0x6a016c067005a)))) (q (q (q (w 0xb4026408783ba 0x13e411a8146805b 0x84083802d03be 0x8633b806701c2) (w 0x8400e862f0429 0x72010c06701c2 0x18540df402d8cee 0x69c061404d8c02)) (q (w 0x226070802d16aa 0x744021826b0472 0x21f2021c0e1037e 0x854016408d8cee) (w 0x17440f280e104a6 0x7840d3801b011a 0x7402681db055e 0x10c0708253042a))) (q (q (w 0x94c335826b0472 0x1bda00ec0e1009a 0x226404b402d804e 0x6a00ec01d0386) (w 0x23c43440438b4e 0x7401a80d30042 0x23400a8088811b 0x74010806d03e2)) (q (w 0x10c09c806b006a 0x15c0ee806c802b 0x33c37b83b3098e 0x542c8801d0182) (w 0x89c44340158b4a 0xab4036806503ba 0x6c02b8015003a 0x33c2d585af004e)))))) (q (q (q (q (q (w 0x21fa013c01d0182 0x401580150cee 0x89c0c840158042 0x4442d98b54806b) (w 0x840008409006a 0x9c0158171002a 0x1cc200ac0210002 0x400a80278cee)) (q (w 0xac00e80c1019e 0x17c200ac08d0042 0x11d42f9401d8b86 0x16cc2e8837b132e) (w 0xc7c2f784548043 0x16ac42d836d132e 0x21f409b80ee8057 0x2ae41c483850056))) (q (q (w 0xd623085ea8057 0x18b455f840506b5 0x15e15582768087 0x252032c8990779) (w 0x43ad406d89f2 0x127404c40898eba 0x288c0108632811b 0x25629586e8811f)) (q (w 0x14c1b885a10de9 0x1cac018871d0c5e 0x1ce37e862100e6 0x8a204bc5ab0ded) (w 0x1bec37e83cd0366 0xc438e407380e6 0x1caa039c6fd00e6 0x15b437a8abf0b42)))) (q (q (q (w 0xbd41e683d302ee 0x113422386fd08a6 0x15b437a407380e6 0x1cc1e683d30b56) (w 0x5422140738dfa 0x26e0e680c88133 0xa8204ec62f0149 0xe2458940a18712)) (q (w 0x2a6317894e814b 0x132034c5ff00d1 0x1854300820101d2 0x2ae153801a809b) (w 0x6a05ac1f90035 0xab400d40bb834e 0x30e184801a8183 0x6a064c1d30035))) (q (q (w 0x17c00d406b80d6 0x16e02d801a80bf 0x6a067c21f0035 0x7ec00d40d1844e) (w 0x18e031801a81a7 0x6a06cc2450035 0x93c00d40e18492 0x6e125801a81c7)) (q (w 0x7a2072c233045d 0x19dc03940e98466 0x1ca07ac45501df 0x13dc20e41038cf2) (w 0x744043858c820f 0x16942d9872a8217 0xf3439881070dee 0x4360398677079e))))) (q (q (q (q (w 0x2a3a087c0d31415 0x41c07a4111802a 0x1bdc223844d08a6 0x1de207ac3cd079e) (w 0x1ac21b405980b2 0x456312858c820f 0x45e099813500f1 0x176a08dc1030df5)) (q (w 0x3bc398411f804a 0xefc19281d68243 0x9c20f81df0782 0x19e437d80250182) (w 0xf4c1e6811501a6 0x41a08ac0730c9a 0x1bd41e780970a02 0x1bda04bc3cd022a))) (q (q (w 0x16b42d786f50026 0x25e0398111012e 0x1cc40a884f90725 0x111c229844d01de) (w 0x16ac07a4097812e 0xf4c17940ef8dea 0x3be08680ee81eb 0x16942bb808d0e71)) (q (w 0x1c9414681a3036a 0x14ac5d388630e56 0x13440cc80b70686 0x1cc08080dd001e) (w 0x1c7404b872d079a 0x1bd2007c11b01de 0x16942d5872b0042 0x40c37d80ef0dee)))) (q (q (q (w 0x3e090800f09fa 0x9a010c62d01e9 0x3bc38e80730002 0x3e00786f9004f) (w 0x1bec016862f02c9 0xb6039800f0cf2 0x1ce1c58ab90819 0x1bd42d080210e55)) (q (w 0x16a4325872a8043 0x84009810b0dee 0xf4c00780270df2 0x34c00d4021879a) (w 0x9c44c940278156 0x25e0e681c4811b 0x2e9c2e886110b31 0x3be06483b881bb))) (q (q (w 0x17d207ac06b0871 0x125c2e081038182 0x19e4015882a820f 0x42e0bd88850057) (w 0x43620480d10b3d 0x222c085c4db0215 0xd0c05f85968223 0x12943ce81ef148e)) (q (w 0x30443485db00f2 0x5ec4428905008a 0x94085801509b6 0x169442d811100d6) (w 0x48a022c10b10fe 0x11454040bf8c62 0x11626d817b110a 0x24142d2801310b5)))))))) (q (q (q (q (q (q (w 0x11f4442410b90fe 0x10b427241118056 0x1ccc14881158846 0x160422a84b514e6) (w 0x1cca08dc3710c5e 0x17d208dc11b07be 0x34c2e1858b022a 0x180c22a84b50b6a)) (q (w 0x19e406b882b0182 0x2414317811b110a 0x21fc2d2885b0b4e 0x8f432240d78222) (w 0x1e400d80c90426 0x1df407988811086 0x8f44a44115808a 0x4540f78087056e))) (q (q (w 0x11425283d5085e 0x19c42f185868237 0x256444c85ff0c16 0x218c40c811b021e) (w 0xa0430184550c8e 0xd242a9410f8182 0x840b1812f0a3e 0x454306860f00b6)) (q (w 0x161412f83e712b2 0x17d42ec88370b86 0x218c40c810f0be6 0x114283817b10d2) (w 0x180c22a864710e6 0x42c2d080c10502 0x2214015887f120a 0x19a015c4db0062)))) (q (q (q (w 0xae415802b01ae 0x19e444280d702f5 0x44443f402b8056 0xae01585a7008b) (w 0xac42d85a50089 0x11631780528057 0x392029cacf1271 0xaac05f84e30082)) (q (w 0xee405080c1053e 0x23e454540bf870a 0xa441ef8423085a 0x16944128a730e66) (w 0x11413385d1105e 0xdc42df85810c5e 0x143407f874c81af 0x3c204ec09d082a))) (q (q (w 0x171401a40e581ae 0x20bc2e882a51516 0x198a01ac58101ca 0xa9454585c504ce) (w 0x3962c0862f0ba2 0xd407285a1105d 0x2fa01ac0d7105a 0x15c2da40bf8186)) (q (w 0x1184236810301d2 0x35c2e280610cc6 0x1d32030c035008a 0x952061c1050852) (w 0x1de2072c24d12e6 0x1e643d9881509ce 0x30c07380ff01ca 0x127c03d805703de))))) (q (q (q (q (w 0x14d4298809d0bea 0x8640de82ab0b8e 0x2e9c2da886306e6 0x114030800d14e6) (w 0x1904010803514fa 0x1e202bc0d70b02 0x16d40608025016a 0x16d405a801a80c3)) (q (w 0xecc15180c100c6 0x35c53980fd076e 0x19ec018806700ae 0x10543a640578056) (w 0x18e25a81ed0212 0x15c32088630545 0x19ec018806701ae 0xc40338aa10056))) (q (q (w 0x118407b812e80af 0x56c331891902ce 0x29453e84490b8a 0x116022862f0c82) (w 0x29e203dc21110d9 0x13ec3e8878100ea 0x9541d9859d0b42 0x19044318a7d1542)) (q (w 0x354539821906e6 0x6f429a85210c5e 0x13ec1d940758b6a 0x1e7c0d58a790efe) (w 0x1d43dc87fd0fc2 0xdcc53e8aa100f6 0x29cc10c862f01aa 0x6f429885350a42)))) (q (q (q (w 0x1604022800b0b6a 0x19c06b80570012 0xd4015867b0062 0xac33d803100ce) (w 0x11605d8898806b 0xfca02bc3a50cad 0x1d342da80370b86 0x2400189250016)) (q (w 0xa9400540378bc6 0x63a03ac5d106da 0x174406882a502da 0x3ac31780c10436) (w 0x1ee43285af097a 0x9a023c057008d 0x2c3a685b50082 0xa0403a861f0c06))) (q (q (w 0x249402380c100b6 0x19dc25e80eb00f6 0x24015803515a2 0x174408640038006) (w 0x1e2004c0130c3e 0x33c01c825f0176 0x242d288648073 0x6a004c67710e2)) (q (w 0x17b441e82710076 0x17441d280d1135e 0x19dc06080091126 0x19dc001804715a2) (w 0x26d2001c02b006a 0x265c18f836d0bde 0x242d788648013 0xd456885a71126)))))) (q (q (q (w 0x26d2004c02b0cee 0xee2e8836d054a 0xb1a020c0730f79 0x27744da82810a1a) (w 0x3042e88ab7054a 0x2ec070404781d6 0x2fc07782311132 0x15e06080c901f6)) (q (w 0x47425e80470435 0x1ce06085fc80b7 0xdcc0d880ed115d 0x218c33788eb103e) (w 0x12f4075862f0c8e 0x1d403989b480eb 0x30414084bd01d6 0xa944ee89b480e7))) (q (q (w 0xa0403980570bb2 0x3ac31780c100b6 0x11e08e84bd008e 0x16e30f80130435) (w 0x2a7c02040738672 0x3cc07680670c5e 0x106568867701ce 0x1c5405b80530f45)) (w 0xee41df83370346 0xa7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100207189),(1,1835143),(2,819742003801809029),(3,119860593524869),(4,1835049),(5,119860593524871),(6,119860593524883),(7,80273342496821),(8,1130534363857297580),(9,15369674953),(10,12953264180),(11,51177306242105847302383458256748224518),(12,123709286842541),(13,792724804889280552),(14,1071982619355644077),(15,9002857882567747993621),(16,9798992004),(17,123709487784083),(18,106115288473640),(19,1031419433564831784),(20,127008694198448),(21,1835104),(22,1013428123457339524),(23,127008694149313),(24,2072663),(25,8301998720051278184472),(26,2072800),(27,4848082743838955653200953147400327),(28,56221839806624734437081128),(29,9298199462874862592124),(30,9298127371192272715900),(31,1013426477814259903),(32,76170185552232718348263447),(33,127008090284233),(34,869299742516346920),(35,5111721875593435879515159783604249),(38,1130504673217904692),(40,13893116079),(41,41874596842751186778820912161715593238),(42,118210453545012),(43,74357424277863995225309224),(44,83569796612120),(45,138553901883516),(46,123708011634760),(47,84121834528808),(48,7932969230544957120552),(49,69521315270132644193706118),(50,869298093988085920),(51,1753174),(52,1103508367040241864),(53,110511187370024),(54,1013428127551463577),(55,1491011),(56,76170813110887426611519612),(57,1135024217039233148),(59,963886880704430134),(60,828759099466383400),(62,1013427578131185728),(63,37780887443024900887068680),(65,38219645829515324900525405569062936712),(66,1035951623716372582),(67,125905154768936),(68,1013427578130792464),(69,126457260245020),(70,127005405585573),(71,963880284373565494),(73,963870386418819095),(74,1013430326977372313),(75,7859159749997756579892),(76,106111194005528),(77,959370085729984564),(79,11363757329598631878681),(80,106115490054319),(81,1135024766794563636),(84,14429814943),(85,11879686184),(86,118761685926023),(87,7859114700806403817619),(89,477897147109524877472645136524),(93,95118829191208),(96,12953460776),(98,118210990121095),(99,9297843639466133823521),(100,106115287646248),(101,9298118361792853803060),(102,117112150016204),(105,125905692565544),(108,101715899654184),(109,117107988668468),(110,16510673094),(111,954848893111279751),(112,828759099600830504),(113,828759099600601128),(117,138552828133500),(119,7121298999746991915048),(122,7969930299079226761256),(124,126456722694208),(125,106115557081140),(126,1035932929870848134),(128,1013428677709930653),(131,1031448023484866600),(139,6493992592805605842984),(140,123709353992393),(143,869291495643095080),(148,1013427578130890780),(158,711652309847171095),(159,1135037413527888044),(160,1031448023216103557),(161,76171403447234030657413276),(166,13893116063),(168,8302016735550037934284),(169,4300262072179287339365259423195158),(172,112713432309933),(174,472920903437060609586879471636),(175,16980418780),(183,1013430876397641887),(185,106115489849489),(188,126458064961601),(190,1135037413527748797),(205,1013428127887065281),(208,1013428677710028960),(212,9002857885867223318580),(225,106115557072948),(227,846777896022474804),(229,1135041811574325301),(232,16443547700),(249,120960977617050),(257,1135011021691519029),(269,138553901777020),(274,959376132037197876),(283,1112492474402897972),(301,1071976571437711533),(303,12483674284),(317,332153477494243710764112688966967449649205),(320,13893181616),(326,26296350433634148407255060),(327,123709488275657),(328,13960208573),(331,4564074536701151770123606389096500),(337,126459139588160),(338,15973703895),(340,8302030245798761463872),(395,120410818732189),(399,127007486189744),(415,138553767764175),(418,74357424381469331744735432),(421,1108009217821417670),(423,127008962699471),(442,563009332753899549),(448,123709823770784),(451,69521536635568977767620768),(455,15436677221),(466,15504023687),(473,15436906696),(475,15436906537),(501,127006478434344),(507,1071980420802355398),(520,1035942826683719814),(521,963883583378350214),(528,1108005919353659542),(549,1819512527466643500),(558,130567973429475023482552332),(564,123709488275606),(567,112713432170669),(575,15436906723),(605,14698422455),(623,8301904129064263073949),(678,16443564239),(685,981902929958609095),(702,1135037413527748780),(704,16980304079),(709,129757741613220),(729,15504023750),(730,14429986988),(741,7121298993149788815517),(759,1892571),(783,138553902006396),(793,126457260458038),(804,125908041605293),(814,1013430326641827997),(824,1949886),(847,3514649),(853,3514655),(856,8302025735049220522000),(859,122407650373614628820762655),(860,954848886466486293),(871,3547447),(876,8744747577974843482260),(901,123709823819977),(904,3514711),(906,18135916674775919785852948),(994,10330316306611169271816),(1002,123708548317337),(1051,72241804197143180798927044),(1061,15504023718),(1066,130857253478605),(1100,12953575596),(1108,3383607),(1110,18740379584583234373206036),(1118,1396149973036736534),(1119,11437373172956055117855),(1121,118761685926038),(1143,16779108542),(1170,968384434159108228),(1175,123709823836361),(1176,869295894964723865),(1177,1540340480276619286),(1180,106115557081245),(1183,8301904129064263000223),(1185,3416373),(1226,15973613741),(1228,16845750444),(1242,1135026966690889852),(1253,1396146124611698710),(1262,15973589168),(1265,127008694149296),(1280,123709555335328),(1289,15436677161),(1305,125907840344228),(1307,1499308),(1321,16510337196),(1323,9297978755151536250903),(1329,138553767559292),(1340,227806659189820762165157765140),(1371,15503851696),(1372,1892542),(1380,138004682899630),(1383,1556655),(1384,16913006689),(1454,129757473218736),(1456,123709555286176),(1457,123709488177312),(1482,123709823385745),(1491,2048231),(1500,1695934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970120 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x38c03c808d01f9 0x6c434f81250092 0xe2c45e87bd0d9a 0x30402983731132) (w 0x32029c073103e 0x187c0598533063e 0x170c13a86d914c6 0x187a03ac5ed13ba)) (q (w 0x1d42e88231004e 0x1a7c3d181250092 0x22b436680b1016e 0xe2c1c483ad117a) (w 0x207c06083731132 0x174402d402780e6 0x9e013867100eb 0x26d449c85d913b9))) (q (q (w 0x1ef40a6831702e6 0x6e406381b10f46 0x207c0208053004e 0x21c408e80c100e6) (w 0x2b440018009008e 0x9e0158677006a 0x3240778045038d 0x32c05180550083)) (q (w 0x19dc0238871004e 0x2b4400480c10006 0x282013c02b006a 0xf446140458406) (w 0x24cc06e403d89ea 0x1b3402d87110c5a 0x1ef452b8557117e 0x17c0304047903e)))) (q (q (q (w 0x11c03384af007a 0x19dc06080251262 0xee4568838506e6 0x9c3c280250132) (w 0x19dc56880090182 0x17b201ec0350056 0x30433b827300ea 0x2bc010404795a2)) (q (w 0x1e408b805f025a 0x97c1df8329064e 0x9402280471132 0x11e56880c1023e) (w 0x1144cc88ef00b5 0x2264060811f004a 0x2643c2804704da 0xf40018009004e))) (q (q (w 0xac33b803515a2 0x26d40318230807b 0xa0401d846f01c6 0x86c01280c100d6) (w 0x30408f8025008a 0xa9412d80dc804b 0x18bc2da80250ba2 0x2643c2803d01d6)) (q (w 0xc00480c1004e 0xac33b803515a2 0x2c006802c8007 0x2629e852d000e) (w 0x19045d3815f0765 0xc2c08009125e 0x17d2004c03100ce 0x86a012c5c30156))))) (q (q (q (q (w 0x2092013c0090cf2 0xd12013c02701f2 0x1c4492402b8c5e 0xb644985a701ea) (w 0xc60a080c50041 0x8c24d86790059 0xc004802709ee 0x9c01180310546)) (q (w 0x175c1fb40238006 0x14fc29789b50ab6 0x5743de402d925e 0x28dc0548a53103e) (w 0x2e42d3861f004a 0x224c3c2802d0f46 0x126c317867902f2 0x24bc2908b630346))) (q (q (w 0x8c0018009004e 0x20340ae87ac805b 0x9451b80a914a6 0x18bc05e85a70546) (w 0x14845b181a30936 0xc64178003125e 0xdcc148801f14f1 0x294c40682970f5a)) (q (w 0x7445198a370152 0x169c1518087004a 0x209c41787710062 0x68c2908023005a) (w 0x9c24d8b63125e 0x1f200fc0030c5e 0xc00f80eb0cf2 0xcfc4da401f8012)))) (q (q (q (w 0x46433c870b0a56 0x24013801f0026 0xcfc15440238006 0x7c00980230e16) (w 0x7e0018009004e 0x8e1a788551369 0x104c23a82891591 0xe942d9884b0046)) (q (w 0x17443388ba70bde 0x7c004800314c6 0x4433540238cf2 0x4624d89e3132a) (w 0x18b42e880030046 0x16bc1f54023803e 0x4400f8023104a 0xc00f85d10c5a))) (q (q (w 0x144026866a8023 0xac056847b044a 0x18bc25784f10696 0x19c423d802a803f) (w 0x8e25784f10696 0x1c006800b001d 0x642da8084801f 0x6600880030b4a)) (q (w 0x215c000819b00cd 0x6600880030032 0x2ee43378647001d 0x3ec07740278c5e) (w 0x9ec00f402d959e 0xeb41d78005003a 0xe2c20885d700da 0xac08083871132)))))) (q (q (q (q (q (w 0xd2c0118069015a 0x18bc25784f108d2 0x1600c80110006 0x68404a8a01001d) (w 0x7627f801503be 0x1ac200fc1d90b95 0x2dc38a81a3036a 0xd0c02c85a501e6)) (q (w 0x68c5ca87608047 0x2dc03f8715009e 0x8c42f878101e6 0x2b3c00f808b0686) (w 0x41c15b800f0a56 0x2ee402d83b30c66 0x1403380c1097a 0x240088019003a))) (q (q (w 0x204225401f8006 0x11740ca81930d6e 0xcec3298655035a 0x5c43087b10eb2) (w 0x1f1200bc0590b4a 0x1e043dd8761009e 0x24400b402390be 0x6b409281930096)) (q (w 0x1642d287b10eb2 0x14ac0f9814b0046 0xf544a1869f0d56 0x1b34367800f019a) (w 0x1234250858b0d96 0x942e188bd0906 0xadc09e810701a6 0x23c02d83b3071e)))) (q (q (q (w 0xdcc44c838b04c2 0x7425e806f003e 0xc00480110032 0xb2002c00500ce) (w 0x5e00880050182 0x8400ec03901c1 0x2ec020809b01b6 0x5c44c837f0386)) (q (w 0x4406080050192 0x82002ca130032 0x1e006800b000e 0x30455b89dd091a) (w 0x12005c5d10bde 0x17242f8400d9572 0xfc0064017892e 0x3a006c0030022))) (q (q (w 0x226415585ef0052 0x4400180051572 0x15dc2668380801f 0x18540d48097075a) (w 0x70c2f88ba704e2 0x1c007848d0a9a 0x2ae444c82ab002e 0x142f785d1001a)) (q (w 0xeca002c0110006 0xe145dc8007020e 0x4400180050976 0x141c28ab91426) (w 0x84c4e540058022 0x1afc02488a90036 0x3615b809f00fe 0x19c00087d50ef1))))) (q (q (q (q (w 0x3e001800516c6 0x3c00bc4fd16c1 0x542007c0050006 0x24e403281590cba) (w 0x17cc2ec82810022 0x140018b630936 0x2242c280828033 0x36413881b5027e)) (q (w 0x34146816f127e 0x4a435c81530686 0x2d7403b80f30032 0x126c01780c100ba) (w 0x44004855f10e2 0x19c00780010836 0x36002800316c6 0xbc007c5a70109))) (q (q (w 0x2d8c00b800d0033 0x3600280110006 0x207c40a83750f1d 0x8c41d680e0802f) (w 0x5641388037004e 0xa045ae802f0b6a 0x126c06085f30bb2 0x24c00081528037)) (q (w 0x6c03380eb0066 0x1745ae85bd002e 0x1420d80090182 0x340ef81cf03b2) (w 0x1c2a000c0030022 0x20dc1ee80070a56 0xbc06082810be6 0x414784fd0936)))) (q (q (q (w 0x600280110006 0x11fc30e80a70225 0x191c25a84210396 0x2d7401b85510b86) (w 0x15bc1558159132a 0x18bc27b85b50286 0x174017849b039e 0x7640ef80050836)) (q (w 0x240088003001a 0x44002802f001e 0xeda003c0010006 0x4003802f0026) (w 0x60018011000a 0x10433480df00ad 0x176407d84df01de 0x126c060800b0be6))) (q (q (w 0x5400280030192 0x16d2003c0110002 0x10c24d83b70c92 0x1c001800509ee) (w 0xc00380190022 0x15a003c011000a 0x96405d8237003a 0x20dc1ee857d02fa)) (q (w 0x32427e800b0bb2 0x2d7424d85f30026 0xc003828f0182 0x4400280010012) (w 0x140038013076e 0x140088003005e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h81 h111 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60) u188 188)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s1970120 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,Z1797,(R u121 Z2931 121)⟩,⟨⟨Z308,Z4135,Z308,Z308⟩,Z1154,(R Z2009 u111 111),Z3318⟩,⟨Z543,Z1392,Z2264,Z3708⟩,⟨Z716,Z1584,(R u52 Z2557 52),Z3933⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4065,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R Z1840 u44 44),(R u121 Z2978 121)⟩,⟨(R u65 Z440 65),(R u120 Z1217 120),(R u120 Z2057 120),Z3439⟩,⟨(R (R Z588 u28 28) u44 44),(R u21 Z1456 21),Z2329,Z3758⟩,⟨(R Z775 u111 111),(R u64 Z1616 64),(R u60 (R u52 Z2649 52) 60),Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R u37 Z1882 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z488,(R u121 Z1271 121),(R (R Z2140 u44 44) u58 58),Z3564⟩,⟨Z613,Z1517,Z2371,Z3875⟩,⟨Z796,(R Z1658 u128 128),(R u120 Z2791 120),Z3983⟩⟩,⟨⟨⟨Z182,Z4108,Z182,Z182⟩,Z1076,(R u101 Z1933 101),(R Z3207 u128 128)⟩,⟨Z509,Z1338,(R (R Z2194 u44 44) u59 59),Z3632⟩,⟨Z660,Z1544,(R u64 Z2438 64),Z3911⟩,⟨Z823,Z1751,(R u127 Z2852 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,Z1801,(R u121 Z2935 121)⟩,⟨⟨Z344,Z4142,Z344,Z344⟩,(R u85 Z1166 85),Z2042,Z3327⟩,⟨Z548,Z1425,(R Z2273 u124 124),Z3715⟩,⟨Z721,(R u127 Z1588 127),(R Z2589 u116 116),Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1849,(R u121 Z2982 121)⟩,⟨(R u65 Z447 65),Z1222,(R u57 Z2074 57),Z3458⟩,⟨Z594,(R u85 Z1481 85),Z2353,Z3784⟩,⟨Z780,Z1635,(R u52 Z2657 52),Z3964⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R Z1037 u116 116),(R u101 Z1891 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z495,(R Z1282 u81 81),Z2147,Z3572⟩,⟨Z617,Z1529,Z2375,Z3896⟩,⟨Z810,(R u37 (R u1 Z1677 1) 37),(R u120 Z2795 120),Z3990⟩⟩,⟨⟨⟨Z186,Z4115,Z186,Z186⟩,(R u85 Z1105 85),(R u101 Z1938 101),(R u127 Z3255 127)⟩,⟨Z515,(R (R Z1363 u28 28) u59 59),(R Z2219 u111 111),Z3652⟩,⟨(R Z668 u69 69),Z1548,Z2474,Z3920⟩,⟨(R u21 (R u1 Z842 1) 21),Z1755,(R u120 Z2901 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4052,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z934 u81 81),Z1812,(R u121 Z2939 121)⟩,⟨⟨Z354,Z4149,Z354,Z354⟩,(R u85 Z1170 85),(R u120 Z2047 120),Z3339⟩,⟨Z558,Z1432,(R u37 Z2278 37),Z3722⟩,⟨Z734,(R u127 Z1595 127),Z2594,Z3946⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z988 u81 81),(R Z1865 u116 116),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z459,(R u120 Z1228 120),(R u121 Z2096 121),Z3500⟩,⟨Z598,(R u85 Z1490 85),Z2361,Z3835⟩,⟨Z784,Z1643,(R u37 (R u21 Z2719 21) 37),Z3969⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,(R Z1041 u116 116),(R u101 Z1896 101),(R u64 Z3162 64)⟩,⟨Z500,(R (R Z1312 u28 28) u58 58),Z2165,Z3598⟩,⟨(R Z642 u5 5),Z1536,Z2380,Z3901⟩,⟨Z815,(R u101 (R u65 Z1703 65) 101),(R u127 (R u120 Z2837 120) 127),Z3999⟩⟩,⟨⟨⟨Z190,Z4122,Z190,Z190⟩,(R u85 Z1109 85),Z1957,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z521,Z1369,Z2250,Z3663⟩,⟨Z678,Z1552,(R Z2483 u111 111),Z3925⟩,⟨Z898,Z1761,(R (R u120 Z2909 120) u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,Z1817,(R u121 Z2943 121)⟩,⟨Z405,Z1199,Z2052,Z3432⟩,⟨Z563,(R Z1444 u124 124),(R u101 Z2311 101),Z3752⟩,⟨Z752,(R u127 Z1599 127),(R Z2641 u116 116),Z3950⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,(R Z1869 u116 116),Z3105⟩,⟨Z472,(R u57 Z1248 57),(R u121 Z2109 121),Z3524⟩,⟨Z607,Z1506,Z2367,Z3866⟩,⟨Z790,(R Z1654 u128 128),(R u101 (R u85 Z2745 85) 101),Z3973⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,(R u85 Z1062 85),Z1905,Z3193⟩,⟨Z504,Z1331,Z2169,Z3613⟩,⟨Z648,Z1540,Z2395,Z3906⟩,⟨Z819,Z1732,(R u127 (R u120 Z2841 120) 127),Z4013⟩⟩,⟨⟨⟨Z291,Z4128,Z291,Z291⟩,Z1129,(R u101 Z1988 101),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z532,Z1388,Z2256,Z3675⟩,⟨Z700,(R Z1577 u63 63),(R Z2487 u128 128),Z3929⟩,⟨Z921,Z1782,(R u57 Z2925 57),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,Z1798,(R u121 Z2932 121)⟩,⟨⟨Z331,Z4136,Z331,Z331⟩,(R u85 Z1156 85),Z2011,Z3319⟩,⟨Z545,Z1393,Z2267,Z3710⟩,⟨Z718,Z1585,(R Z2566 u58 58),Z3935⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4066,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,Z1845,(R u121 Z2979 121)⟩,⟨(R u65 Z441 65),(R u120 Z1218 120),Z2059,Z3443⟩,⟨(R (R Z589 u28 28) u44 44),(R u21 Z1461 21),Z2335,Z3759⟩,⟨Z777,(R Z1627 u28 28),(R u52 Z2651 52),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨Z489,(R u121 Z1274 121),(R (R Z2141 u44 44) u58 58),Z3566⟩,⟨Z614,Z1519,Z2372,Z3876⟩,⟨Z806,Z1659,(R u120 Z2792 120),Z3985⟩⟩,⟨⟨⟨Z183,Z4109,Z183,Z183⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R Z3208 u128 128)⟩,⟨Z510,Z1339,(R (R Z2195 u44 44) u59 59),Z3635⟩,⟨Z663,Z1545,(R u64 Z2445 64),Z3916⟩,⟨Z824,Z1752,(R u120 Z2888 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z930 u81 81),Z1808,(R u121 Z2936 121)⟩,⟨⟨(R Z347 u69 69),Z4143,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1167 85),(R u120 Z2043 120),Z3328⟩,⟨Z554,Z1426,(R Z2274 u124 124),Z3716⟩,⟨Z722,(R u127 Z1589 127),(R Z2590 u116 116),Z3943⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z1853,(R Z2998 u124 124)⟩,⟨(R u65 Z449 65),(R u120 Z1223 120),(R u57 Z2076 57),Z3465⟩,⟨Z595,(R u85 Z1482 85),Z2356,Z3823⟩,⟨Z781,Z1637,(R u60 (R u52 Z2661 52) 60),Z3965⟩⟩,⟨⟨⟨Z146,Z4089,Z146,Z146⟩,(R Z1038 u116 116),(R u101 Z1892 101),(R u121 Z3150 121)⟩,⟨Z497,Z1288,Z2155,Z3574⟩,⟨Z618,Z1530,Z2377,Z3897⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),Z2797,Z3993⟩⟩,⟨⟨⟨Z187,Z4116,Z187,Z187⟩,(R u85 Z1106 85),(R u101 Z1939 101),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z516,(R (R Z1364 u28 28) u59 59),Z2220,Z3653⟩,⟨(R Z669 u69 69),Z1549,Z2476,Z3922⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4053,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,Z1813,(R u121 Z2940 121)⟩,⟨⟨Z396,Z4152,Z396,Z396⟩,(R u85 Z1171 85),Z2048,Z3341⟩,⟨Z559,Z1434,(R u37 Z2287 37),Z3724⟩,⟨Z745,Z1596,(R u52 Z2597 52),Z3947⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,Z1866,(R u121 Z3039 121)⟩,⟨Z462,Z1229,(R u121 Z2100 121),Z3505⟩,⟨Z602,(R u85 Z1493 85),Z2362,Z3854⟩,⟨Z786,Z1644,(R u37 (R u21 Z2720 21) 37),Z3970⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,(R u21 Z1052 21),(R u101 Z1898 101),(R u64 Z3173 64)⟩,⟨Z501,(R (R Z1314 u28 28) u58 58),Z2166,Z3604⟩,⟨(R Z644 u5 5),Z1537,Z2381,Z3903⟩,⟨Z816,(R u101 (R u65 Z1704 65) 101),(R u120 Z2838 120),Z4001⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z522,Z1372,Z2251,Z3665⟩,⟨Z694,Z1553,(R (R Z2484 u111 111) u128 128),Z3926⟩,⟨Z901,Z1763,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,Z1818,(R u121 Z2944 121)⟩,⟨Z429,Z1213,(R u120 Z2054 120),Z3433⟩,⟨Z564,(R Z1445 u124 124),(R u101 Z2320 101),Z3754⟩,⟨Z753,Z1600,(R Z2642 u116 116),Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1017,(R Z1870 u116 116),(R u57 Z3111 57)⟩,⟨Z474,(R u57 Z1251 57),Z2112,Z3525⟩,⟨Z609,Z1507,Z2368,Z3868⟩,⟨Z792,(R Z1655 u128 128),(R u101 (R u85 Z2746 85) 101),Z3974⟩⟩,⟨⟨⟨Z177,Z4105,Z177,Z177⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z3204⟩,⟨Z505,Z1335,Z2170,Z3614⟩,⟨Z651,Z1541,Z2400,Z3907⟩,⟨Z820,Z1735,(R u120 Z2842 120),Z4017⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1996 101),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z539,Z1389,Z2258,Z3679⟩,⟨Z704,Z1580,(R u121 Z2516 121),Z3930⟩,⟨Z922,Z1785,(R u57 Z2928 57),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,Z1799,(R u121 Z2933 121)⟩,⟨⟨Z334,Z4139,Z334,Z334⟩,(R u85 Z1157 85),Z2029,Z3321⟩,⟨Z546,Z1421,(R Z2270 u124 124),Z3712⟩,⟨Z719,(R u127 Z1586 127),Z2586,Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,Z1846,(R u121 Z2980 121)⟩,⟨(R u65 Z443 65),Z1219,(R u57 Z2067 57),Z3449⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1475 85),Z2342,Z3763⟩,⟨Z778,Z1633,(R u60 (R u52 Z2655 52) 60),Z3961⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1029,(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨Z491,(R u121 Z1277 121),(R Z2142 u58 58),Z3569⟩,⟨Z615,Z1524,Z2373,Z3881⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),(R u120 Z2793 120),Z3987⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R Z3210 u128 128)⟩,⟨Z511,Z1340,(R Z2217 u111 111),Z3637⟩,⟨(R Z665 u69 69),Z1546,(R Z2457 u44 44),Z3918⟩,⟨Z825,Z1753,(R u120 Z2889 120),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z932 u81 81),Z1809,(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4146,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u120 Z2045 120),Z3331⟩,⟨Z555,Z1428,(R Z2275 u124 124),Z3718⟩,⟨Z723,Z1591,(R Z2591 u116 116),Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z983 u81 81),Z1855,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u65 Z450 65),(R u120 Z1226 120),(R u57 Z2080 57),Z3467⟩,⟨Z596,(R u85 Z1484 85),Z2358,Z3830⟩,⟨Z782,Z1638,(R u60 (R u52 Z2662 52) 60),Z3966⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,(R Z1039 u116 116),(R u101 Z1894 101),Z3158⟩,⟨Z498,(R (R Z1310 u28 28) u58 58),Z2156,Z3578⟩,⟨Z621,Z1532,Z2378,Z3898⟩,⟨Z812,(R u101 (R u65 Z1692 65) 101),Z2804,Z3995⟩⟩,⟨⟨⟨Z188,Z4117,Z188,Z188⟩,(R u85 Z1107 85),(R u101 Z1940 101),(R (R u127 Z3259 127) u128 128)⟩,⟨Z518,(R (R Z1365 u28 28) u59 59),(R Z2221 u111 111),Z3656⟩,⟨(R Z670 u69 69),Z1550,Z2479,Z3923⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,Z941,Z1814,(R u121 Z2941 121)⟩,⟨⟨Z403,Z4158,Z403,Z403⟩,Z1180,(R u120 Z2049 120),Z3359⟩,⟨Z560,Z1437,(R u101 Z2307 101),Z3742⟩,⟨Z747,(R u127 Z1597 127),(R u52 Z2604 52),Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u52 Z993 52),(R Z1867 u116 116),(R u121 Z3040 121)⟩,⟨Z463,Z1235,(R u121 Z2102 121),Z3519⟩,⟨Z603,Z1496,Z2365,Z3861⟩,⟨Z788,Z1646,(R u101 (R u85 Z2736 85) 101),Z3971⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u64 Z3174 64)⟩,⟨Z502,Z1325,Z2167,Z3610⟩,⟨Z645,Z1538,Z2387,Z3904⟩,⟨Z817,Z1712,(R u120 Z2839 120),Z4003⟩⟩,⟨⟨⟨Z262,Z4125,Z262,Z262⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u127 (R Z3263 u111 111) 127)⟩,⟨Z528,Z1375,Z2253,Z3668⟩,⟨Z696,Z1559,(R (R Z2485 u111 111) u128 128),Z3927⟩,⟨Z906,Z1765,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,Z1822,(R u121 Z2945 121)⟩,⟨(R u65 Z434 65),(R u120 Z1215 120),Z2055,Z3436⟩,⟨Z565,Z1447,(R u101 Z2322 101),Z3756⟩,⟨Z771,Z1606,(R Z2644 u116 116),Z3952⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1018,(R u37 Z1875 37),(R u57 Z3112 57)⟩,⟨Z475,(R u121 Z1265 121),Z2117,Z3536⟩,⟨Z610,Z1512,Z2369,Z3872⟩,⟨Z794,(R Z1656 u128 128),Z2753,Z3979⟩⟩,⟨⟨⟨Z180,Z4106,Z180,Z180⟩,(R u85 Z1066 85),Z1931,(R Z3205 u128 128)⟩,⟨Z506,Z1336,(R (R Z2191 u44 44) u59 59),Z3616⟩,⟨Z654,Z1542,(R Z2406 u63 63),Z3908⟩,⟨Z821,Z1749,(R u127 Z2849 127),Z4018⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1997 101),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨Z541,Z1390,Z2260,Z3692⟩,⟨Z707,Z1582,(R Z2537 u81 81),Z3931⟩,⟨Z923,Z1788,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,Z1800,(R u121 Z2934 121)⟩,⟨⟨Z343,Z4141,Z343,Z343⟩,(R u85 Z1159 85),(R Z2036 u56 56),Z3325⟩,⟨Z547,Z1423,(R Z2272 u124 124),Z3713⟩,⟨Z720,Z1587,(R Z2588 u116 116),Z3940⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4068,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1848,(R u121 Z2981 121)⟩,⟨(R u65 Z446 65),(R u120 Z1221 120),(R u57 Z2070 57),Z3456⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1478 85),Z2348,Z3776⟩,⟨Z779,Z1634,(R u60 (R u52 Z2656 52) 60),Z3963⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,Z1036,(R u101 Z1890 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z492,(R u121 Z1280 121),(R (R Z2143 u44 44) u58 58),Z3570⟩,⟨Z616,Z1527,Z2374,Z3888⟩,⟨Z809,(R u37 (R u1 Z1672 1) 37),(R u120 Z2794 120),Z3989⟩⟩,⟨⟨⟨Z185,Z4114,Z185,Z185⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u127 Z3252 127)⟩,⟨Z512,Z1341,(R Z2218 u111 111),Z3649⟩,⟨(R Z666 u69 69),Z1547,Z2472,Z3919⟩,⟨(R u21 (R u1 Z836 1) 21),Z1754,(R u120 Z2895 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4051,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z933 u81 81),Z1811,(R u121 Z2938 121)⟩,⟨⟨(R Z350 u69 69),Z4148,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1169 85),Z2046,Z3337⟩,⟨Z556,Z1431,Z2276,Z3721⟩,⟨Z724,(R u127 Z1592 127),(R Z2593 u116 116),Z3945⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z985 u81 81),Z1857,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z455,(R u120 Z1227 120),(R u121 Z2093 121),Z3495⟩,⟨Z597,(R u85 Z1487 85),Z2359,Z3833⟩,⟨Z783,Z1640,(R u60 (R u52 Z2667 52) 60),Z3967⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,(R Z1040 u116 116),(R u101 Z1895 101),(R u64 Z3161 64)⟩,⟨Z499,(R (R Z1311 u28 28) u58 58),Z2164,Z3579⟩,⟨Z622,Z1533,Z2379,Z3900⟩,⟨Z813,(R u101 (R u65 Z1698 65) 101),Z2806,Z3997⟩⟩,⟨⟨⟨Z189,Z4119,Z189,Z189⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z519,(R (R Z1366 u28 28) u59 59),(R Z2222 u111 111),Z3661⟩,⟨Z671,Z1551,(R (R Z2482 u111 111) u128 128),Z3924⟩,⟨Z883,Z1760,(R u120 (R Z2908 u116 116) 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,Z1815,(R u121 Z2942 121)⟩,⟨⟨Z404,Z4159,Z404,Z404⟩,Z1182,(R u120 Z2051 120),Z3408⟩,⟨Z561,(R Z1443 u124 124),(R u101 Z2310 101),Z3746⟩,⟨Z751,(R u127 Z1598 127),(R Z2620 u59 59),Z3949⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u52 Z999 52),(R Z1868 u116 116),(R u121 Z3041 121)⟩,⟨Z471,(R u57 Z1239 57),(R u121 Z2106 121),Z3522⟩,⟨Z604,Z1500,Z2366,Z3865⟩,⟨Z789,Z1649,(R u101 (R u85 Z2742 85) 101),Z3972⟩⟩,⟨⟨⟨Z175,Z4103,Z175,Z175⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R Z3183 u58 58)⟩,⟨Z503,Z1328,Z2168,Z3612⟩,⟨Z647,Z1539,Z2389,Z3905⟩,⟨Z818,Z1726,(R u127 (R u120 Z2840 120) 127),Z4006⟩⟩,⟨⟨⟨Z290,Z4126,Z290,Z290⟩,Z1128,(R u101 Z1987 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z531,Z1376,Z2254,Z3670⟩,⟨Z697,Z1570,(R (R Z2486 u111 111) u128 128),Z3928⟩,⟨Z920,Z1770,(R u57 Z2924 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4063,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u52 Z1828 52),(R u121 Z2977 121)⟩,⟨(R u65 Z437 65),Z1216,(R u120 Z2056 120),Z3437⟩,⟨(R Z587 u44 44),(R u21 Z1449 21),(R Z2325 u111 111),Z3757⟩,⟨(R Z773 u111 111),(R u64 Z1610 64),(R Z2645 u116 116),Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1020,(R u37 Z1879 37),(R Z3129 u63 63)⟩,⟨Z478,(R u121 Z1268 121),(R (R Z2138 u44 44) u58 58),Z3563⟩,⟨Z612,Z1513,Z2370,Z3874⟩,⟨Z795,(R Z1657 u128 128),(R u120 Z2790 120),Z3981⟩⟩,⟨⟨⟨Z181,Z4107,Z181,Z181⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1932 101),(R Z3206 u128 128)⟩,⟨Z507,Z1337,(R (R Z2193 u44 44) u59 59),Z3620⟩,⟨Z656,Z1543,Z2435,Z3909⟩,⟨Z822,Z1750,(R u127 Z2850 127),Z4019⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),(R u101 Z2000 101),Z3317⟩,⟨Z542,Z1391,Z2262,Z3707⟩,⟨Z710,(R u127 Z1583 127),Z2541,Z3932⟩,⟨Z924,Z1796,(R u121 Z2930 121),Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
