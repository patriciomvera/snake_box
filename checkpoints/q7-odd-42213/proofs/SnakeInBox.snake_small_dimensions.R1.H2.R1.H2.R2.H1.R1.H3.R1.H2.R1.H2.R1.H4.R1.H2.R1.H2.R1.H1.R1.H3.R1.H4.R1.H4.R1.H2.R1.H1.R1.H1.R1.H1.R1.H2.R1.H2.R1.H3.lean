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
private def s1968572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056411) (lf 57349) (lf 57349)) (node (lf 52229017165847) (lf 15033172035) (lf 52229017165847) (lf 52229017165847)) (lf 101716973658265) (lf 14698602707)) (node (node (lf 110510650499207) (lf 3178789) (lf 110510650499207) (lf 110510650499207)) (lf 811043) (lf 106115691405471) (lf 68725987057693)) (node (node (lf 14161207443) (lf 3342691) (lf 14161207443) (lf 14161207443)) (lf 8560118009301034123400) (lf 7822338331541218279556) (lf 468429893160960036)) (node (node (lf 18143619768341) (lf 98966650126366) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 1794243) (lf 16980484269))) (node (node (node (lf 4630618117) (lf 1139548161054703804) (lf 4630618117) (lf 4630618117)) (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 9002984002601856041108)) (node (node (lf 24740957921293) (lf 3309867) (lf 24740957921293) (lf 24740957921293)) (lf 125906229469349) (lf 35738356260897) (lf 123709890863261)) (node (node (lf 46732801187861) (lf 85771570872336) (lf 46732801187861) (lf 46732801187861)) (lf 3288703013) (lf 113812943986823) (lf 495453140528185382)) (node (node (lf 119307817394313) (lf 13422362659) (lf 119307817394313) (lf 119307817394313)) (lf 1466419) (lf 13758931085) (lf 16040911023))) (node (node (node (lf 2617319431) (lf 3195139) (lf 2617319431) (lf 2617319431)) (node (lf 53330676293661) (lf 15033262176) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 119311441764553)) (node (node (lf 113809185431687) (lf 3178821) (lf 113809185431687) (lf 113809185431687)) (lf 11745435815) (lf 869299194036617376) (lf 52232909938719)) (node (node (lf 117108525670533) (lf 86871619387416) (lf 117108525670533) (lf 117108525670533)) (lf 15906349229) (lf 360328107062231048) (lf 7047258185)) (node (node (lf 120409073885339) (lf 125355600674856) (lf 120409073885339) (lf 120409073885339)) (lf 32988906012708) (lf 16040714439) (lf 1007715))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (lf 123705863954577) (lf 139100905971869) (lf 8255152219)) (node (node (lf 7674566190327676371080) (lf 3211601) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 468396903785332744) (lf 55530236715013) (lf 1013430876934635680)) (node (node (lf 10256777031044682629126) (lf 86871887822876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16040468655) (lf 8560262142083443753096) (lf 909419)) (node (node (lf 88521223397525) (lf 13087801408) (lf 88521223397525) (lf 88521223397525)) (lf 12416508055) (lf 123709085556881) (lf 1728691)))) (node (node (node (node (lf 155655) (lf 8389615709) (lf 155655) (lf 155655)) (node (lf 52228882882575) (lf 15435874371) (lf 52228882882575) (lf 52228882882575)) (lf 8254890043) (lf 1744981)) (node (node (lf 84122371432581) (lf 3309861) (lf 84122371432581) (lf 84122371432581)) (lf 29139809902597) (lf 1581247) (lf 105181121531399715726917660)) (node (node (lf 15944596496403) (lf 3342701) (lf 15944596496403) (lf 15944596496403)) (lf 483373) (lf 1630279) (lf 130307497435301)) (node (node (lf 17593863946260) (lf 109961766567966) (lf 17593863946260) (lf 17593863946260)) (lf 12953460911) (lf 5436448837) (lf 130307497500845))) (node (node (node (lf 9463472261) (lf 16846282943) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793629) (lf 126458065109076) (lf 53328528793629) (lf 53328528793629)) (lf 33539064504349) (lf 52232641372183)) (node (node (lf 95118293082253) (lf 3162419) (lf 95118293082253) (lf 95118293082253)) (lf 125905692565637) (lf 4362477601) (lf 139103053717661)) (node (node (lf 99516071190675) (lf 105562780467216) (lf 99516071190675) (lf 99516071190675)) (lf 3020201997) (lf 127008023109831) (lf 1071984270166999238)) (node (node (lf 7969822186296669536392) (lf 15301640227) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11289668610479358230546) (lf 8707854109071898083468) (lf 16040960177))) (node (node (node (lf 4764917767) (lf 3293443) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293649) (lf 15301697636) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472891) (lf 119311441666201)) (node (node (lf 783713206245908614) (lf 3293509) (lf 783713206245908614) (lf 783713206245908614)) (lf 15503532199) (lf 581699) (lf 53332690051153)) (node (node (lf 7822122132367603810436) (lf 105563317338136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719399) (lf 114912455614661) (lf 15638257893)) (node (node (lf 981886983818403986) (lf 105565196386356) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916265447589) (lf 1712209) (lf 811059))) (node (node (node (lf 40134925950983) (lf 3277077) (lf 40134925950983) (lf 40134925950983)) (lf 123705863938201) (lf 9298023808194401697948) (lf 14832853203)) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (lf 101716168335525) (lf 97926681079912863791333380) (lf 1013430876934635680)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 647235) (lf 1958123)) (node (node (lf 103914386186381) (lf 123158187999296) (lf 103914386186381) (lf 103914386186381)) (lf 104465954128022) (lf 14027399313) (lf 16980549813)))) (node (node (node (node (lf 1597573) (lf 68727731888189) (lf 1597573) (lf 1597573)) (node (lf 88521357615255) (lf 16912449603) (lf 88521357615255) (lf 88521357615255)) (lf 8254873627) (lf 50583239802900)) (node (node (lf 110511187370117) (lf 3227943) (lf 110511187370117) (lf 110511187370117)) (lf 55528894275589) (lf 12819325087) (lf 123709890977949)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 876603) (lf 47833655336967) (lf 9003056068993060733092)) (node (node (lf 88520954929301) (lf 125354929586206) (lf 88520954929301) (lf 88520954929301)) (lf 11879686313) (lf 7315497029) (lf 1648378493627121710))) (node (node (node (lf 11074117765) (lf 1949886) (lf 11074117765) (lf 11074117765)) (node (lf 35736342749201) (lf 123159664394326) (lf 35736342749201) (lf 35736342749201)) (lf 35738221977629) (lf 51682885550102)) (node (node (lf 918828891648401540) (lf 3244349) (lf 918828891648401540) (lf 918828891648401540)) (lf 1026919682631049348) (lf 106115691389089) (lf 9298167940976811344028)) (node (node (lf 117110136283283) (lf 116557896908816) (lf 117110136283283) (lf 117110136283283)) (lf 11879686309) (lf 8486466157489772093634) (lf 1071983720075411622)) (node (node (lf 32437673631771) (lf 98967321215016) (lf 32437673631771) (lf 32437673631771)) (lf 1532083) (lf 7449747535) (lf 15906709713))) (node (node (node (lf 13355786375) (lf 3178761) (lf 13355786375) (lf 13355786375)) (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 106115557138605) (lf 123709622395033)) (node (node (lf 44533509398537) (lf 3260743) (lf 44533509398537) (lf 44533509398537)) (lf 127005338427527) (lf 1630403) (lf 6510321697)) (node (node (lf 7822230220957885309060) (lf 116558433779736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228243495) (lf 119311039013061) (lf 15638257833)) (node (node (lf 51129237069845) (lf 116560312827956) (lf 51129237069845) (lf 51129237069845)) (lf 9002857885867424759972) (lf 12396644407632502292496) (lf 2007267))) (node (node (node (lf 40133852274697) (lf 3277079) (lf 40133852274697) (lf 40133852274697)) (lf 106113677861009) (lf 1564735) (lf 1126020867820241050)) (node (node (lf 3422740499) (lf 3211615) (lf 3422740499) (lf 3422740499)) (lf 128105521160359) (lf 112713432342661) (lf 15504023779)) (node (node (lf 10671546515) (lf 116558702215196) (lf 10671546515) (lf 10671546515)) (lf 35737416622121) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 6936696433977169445004) (lf 15772155968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953526453) (lf 5839167571) (lf 2056315)))) (node (node (node (node (lf 106662426886276) (lf 68726792364093) (lf 106662426886276) (lf 106662426886276)) (node (lf 855771900802187414) (lf 123158724870216) (lf 855771900802187414) (lf 855771900802187414)) (lf 12685107355) (lf 121510330671253)) (node (node (lf 110512261177481) (lf 3162411) (lf 110512261177481) (lf 110512261177481)) (lf 99517413531813) (lf 1564847) (lf 123709890928845)) (node (node (lf 29138736029701) (lf 3309947) (lf 29138736029701) (lf 29138736029701)) (lf 1925293) (lf 98530627489893313900199942) (lf 56631493189671)) (node (node (lf 119307280507017) (lf 11274616867) (lf 119307280507017) (lf 119307280507017)) (lf 106114751733905) (lf 14832771277) (lf 1958095))) (node (node (node (lf 13221798021) (lf 794689) (lf 13221798021) (lf 13221798021)) (node (lf 35736342732825) (lf 15772336214) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 972895731106496662)) (node (node (lf 9961593105863934074886) (lf 3211583) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 56627600613383) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 99516071190661) (lf 126453501706256) (lf 99516071190661) (lf 99516071190661)) (lf 12684992677) (lf 1646665) (lf 57731273498665)) (node (node (lf 87421711769747) (lf 109962437656616) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834789) (lf 7449862223) (lf 130857723297968))) (node (node (node (lf 11208417415) (lf 3178765) (lf 11208417415) (lf 11208417415)) (lf 88521357598865) (lf 139101174472877) (lf 1008925627905540248)) (node (node (lf 2951695242168969052168) (lf 3244363) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 26940786663461) (lf 46734412161093) (lf 123709890961569)) (node (node (lf 47830433718279) (lf 126454038577176) (lf 47830433718279) (lf 47830433718279)) (lf 7449468943) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 51131384602653) (lf 126455917625396) (lf 51131384602653) (lf 51131384602653)) (lf 9002857885867424645268) (lf 123709085573265) (lf 2056403))) (node (node (node (lf 79791760605864921497911300) (lf 3326235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7084274890716363292816) (lf 1432179870104240158) (lf 51133398294557)) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (lf 6789194545579406164104) (lf 125908377247941) (lf 55531981545509)) (node (node (lf 14429708439) (lf 126454307012636) (lf 14429708439) (lf 14429708439)) (lf 26941055115281) (lf 1925325) (lf 16980484325)) (node (node (lf 8117414155484147122316) (lf 14227767363) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953526425) (lf 5839151123) (lf 13946297033705294348346))))) (node (node (node (node (node (lf 155653) (lf 2056379) (lf 155653) (lf 155653)) (node (lf 17044242358287) (lf 15033983072) (lf 17044242358287) (lf 17044242358287)) (lf 106115288604825) (lf 14430134419)) (node (node (lf 92919001325703) (lf 3195173) (lf 92919001325703) (lf 92919001325703)) (lf 1351717) (lf 12953575611) (lf 68725718556749)) (node (node (lf 14161240211) (lf 3178861) (lf 14161240211) (lf 14161240211)) (lf 8560118009301034107016) (lf 8412634141899923931268) (lf 486444291670442020)) (node (node (lf 13745439023113) (lf 105563719991326) (lf 13745439023113) (lf 13745439023113)) (lf 97318524493969) (lf 1925339) (lf 15906480301))) (node (node (node (lf 2483200005) (lf 1139548161054572732) (lf 2483200005) (lf 2483200005)) (node (lf 18144022470681) (lf 117661971955796) (lf 18144022470681) (lf 18144022470681)) (lf 1548349) (lf 9003002017000365523092)) (node (node (lf 9887797121270329483268) (lf 3326251) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125905424130181) (lf 35738221944865) (lf 139103322218653)) (node (node (lf 46732801122309) (lf 86871082516496) (lf 46732801122309) (lf 46732801122309)) (lf 4094042157) (lf 127008023060679) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 14227767331) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959857203) (lf 15906611405) (lf 16040714415))) (node (node (node (lf 4764803079) (lf 3227907) (lf 4764803079) (lf 4764803079)) (node (lf 35736342700049) (lf 15772418144) (lf 35736342700049) (lf 35736342700049)) (lf 95509714816837451367415836) (lf 119311441764505)) (node (node (lf 96217938927759) (lf 3195205) (lf 96217938927759) (lf 96217938927759)) (lf 96218610196615) (lf 869298094524989600) (lf 52232641437727)) (node (node (lf 117110136348821) (lf 10200834072) (lf 117110136348821) (lf 117110136348821)) (lf 15906218125) (lf 468414498119122952) (lf 7047258153)) (node (node (lf 120409073901723) (lf 126455112319016) (lf 120409073901723) (lf 120409073901723)) (lf 32988906012692) (lf 13893165199) (lf 1007699))) (node (node (node (lf 13745036271623) (lf 3326223) (lf 13745036271623) (lf 13745036271623)) (lf 123708011454623) (lf 139100905906333) (lf 6376087635)) (node (node (lf 7674638256168252850316) (lf 3342673) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 468400752277372936) (lf 55531042086981) (lf 123709823844512)) (node (node (lf 10268893331) (lf 10469269532) (lf 10268893331) (lf 10268893331)) (lf 12819226791) (lf 647245) (lf 876643)) (node (node (lf 103914654638235) (lf 109964048269376) (lf 103914654638235) (lf 103914654638235)) (lf 12819259559) (lf 14027432081) (lf 1126034062429536434)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615677) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 52231030431767) (lf 15436636262) (lf 52231030431767) (lf 52231030431767)) (lf 4228341811) (lf 51132995624981)) (node (node (lf 92918464454789) (lf 3326245) (lf 92918464454789) (lf 92918464454789)) (lf 55528894308389) (lf 106115691307167) (lf 105181121517887267174711324)) (node (node (lf 29138736029715) (lf 3211631) (lf 29138736029715) (lf 29138736029715)) (lf 876589) (lf 47834058006599) (lf 9003074085041039229124)) (node (node (lf 13745371906056) (lf 116558836432926) (lf 13745371906056) (lf 13745371906056)) (lf 11879702673) (lf 6241787981) (lf 139104127393965))) (node (node (node (lf 10000343173) (lf 2048238) (lf 10000343173) (lf 10000343173)) (node (lf 18144022437905) (lf 14227955796) (lf 18144022437905) (lf 18144022437905)) (lf 68723570860085) (lf 51682885648454)) (node (node (lf 112710479126669) (lf 3277107) (lf 112710479126669) (lf 112710479126669)) (lf 125906229436549) (lf 292768064666468384) (lf 139103053652125)) (node (node (lf 117108257235091) (lf 9664225296) (lf 117108257235091) (lf 117108257235091)) (lf 7315234853) (lf 118211393151111) (lf 1071984270166999206)) (node (node (lf 7969822190145161576584) (lf 15435874339) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482931) (lf 1695823) (lf 16040927441))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 87046201075363972919820312) (lf 15772450916) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 103916399665309) (lf 123709622493385)) (node (node (lf 927837190414786694) (lf 3342661) (lf 927837190414786694) (lf 927837190414786694)) (lf 127004935774343) (lf 680003) (lf 6510338141)) (node (node (lf 7822230220957885309074) (lf 10201096216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228259887) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 981886983952621714) (lf 12080144436) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973625493) (lf 53331750412361) (lf 679987))) (node (node (node (lf 22541666164741) (lf 3293461) (lf 22541666164741) (lf 22541666164741)) (lf 106113677893777) (lf 9298023808194401632412) (lf 16846135515)) (node (node (lf 1543675923) (lf 3293533) (lf 1543675923) (lf 1543675923)) (lf 92919941079177) (lf 97926681115943859833552900) (lf 1859683)) (node (node (lf 10268893319) (lf 10469531676) (lf 10268893319) (lf 10268893319)) (lf 16040452239) (lf 745551) (lf 1925347)) (node (node (lf 121508719730843) (lf 125357211287616) (lf 121508719730843) (lf 121508719730843)) (lf 101167016493206) (lf 15101206673) (lf 16443547861)))) (node (node (node (node (lf 1204359) (lf 8389501021) (lf 1204359) (lf 1204359)) (node (lf 105014166282391) (lf 16913031292) (lf 105014166282391) (lf 105014166282391)) (lf 4501284810151336230938) (lf 46734747664404)) (node (node (lf 110512261111941) (lf 3260711) (lf 110512261111941) (lf 110512261111941)) (lf 88253503491431971867082756) (lf 1564859) (lf 139103053766869)) (node (node (lf 15944596496389) (lf 3187075) (lf 15944596496389) (lf 15944596496389)) (lf 10994736881380318609442) (lf 56629748359175) (lf 9003074083391570215076)) (node (node (lf 88520954929289) (lf 126454441230366) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766673) (lf 5167947789) (lf 1958119))) (node (node (node (lf 13221601413) (lf 16779165886) (lf 13221601413) (lf 13221601413)) (node (lf 53328528793617) (lf 125358687682646) (lf 53328528793617) (lf 53328528793617)) (lf 68723839311925) (lf 119311441649815)) (node (node (lf 17043571204103) (lf 3277117) (lf 17043571204103) (lf 17043571204103)) (lf 1368103) (lf 106115557171377) (lf 9298167940976811278492)) (node (node (lf 86321931657349) (lf 117657408552976) (lf 86321931657349) (lf 86321931657349)) (lf 12685025453) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 50029859676187) (lf 105564391079976) (lf 50029859676187) (lf 50029859676187)) (lf 1466515) (lf 6375989319) (lf 15906709681))) (node (node (node (lf 10134610055) (lf 3211529) (lf 10134610055) (lf 10134610055)) (node (lf 88521357631633) (lf 16912449643) (lf 88521357631633) (lf 88521357631633)) (lf 106115557138589) (lf 1008925627905638600)) (node (node (lf 2951623176328392572936) (lf 3342663) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 15503515783) (lf 1728707) (lf 6510223393)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 3154436111) (lf 114912455598217) (lf 128108608430249)) (node (node (lf 51131384569883) (lf 117659824472116) (lf 51131384569883) (lf 51131384569883)) (lf 9002857885867424759956) (lf 123709085573321) (lf 2007251))) (node (node (node (lf 40134926016521) (lf 3293463) (lf 40134926016521) (lf 40134926016521)) (lf 123705863905425) (lf 35738356244511) (lf 1810525)) (node (node (lf 3025491222364862709779) (lf 3277151) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 97318121808009) (lf 125908377215173) (lf 1053968771944571074)) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (lf 26941189333009) (lf 1695949) (lf 68726792429613)) (node (node (lf 8117288054694580748428) (lf 138551351017536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12416622761) (lf 6107603027) (lf 8389615707)))) (node (node (node (node (lf 1089541) (lf 563017030879117372) (lf 1089541) (lf 1089541)) (node (lf 855771900802187406) (lf 125357748158536) (lf 855771900802187406) (lf 855771900802187406)) (lf 16845873339) (lf 9003002018649834406084)) (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (lf 95119098552453) (lf 1564831) (lf 139103322218709)) (node (node (lf 46730922074117) (lf 3342715) (lf 46730922074117) (lf 46730922074117)) (lf 1532079) (lf 98531217785703672605851654) (lf 495453140528414790)) (node (node (lf 88520954912905) (lf 12080021539) (lf 88520954912905) (lf 88520954912905)) (lf 12953460905) (lf 15906513101) (lf 1958063))) (node (node (node (lf 7231862348606289805445) (lf 211114554818624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528777241) (lf 138552827412566) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 118761685827734)) (node (node (lf 9961593105864873598982) (lf 3244351) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10846892702916925472774) (lf 869299194305118384) (lf 53332690001999)) (node (node (lf 117108257235077) (lf 9664552976) (lf 117108257235077) (lf 117108257235077)) (lf 11611185293) (lf 44535120453701) (lf 7047274569)) (node (node (lf 102815008792731) (lf 116559507521576) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834773) (lf 6375989263) (lf 130857723101360))) (node (node (node (lf 13355901063) (lf 3244301) (lf 13355901063) (lf 13355901063)) (lf 106113677910169) (lf 139101174472861) (lf 1008925627771322520)) (node (node (lf 97316511015049) (lf 3260747) (lf 97316511015049) (lf 97316511015049)) (lf 22542605918217) (lf 55530505183301) (lf 123709890896033)) (node (node (lf 47830836371475) (lf 10201423896) (lf 47830836371475) (lf 47830836371475)) (lf 4058562945784431820814) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 51129237020685) (lf 12080472116) (lf 51129237020685) (lf 51129237020685)) (lf 12416606375) (lf 123709085556937) (lf 2056371))) (node (node (node (lf 79791760605869319544422404) (lf 3211553) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 303139) (lf 1432179870104141854) (lf 53332555767885)) (node (node (lf 14161191059) (lf 3195235) (lf 14161191059) (lf 14161191059)) (lf 8560118009301034123428) (lf 117111747289221) (lf 59930162274341)) (node (node (lf 14429642887) (lf 10469859356) (lf 14429642887) (lf 14429642887)) (lf 35737416605713) (lf 1695939) (lf 15906676941)) (node (node (lf 8117414157133615890572) (lf 14228676692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12416524441) (lf 14430150867) (lf 2072827))))) (node (node (node (node (node (lf 286725) (lf 16846119099) (lf 286725) (lf 286725)) (node (lf 34636696870935) (lf 15301640259) (lf 34636696870935) (lf 34636696870935)) (lf 864792845361676440) (lf 14698569875)) (node (node (lf 110511187370119) (lf 3227941) (lf 110511187370119) (lf 110511187370119)) (lf 29140078370853) (lf 12953575599) (lf 51132995575837)) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 385069) (lf 8412670170696942895236) (lf 486445941139210276)) (node (node (lf 18143619751945) (lf 10603749406) (lf 18143619751945) (lf 18143619751945)) (lf 11879702697) (lf 1053962173398220994) (lf 139104127590605))) (node (node (node (lf 4630683653) (lf 1139548160517701820) (lf 4630683653) (lf 4630683653)) (node (lf 18144022470673) (lf 123159530176596) (lf 18144022470673) (lf 18144022470673)) (lf 35738222026805) (lf 9003002018649834291348)) (node (node (lf 9887797121271134789636) (lf 3211569) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 99517413499013) (lf 4362575921) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 92368640737296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7315267629) (lf 118210990497927) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 14362001443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 14832738445) (lf 16040960233))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 53328528744465) (lf 138553498501216) (lf 53328528744465) (lf 53328528744465)) (lf 106115557187765) (lf 123709622509769)) (node (node (lf 113810124972175) (lf 3227973) (lf 113810124972175) (lf 113810124972175)) (lf 127005338443943) (lf 1597507) (lf 12913153249393756454942)) (node (node (lf 117110136283269) (lf 92369177608216) (lf 117110136283269) (lf 117110136283269)) (lf 8707709976289488437388) (lf 468418346611163144) (lf 57731139051561)) (node (node (lf 837756402579759250) (lf 11275165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 29140413874196) (lf 16040714383) (lf 1007667))) (node (node (node (lf 22541666164743) (lf 3178773) (lf 22541666164743) (lf 22541666164743)) (lf 88521223381137) (lf 7084401006900703232156) (lf 8255168603)) (node (node (lf 7674638256168252850312) (lf 3178845) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 468400752277356552) (lf 55531042021381) (lf 123709823778976)) (node (node (lf 118207768879251) (lf 92369446043676) (lf 118207768879251) (lf 118207768879251)) (lf 11745419407) (lf 745549) (lf 1007723)) (node (node (lf 86322065875085) (lf 116561118134336) (lf 86322065875085) (lf 86322065875085)) (lf 12819161239) (lf 15101206729) (lf 16980549861)))) (node (node (node (node (lf 1106053) (lf 68727732019293) (lf 1106053) (lf 1106053)) (node (lf 2287540397372235497486) (lf 1925187) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 8254906427) (lf 51132995510293)) (node (node (lf 110510650499205) (lf 3162407) (lf 110510650499205) (lf 110510650499205)) (lf 55528088969221) (lf 12953575599) (lf 123709890978005)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (lf 385059) (lf 56630151028807) (lf 9003074085041039229092)) (node (node (lf 17593863946248) (lf 117658348077086) (lf 17593863946248) (lf 17593863946248)) (lf 106114751766697) (lf 7315529805) (lf 9298226494919463764140))) (node (node (node (lf 11074084997) (lf 16779165886) (lf 11074084997) (lf 11074084997)) (node (lf 35736342749209) (lf 15772319828) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 51682885648406)) (node (node (lf 112710479093893) (lf 3309875) (lf 112710479093893) (lf 112710479093893)) (lf 810742502202318980) (lf 106115691421873) (lf 9298167940976811344076)) (node (node (lf 99516339626131) (lf 13087408144) (lf 99516339626131) (lf 99516339626131)) (lf 7315365933) (lf 127007486173319) (lf 1044962122311188646)) (node (node (lf 7969822190145161560200) (lf 1925155) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550840499) (lf 5436465223) (lf 16040927409))) (node (node (node (lf 10134560903) (lf 3326211) (lf 10134560903) (lf 10134560903)) (node (lf 87046201075363972919820304) (lf 138553766936676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100906021045) (lf 123709622493337)) (node (node (lf 927837191354310790) (lf 3211591) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419399) (lf 811075) (lf 53332690051105)) (node (node (lf 7822230218758660702340) (lf 13087473688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3288719375) (lf 119311039013063) (lf 128108608659625)) (node (node (lf 1286173) (lf 13087703092) (lf 1286173) (lf 1286173)) (lf 103915996881045) (lf 53331750363153) (lf 67076786634802))) (node (node (node (lf 40133852209157) (lf 3211543) (lf 40133852209157) (lf 40133852209157)) (lf 123705863938193) (lf 9298010295745849426076) (lf 14832853147)) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (lf 128104447402149) (lf 117111747322053) (lf 6913040483)) (node (node (lf 118207768879239) (lf 13087506460) (lf 118207768879239) (lf 118207768879239)) (lf 8781505959783715618958) (lf 745539) (lf 2056427)) (node (node (lf 121506840682645) (lf 126456722931776) (lf 121506840682645) (lf 121506840682645)) (lf 104465954029718) (lf 8265082710607389065360) (lf 16443547829)))) (node (node (node (node (lf 1597575) (lf 8389500989) (lf 1597575) (lf 1597575)) (node (lf 7010483411371519295630) (lf 116561655005256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12819341499) (lf 50583239688212)) (node (node (lf 92919001391241) (lf 3309863) (lf 92919001391241) (lf 92919001391241)) (lf 88255274378863047984037892) (lf 12819325087) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 1433773) (lf 56630687948871) (lf 9003074085041038983332)) (node (node (lf 101715631349911) (lf 10604077086) (lf 101715631349911) (lf 101715631349911)) (lf 12953460909) (lf 7315628109) (lf 16040911055))) (node (node (node (lf 11074183301) (lf 1024097) (lf 11074183301) (lf 11074183301)) (node (lf 53330676293663) (lf 126458199326806) (lf 53330676293663) (lf 53330676293663)) (lf 35738221912093) (lf 118761685926086)) (node (node (lf 25840603766799) (lf 3309885) (lf 25840603766799) (lf 25840603766799)) (lf 25841275035655) (lf 106115557171361) (lf 9298154428528259072156)) (node (node (lf 99516339658901) (lf 123154966773776) (lf 99516339658901) (lf 99516339658901)) (lf 11879686285) (lf 8486430125394151096454) (lf 7047274597)) (node (node (lf 10404369013426366930962) (lf 11274838056) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824083) (lf 7449731143) (lf 15906513073))) (node (node (node (lf 11208351879) (lf 3227913) (lf 11208351879) (lf 11208351879)) (node (lf 106113677910173) (lf 16913358972) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472885) (lf 1008925627905638552)) (node (node (lf 2951695233922430500872) (lf 3162443) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1035923583082487942) (lf 1859779) (lf 436900847076114464)) (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (lf 7449468967) (lf 119310502109321) (lf 15638241481)) (node (node (lf 33537319477269) (lf 123157382692916) (lf 33537319477269) (lf 33537319477269)) (lf 9002839869819446395028) (lf 14027448521) (lf 2007219))) (node (node (node (lf 40134926082057) (lf 3326231) (lf 40134926082057) (lf 40134926082057)) (lf 123708011454617) (lf 35738356146207) (lf 53332555817045)) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (lf 101716168319113) (lf 117111478853765) (lf 1876069)) (node (node (lf 10671546503) (lf 123155772080156) (lf 10671546503) (lf 10671546503)) (lf 35737416622097) (lf 1679555) (lf 13429720636300764741676)) (node (node (lf 8117414157133615939732) (lf 13422362691) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622745) (lf 5704933395) (lf 8389615675)))) (node (node (node (node (lf 1409359877) (lf 139105067180221) (lf 1409359877) (lf 1409359877)) (node (lf 855771900802154638) (lf 126457259802696) (lf 855771900802154638) (lf 855771900802154638)) (lf 12819325083) (lf 8117540287063797563540)) (node (node (lf 6198790635083801870468) (lf 3244331) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125905692598437) (lf 12819226783) (lf 123709890928797)) (node (node (lf 46732801155093) (lf 3342721) (lf 46732801155093) (lf 46732801155093)) (lf 128655344124076) (lf 118211393167559) (lf 495453140528414758)) (node (node (lf 101715631349909) (lf 12885426211) (lf 101715631349909) (lf 101715631349909)) (lf 11879653521) (lf 14832738501) (lf 16040714415))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 35736342732817) (lf 125359358771296) (lf 35736342732817) (lf 35736342732817)) (lf 68723570745373) (lf 118211594469526)) (node (node (lf 87420906365063) (lf 3326271) (lf 87420906365063) (lf 87420906365063)) (lf 10847144904496058220550) (lf 869299194305118368) (lf 53332690001951)) (node (node (lf 117110136316053) (lf 138548129792016) (lf 117110136316053) (lf 117110136316053)) (lf 15906218149) (lf 40136939708425) (lf 7047274537)) (node (node (lf 120407194837147) (lf 117659019165736) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 14027448519) (lf 130857454665904))) (node (node (node (lf 13356032135) (lf 3260685) (lf 13356032135) (lf 13356032135)) (lf 123705863954585) (lf 103915996946589) (lf 1794139)) (node (node (lf 97317584773257) (lf 3293515) (lf 97317584773257) (lf 97317584773257)) (lf 26940786647049) (lf 55531042054213) (lf 123709622460577)) (node (node (lf 47830836371463) (lf 15771828248) (lf 47830836371463) (lf 47830836371463)) (lf 11879702695) (lf 8560262138234951729288) (lf 1049465172316979368)) (node (node (lf 2213753419977885646860) (lf 138550545711156) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 12819308711) (lf 14027432137) (lf 1859795))) (node (node (node (lf 84122371432583) (lf 3244321) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 1432179320012783646) (lf 68725987057749)) (node (node (lf 10403111059) (lf 3228003) (lf 10403111059) (lf 10403111059)) (lf 8560081976655523119240) (lf 125907840311429) (lf 486445941139456068)) (node (node (lf 7895918115861830975622) (lf 138548935098396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737416572945) (lf 1794255) (lf 15906676909)) (node (node (lf 1302559) (lf 14362001475) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 14698586323) (lf 16980599003))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 548869) (lf 548869)) (node (lf 34636696838159) (lf 15302418532) (lf 34636696838159) (lf 34636696838159)) (lf 4094124083) (lf 8043744303020015894674)) (node (node (lf 110512261111943) (lf 3260709) (lf 110512261111943) (lf 110512261111943)) (lf 55528357437477) (lf 12953575583) (lf 68725718556701)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 368675) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 144128933447761928) (lf 13087522846) (lf 144128933447761928) (lf 144128933447761928)) (lf 106114751783057) (lf 1679437) (lf 139104127590573))) (node (node (node (lf 4630814725) (lf 1139544861982818492) (lf 4630814725) (lf 4630814725)) (node (lf 35736342749213) (lf 125358553464916) (lf 35736342749213) (lf 35736342749213)) (lf 35738222026781) (lf 1761367)) (node (node (lf 86321394720901) (lf 3244337) (lf 86321394720901) (lf 86321394720901)) (lf 125906229502117) (lf 4362575905) (lf 121510330736797)) (node (node (lf 86321931657363) (lf 98965710602256) (lf 86321931657363) (lf 86321931657363)) (lf 4094009381) (lf 127007083520135) (lf 131407143297191)) (node (node (lf 7969822190145161576596) (lf 15033172003) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 15906480269) (lf 16040960209))) (node (node (node (lf 2617434119) (lf 3260675) (lf 2617434119) (lf 2617434119)) (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 123709622509721)) (node (node (lf 113811198713999) (lf 3260741) (lf 113811198713999) (lf 113811198713999)) (lf 11342766215) (lf 565315) (lf 1843297)) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1433647) (lf 468418346611146760) (lf 7047028777)) (node (node (lf 981886983952629915) (lf 138549740404776) (lf 981886983952629915) (lf 981886983952629915)) (lf 32988905898004) (lf 1071971074416623758) (lf 811091))) (node (node (node (lf 40133852209159) (lf 3227925) (lf 40133852209159) (lf 40133852209159)) (lf 106113677893785) (lf 9298023808194401697964) (lf 4501428942933745877018)) (node (node (lf 7674638256168252833928) (lf 3195229) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121824421) (lf 97926090784102505085681668) (lf 123709555343520)) (node (node (lf 10671562903) (lf 98966515908636) (lf 10671562903) (lf 10671562903)) (lf 16040452263) (lf 876621) (lf 1941739)) (node (node (lf 103914386186389) (lf 117660629778496) (lf 103914386186389) (lf 103914386186389)) (lf 104465954128038) (lf 123709085524113) (lf 16980549845)))) (node (node (node (node (lf 1204357) (lf 68727732019261) (lf 1204357) (lf 1204357)) (node (lf 3468267126628559306766) (lf 1597547) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 3959840795) (lf 50583239802948)) (node (node (lf 92919001325701) (lf 3211559) (lf 92919001325701) (lf 92919001325701)) (lf 55528894341157) (lf 12953575583) (lf 139103322218715)) (node (node (lf 46731190509587) (lf 3342703) (lf 46731190509587) (lf 46731190509587)) (lf 483375) (lf 56630687899719) (lf 8707908163813707907236)) (node (node (lf 17593863929864) (lf 123155906297886) (lf 17593863929864) (lf 17593863929864)) (lf 97318390276241) (lf 6241755205) (lf 1957999))) (node (node (node (lf 13221568645) (lf 2048190) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793625) (lf 138552693194836) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 47834259308566)) (node (node (lf 112711552835717) (lf 3178813) (lf 112711552835717) (lf 112711552835717)) (lf 1026915284316102788) (lf 106115691421857) (lf 8265136760400524181660)) (node (node (lf 117108525670547) (lf 109960827043856) (lf 117108525670547) (lf 117108525670547)) (lf 3984766962290204639244) (lf 127008023044231) (lf 1071984270166769830)) (node (node (lf 17044376608787) (lf 16912449571) (lf 17044376608787) (lf 17044376608787)) (lf 12148170899) (lf 6376005711) (lf 16040730801))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 87046201075363972785569808) (lf 15435915366) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 139100906021021) (lf 119311307448473)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (lf 15503581351) (lf 1614019) (lf 6510338081)) (node (node (lf 7822230220957683957892) (lf 109961363914776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449485359) (lf 119310502125705) (lf 15638257865)) (node (node (lf 33537051025429) (lf 109963242962996) (lf 33537051025429) (lf 33537051025429)) (lf 6936804533563976614036) (lf 12396576851988690042896) (lf 2056437))) (node (node (node (lf 22541666230281) (lf 3227927) (lf 22541666230281) (lf 22541666230281)) (lf 123708011454621) (lf 9298023808193998979228) (lf 14698569883)) (node (node (lf 3422724115) (lf 3162463) (lf 3422724115) (lf 3422724115)) (lf 101716168335497) (lf 125907840344261) (lf 106993846205060452603936802)) (node (node (lf 14429659287) (lf 109961632350236) (lf 14429659287) (lf 14429659287)) (lf 1450033) (lf 876635) (lf 1941613)) (node (node (lf 121508719730837) (lf 12885778496) (lf 121508719730837) (lf 121508719730837)) (lf 104465551376534) (lf 1728595) (lf 16443416757)))) (node (node (node (node (lf 1597587) (lf 8389369917) (lf 1597587) (lf 1597587)) (node (lf 720663361889681550) (lf 117661166649416) (lf 720663361889681550) (lf 720663361889681550)) (lf 12685107379) (lf 119311307530389)) (node (node (lf 110511187435657) (lf 3326247) (lf 110511187435657) (lf 110511187435657)) (lf 88255274414894044026257412) (lf 12819226783) (lf 139103053766813)) (node (node (lf 46731190542357) (lf 3244411) (lf 46731190542357) (lf 46731190542357)) (lf 1532077) (lf 56630687883271) (lf 1892455)) (node (node (lf 119307817394327) (lf 138549069316126) (lf 119307817394327) (lf 119307817394327)) (lf 11879686289) (lf 14027432133) (lf 16040911023))) (node (node (node (lf 13221666949) (lf 1024065) (lf 13221666949) (lf 13221666949)) (node (lf 18143888220177) (lf 14362173526) (lf 18143888220177) (lf 18143888220177)) (lf 33538661785629) (lf 118761685926038)) (node (node (lf 25840603750407) (lf 3326269) (lf 25840603750407) (lf 25840603750407)) (lf 56628003282983) (lf 106115557105825) (lf 9298167940976408625308)) (node (node (lf 117108525703317) (lf 125353990062096) (lf 117108525703317) (lf 117108525703317)) (lf 15906250925) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 10404369013426501148690) (lf 13087604776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1482805) (lf 5302181903) (lf 130857723298000))) (node (node (node (lf 13355835527) (lf 3326217) (lf 13355835527) (lf 13355835527)) (lf 123705863954589) (lf 106115557073053) (lf 977398781112287384)) (node (node (lf 2951695242168969052172) (lf 3195211) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1384489) (lf 1613893) (lf 123709890961617)) (node (node (lf 47830836387863) (lf 125354526933016) (lf 47830836387863) (lf 47830836387863)) (lf 7449600047) (lf 8560262142083443769540) (lf 15638241449)) (node (node (lf 51129505521685) (lf 125356405981236) (lf 51129505521685) (lf 51129505521685)) (lf 9002857884217955877012) (lf 15101206735) (lf 2056419))) (node (node (node (lf 79791760533807327459983364) (lf 3244315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 123708011454609) (lf 1432179870104240174) (lf 68725718605909)) (node (node (lf 10403094675) (lf 3342687) (lf 10403094675) (lf 10403094675)) (lf 128104447385737) (lf 125907571875973) (lf 59930162520133)) (node (node (lf 118208171532423) (lf 125354795368476) (lf 118208171532423) (lf 118208171532423)) (lf 35737416605737) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 8117414157133615939724) (lf 13423370312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953526441) (lf 6107619411) (lf 8255135803)))) (node (node (node (node (lf 4630585349) (lf 1139548161054703836) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 13422649416) (lf 855771350710796430) (lf 855771350710796430)) (lf 16845856923) (lf 9003002018649834406036)) (node (node (lf 7379454313395251101828) (lf 3260715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 99517145063557) (lf 1581121) (lf 139103322218701)) (node (node (lf 46731190509573) (lf 83572547584016) (lf 46731190509573) (lf 46731190509573)) (lf 1417261) (lf 127007486189767) (lf 468430992672604198)) (node (node (lf 119307817394325) (lf 1597475) (lf 119307817394325) (lf 119307817394325)) (lf 12953460881) (lf 15906480325) (lf 16040911055))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 95507501207548606221221916) (lf 123709622509781)) (node (node (lf 96216999387271) (lf 3350935) (lf 96216999387271) (lf 96216999387271)) (lf 10847144907794593103878) (lf 869299194305052832) (lf 53332689936415)) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (lf 12684992653) (lf 468418346611163204) (lf 57731273269289)) (node (node (lf 120407060603027) (lf 123156577386536) (lf 120407060603027) (lf 120407060603027)) (lf 33538661720085) (lf 16040730831) (lf 129757943038128))) (node (node (node (lf 7305658333200028598407) (lf 3211535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677910161) (lf 139100905971885) (lf 6376104027)) (node (node (lf 6493974569610265067656) (lf 3342667) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 468400752277372964) (lf 46734143692805) (lf 123709823844560)) (node (node (lf 10256524826167014998022) (lf 138548666662936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819243183) (lf 8560262142083443769480) (lf 893035)) (node (node (lf 3394471143134332141580) (lf 12885450816) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 12819308695) (lf 15101206733) (lf 1859763))) (node (node (node (lf 92918464454791) (lf 3326241) (lf 92918464454791) (lf 92918464454791)) (lf 417827) (lf 12953575611) (lf 53332555767837)) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (lf 8560118005452542083208) (lf 125908377182341) (lf 486445941139456036)) (node (node (lf 1253401) (lf 92369580261406) (lf 1253401) (lf 1253401)) (lf 11215908654132681342992) (lf 1925327) (lf 16980484301)) (node (node (lf 52229017165851) (lf 14362894422) (lf 52229017165851) (lf 52229017165851)) (lf 106115288703129) (lf 14295916691) (lf 16980598971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18aa3fcc7650ff1 0x1aec3154a578a1e 0x1f541ec4a598a2a 0xa9422e83cf879e) (w 0xeac1f443d9827e 0x4fc14f83ce94b7 0x297e2f8862c94bb 0x298619c833b03e1)) (q (w 0x120e241848d0639 0x209641387cf1049 0xf4a413c11d0785 0xfba531c45307fe) (w 0xc7424c882d06ce 0x2996412844f08c6 0x1c3e38787d10e29 0x1caa38ac36b0195))) (q (q (w 0x1f644154a678fbe 0x1de401b850294d3 0x1ff440f861b0c3e 0x712535c5fd0fce) (w 0x18b20f0c1e101ee 0x1f4c30e4a6d8f96 0x1fec40f461d8c4a 0x4b40f846258fce)) (q (w 0x147431d4a6f8372 0x51427a862094e3 0x29d608a83c294e7 0x275a449c90d1125) (w 0x289a53bc9dd0ef2 0x265a53cca2f0ef2 0x29ee52289f304c6 0x29f620083ff1365)))) (q (q (q (w 0x1206240848b0639 0x208a53fc6ed0e35 0x4f430f4a818ff6 0x27ac3bc86249507) (w 0x263a542c9e513e6 0x1b7a543c27504b6 0x19344df4a898bca 0x11545404a8b9376)) (q (w 0x2a3e3f48a80951b 0x117c4114a9188aa 0x127418e4a938ff6 0x28643278a24952b) (w 0x19443268a14952f 0x17ec31b4a97952e 0x28643248a309533 0x191c3288a169537))) (q (q (w 0x123c4174a9b9536 0x2a7e3c9882c953b 0x265c550c7fb0912 0x126c1f64aa39326) (w 0x2a9e3e38700954b 0x27aa554c49b07d1 0x2aae4d989e30eb2 0x2792556c7790e15)) (q (w 0x1c2a557c9e30c9e 0xfec4d94ab18eb2 0xfdc4a44ab387f2 0x252255acab3128a) (w 0x2ade53e894507fa 0x27a255cc4ed0c35 0x263a55dc9e30ca2 0x208255ec9890ca2))))) (q (q (q (q (w 0x1fbc5414abf8ff6 0x2b06292863a9507 0x57a561c7351479 0xa6418e486d90da) (w 0x259c09e8970958b 0x2b261c6831c958f 0x130a565c4ed0c39 0x17943744acd8736)) (q (w 0x25bc3288974959f 0x2b4e3bc882495a3 0x26c2425c84b10e5 0x21ce53e89c90806) (w 0x2b563f487e713a1 0x15c445088f511b9 0x1e6c18e4ad78626 0xf4a56dc76915b3))) (q (q (w 0x12ea56ec131075e 0x149400c4adf8736 0x2b8e14c83ce95c3 0x1de4572c79b0f71) (w 0x1fa422a882295cf 0x96c24784c095d3 0xc4c42788a295d7 0x99c09a89c89147)) (q (w 0x2bbe2fd861e95db 0x25a44b38a9112f9 0xb1c1f64aed95da 0x2bce247821c95e3) (w 0x1c0257ac4830975 0x1fa44114af78f92 0x1ffc18e4af988c2 0x21be488886e95f7)))) (q (q (q (w 0x2b1c09a813713a1 0x1aa43f3861e958f 0xfd41fd89b095fb 0x2c061fd896495ff) (w 0xc7243ac84f10e9 0xfec4e24b038662 0x1aac3bf8824960b 0x2c263fd8af8960f)) (q (w 0xfb2585c46107a5 0x124c18e4b0d8582 0x275413a89c8961f 0x2b862688ae09623) (w 0x2c4e518827513cd 0x27a258ac39b0605 0x263a58bc26904ce 0x209258cc26904a2))) (q (q (w 0x1de43db4b1b8ede 0x2c7e3f083ea963b 0x1b7a590c7fd0ce1 0x1f2c3094b238d3e) (w 0x22864508312964b 0x2be2593c25d0dcd 0x167c3db4b298d46 0x2cb63ea881e9657)) (q (w 0x6fc3384a6594ca 0xe4418141bf8c0a 0xe3414c8302965f 0x2cce1cd84c09663) (w 0x2cd63c083910f7d 0x6b2579c26315e5 0x6259bc267026a 0x1fa45854987930e)))))) (q (q (q (q (q (w 0xe6c1804b0b8756 0x130a59dc75b1673 0x2b2a59ec26708b6 0x4cc0d64b3f8d4e) (w 0x2d0e27987109683 0xf0a5a2c8050fc5 0x8d44a04b478f96 0x2d2e3fd882a9693)) (q (w 0x210a5a6c073123d 0x2c44e8b4f9222 0x113422f831c96a3 0x2c5a788d896a7) (w 0x2b141ea4b4f8ae2 0x2d5648888d8958b 0x2d5e0de86970ce1 0xc725acc42307a5))) (q (q (w 0x21325adc44f08c6 0xebc082484d909e 0x183c3e386fc909f 0x124419c831c96bb) (w 0xeac52d83d507a6 0x2d861d887e296bf 0xc725b1c28b05bd 0x1ff43f14b658762)) (q (w 0x2da6090861096cf 0x11fc25e4b6b8cfe 0x27ac26e89e296db 0x2dc621184be96df) (w 0x1ee42de87830b09 0x1eda5b9c4d10f7a 0x1e345bac7bd066e 0x200c18e4b778f6e)))) (q (q (q (w 0x2dee0ab818c96f3 0x130c26084570901 0x13743074b7d84aa 0x2e0608b896696ff) (w 0x210e42288430015 0x21161b1835d0975 0x2e0e4bb84dd12dd 0x2e161e287cb0c21)) (q (w 0x2e1e1b1835d097d 0x1ee43de859b0f19 0x2e2e3a285429713 0x6325c6c1bb0431) (w 0x18045a24b8f80de 0x2e2e03a8b8a968b 0x2e464e784dd13ad 0xfa25c9c1530311))) (q (q (w 0x14125cac2cf16ca 0xeac1e84b978072 0x2e6e162831c9733 0x2e625a8cb510625) (w 0xed43f14b9d854e 0x22741894b9f9006 0x2e8603a8542913b 0xc7246cc8d90ae1)) (q (w 0x112c18e4ba3888a 0x27c44b4844b88ba 0x1f6c20d8ac4974b 0x6f43384ac58eda) (w 0x45c4b74ba79002 0x2eae19c83d29753 0x2e025d6c11d0789 0x1c44924b81823a))))) (q (q (q (q (w 0x1e1c3864baf80ea 0x91c11d89689763 0x2ed633d860e9767 0x20f641f883d0015) (w 0x20fe4be867f0c21 0x2de25dbc4891059 0x9fc5d64b798eda 0x135c3074bb984f6)) (q (w 0x2ef61178b7a9777 0x20b25dfc3b10841 0x1b40c74bc18ff6 0x2f1627f87109787) (w 0x2f1e1a0841b08d5 0x63a5e4c49b1065 0x2a40714bcb8232 0x2f3e1d083e8979b))) (q (q (w 0x20ca5e8c4ff0c39 0x41c3084bd3892a 0x2f5e1b280de97ab 0x32a5e9c80317a5) (w 0x26c0d64bd986ca 0x2f760a9862e97b7 0x11aa5d1c4511745 0xc5c2374bdf8672)) (q (w 0x1f2437f446988d2 0x166c3dc446f878a 0xd940664be18f7a 0x2f9603a82e297c7) (w 0x2f9e31787c70e35 0x2b5a5f4c6870c21 0x15625f5c1b10366 0x1e941a24bed8bca)))) (q (q (q (w 0x340be47a5872a 0x1e8418e4bef801e 0xccc223831c97e3 0x18d25f9c4c1097a) (w 0x180c31c4bf58c02 0xcc41e74bf782e6 0x12244174bf98986 0x1d4037892e97f7)) (q (w 0x115452a8ba297fb 0x30060ab898a97ff 0x111e22384570639 0x260a601cb6f0c25) (w 0x24544614c059552 0x54c0ab8c049187 0x301e13784c2980b 0x302602d805d07d5))) (q (q (w 0x1caa605c7c70e3d 0xacc38e4c0d8de2 0x304633681c8981f 0xf52609c04f0355) (w 0x305609c81ad005a 0x13042618485088d 0xc742238b6c982f 0x306660b83950712)) (q (w 0x184a60dc5db0dd1 0x307629c85f11722 0x1b8a60fc5d70dcd 0x5ac16a4c218d22) (w 0x308e1f383e906ba 0xf9a5a0c0911681 0x3096244882d0e4a 0x309e0d5802b034d))))))) (q (q (q (q (q (q (w 0xf541e9841517bd 0x30a61ae84c097bf 0xf4a615c0c306d9 0x19cc08388230fb6) (w 0xc72616c60f0c26 0x130c23f8485072a 0x142438f4c2f897a 0x30ce0dd84209863)) (q (w 0x2a6261ac48907cd 0xb41e74c378c7e 0x1cf450e4c398056 0x1de44104c3b8e8e) (w 0x30fe4108a54987b 0x18ba620c6470355 0xd7c5814c438a1e 0x3116028872c9607))) (q (q (w 0x20b2623c13d0c41 0x1f7c1ea4c498fae 0x17ec6234c4b8fa2 0x166c3744c4d8fde) (w 0x1d542f287bc989f 0x2136426800a98a3 0x314e37887490e59 0x151a62ac3370e25)) (q (w 0xe245d14c5780e6 0x121461483e698b3 0x2ede3e78bb69853 0x2e8a62dc2d307d5) (w 0x317626184c1090a 0x87262fc50f0e41 0x1e4c16a4c618186 0x318e41683e70f36)))) (q (q (q (w 0x11aa587c499161d 0xaac1ea4c658636 0x1e3c4164c678fda 0x31ae1b383e698d3) (w 0x31b63fd8499105a 0xeac52d836307d5 0x31c6376871c98df 0x1f8a5d5cbab07a9)) (q (w 0xd741f6441b8836 0x31d65878a5a98e7 0x143c63bc6ed0e3d 0x31ee19e882498f3) (w 0x2d4a63ec48914b5 0x20b263fc3ab18da 0x13cc1574c8196f2 0x32161ea86211907))) (q (q (w 0x321e2f2874f0abd 0x3226027805501bd 0x2fa2240c4810981 0x1a6c30f4c8b8be2) (w 0x1164224831c991b 0x32460908be8991f 0x324e18a831b08d9 0x325664783611781)) (q (w 0x1ca264bc7db1059 0x31cc2604c998de2 0xbc3104c73890a 0x327624383ec9937) (w 0x2de264fc837132d 0x3286418882f0f36 0x13a42b88b551189 0xeac0b38aa896ab))))) (q (q (q (q (w 0x2f4c54a8ca09947 0x31646174a958f26 0x1f5c3894bd398ba 0x20ba62ec81f18b3) (w 0x32965bc831d092a 0x329e51084dd1499 0x32a6018833b055d 0x2f8a38ac5c50e29)) (q (w 0x1545ec4be380aa 0x14de268853697b3 0x14d2298c4d10a61 0x1354379453589a2) (w 0x14ce26885328de7 0x141a303c4d30c0d 0x133c2804507899e 0x140e26785028a03))) (q (q (w 0x29c2282c4cf0a09 0x1d9c3c64a718c8a 0x2e5e2678b968f1b 0x31f240ec81d178d) (w 0xfd46514bc787e2 0x31363218c4c98fb 0x1dda531c13514c5 0x1d7c3ba47778ebe)) (q (w 0xaf613e82bc8eeb 0xafa15dc27d0575 0x9fc1d442bf84fa 0x13ae26384ea8753) (w 0x1462274c4c709d1 0x132428d45198992 0xa4e13d82928a37 0x139a3c8c7610f21)))) (q (q (q (w 0x1d8c37744e7898e 0xa5613d82948ddf 0x2a4a14bc27b052d 0x19145604a938fd2) (w 0x2cde1ff8b369947 0x2d0a598c3fd1661 0x1f945d84b438fd6 0x2f163f58bc49763)) (q (w 0x31e2623c7ef188d 0x1f9462e4c798e6e 0xc6618c8b7298bb 0x29aa562c7cf1589) (w 0x31bc5af4a6b8b02 0x29963fd8a6496bf 0x2a5b9c7e91859 0x210400548499092))) (q (q (w 0x2e423800a9083 0xc4a423c8990625 0x227c18948999136 0x226e45583a88627) (w 0xea244fc8ad0751 0x23542b843a99152 0x22ae46b85709153 0x15c2456c8db0ae1)) (q (w 0x237c2b848d591ba 0x235e47e86ee8ae3 0x1bba46dc9010ddd 0x23fc37748dd91f6) (w 0x1bbe47c86ee91bf 0x1fe247cc91b0ff1 0x245c3fc48fb9232 0x2236489888c8ff3)))))) (q (q (q (q (q (w 0x211a477c91311dd 0x244c1d448479226 0x22a648988a88753 0x220a377c9130ddd) (w 0x24544734883922a 0x210648a884091cf 0x22aa44cc9151131 0x245446e48ab922a)) (q (w 0x2156488885491bb 0x2212433c91110cd 0x244444848859222 0x231648888c49123) (w 0x235a467c911119d 0x243444348d79222 0x231e48688c6910f 0x234242ec90d10b9))) (q (q (w 0x243400548d1921a 0xc4e48683128017 0x21aa456c90d1159 0x23d4464486b91ea) (w 0x23ae47a88ea9193 0x2352424c8f51091 0x22fc45e48d591ea 0x218e45f8862917b)) (q (w 0x21e2445c8bf1115 0x22fc44b4879917e 0x215e45f8856912f 0x21fa45bc8bf116d) (w 0x15ec00c487f917e 0x134e26980188af7 0x62267c4cf0031 0x283c00c48bf933e)))) (q (q (q (w 0x1316262801891eb 0x62268c4d10031 0x15d400c44d589aa 0x16062c080188aeb) (w 0x6247ec9b70031 0x27dc00c48ff940e 0x24364fd80189203 0x62488c9e10031)) (q (w 0x27fc00c49139426 0x245e5058018922b 0x6248cc94d0031 0x273400c491b9406) (w 0x24b64968018929b 0x161200cc96d0031 0x442c24017802e 0x5600a85848023))) (q (q (w 0x237a2c2c28111b5 0xa0437748db8502 0x237614088dc8ddf 0xfb246bc28111ad) (w 0x15dc53548df972a 0x12b62568c9492db 0x2442237c28b08dd 0x1c124cfc16b02c6)) (q (w 0x2bdc1e049b78516 0x10cc4be49cd8516 0xe8c5a849e18862 0xf0c14489f7874a) (w 0x13cc2b049fb878e 0x280e2f289ff8eaa 0xf545d5802d055d 0x179427b8560940f))))) (q (q (q (q (w 0x58c2674a0b8eaa 0xb243964a0f82d6 0x1ffc1c884649427 0x1de4412881f0f7e) (w 0x1eda535c7570fca 0x208a57bc77b0bbe 0x11ac1e94b958682 0x11ae3ed88031756)) (q (w 0x30b615083af07a9 0x184a64acb0f07d1 0x1d6c2af4cab8242 0x164456b4cad8bca) (w 0x1bfc380875f064a 0x32c63c987b8995f 0x14444214cb38ea2 0x32d631686310bf2))) (q (q (w 0x32de36186c111a9 0x5ac50784d10ab9 0xa7c1ea4cb982c6 0x32f63f483ab1977) (w 0x32fe51387411429 0x1b7a235c7cf08d5 0x1d044eb4cc18bae 0x1d045104cc3939e)) (q (w 0x124c5814cc5949a 0x299c18082ff07ce 0x299e16487930ea2 0x331e3c982c90e55) (w 0x12b4664c48d0981 0xf42665c4bd191e 0x32a40fd4ccd806a 0x17cc5a74ccf879e)))) (q (q (q (w 0x2c941e14cd18bea 0x208c19b8afa99a7 0xae45a84afb904a 0x1fec4174b51856e) (w 0xd419e82ae99ab 0x208c3ed83d107a6 0xe1c18e4cd7904a 0x44c0c743878726)) (q (w 0x30ce1d68c328727 0xb7a66cc78f1055 0x2d5a66dc27d04f6 0x18425abc7fd0c02) (w 0x2c4384cdd822e 0x121c1f4416182c2 0x337e1d583f102f2 0x2c6a670c6750c1d))) (q (q (w 0xc3c23d4ce38ce6 0xfc45cc447988f2 0x3396392855a88f7 0x339e494825312d1) (w 0x2ae2674c51d0c69 0x4244244ceb8d4a 0x5400b891099db 0x13742a34cef8022)) (q (w 0x39a679c07519e3 0x12fa67ac0a7011a 0xfc425c4cf7891e 0x33ee1f883e899f3) (w 0x26a267ec48719f1 0x33fe13d82810dfe 0x260a680c0750319 0x9544914d0382f2)))))))) (q (q (q (q (q (q (q (w 0x22bc21f4d0584d6 0x341e152803a887f 0x183a539c7ef14e5 0x2afa684c4cb098e) (w 0x120c66a4d0b8f02 0xf5a686cabf0f02 0x1e042414d0f8756 0x344e24d8cd49a23)) (q (w 0x1dda68ac25519ed 0x345e3af88a91206 0x943824d19864a 0x347629186349a37) (w 0x232a68fc3250eed 0x131c01284e7109a 0xeac1f883d29a43 0x17ec32086369a47))) (q (q (w 0x30ae24b8c2a9a4b 0x2e2a693c7931695 0x1bfa694c4c9098e 0xd9c5a94d2b8ec6) (w 0x11446504d2d8ed2 0xfc424484bb1a5f 0x34ce3e4871e9a63 0x34d60bd81731225)) (q (w 0x33e6244845319f1 0x34de3b884e316b9 0x1c7a69cccdf1545 0x344c4c14d3b8092) (w 0x34e469fc9f31a7b 0xd3c1a48c709a73 0x1ac08d818e9a83 0x351637686fe9a87)))) (q (q (q (w 0x184430a84e319a1 0x2ffc1e74d479a12 0x352e2dc871a9a93 0x353622a845312f9) (w 0x353e3f484551a45 0x34ea6a8c153178d 0x1d9c6884d3b808e 0x33546a9cabf1a23)) (q (w 0x355e3c987bc9aab 0x1bb437e4d598e9e 0x35760da820e9ab7 0x346a6afc07505c1) (w 0x11545cc4d1b851a 0xdfa6b0c3f10fd2 0x2a845044d63914a 0x2f02550ca1113be))) (q (q (w 0xb826b2c79b0932 0x122425d4d678566 0x163c2ca87049ad3 0x434084868a9ad7) (w 0x2364456884311d2 0x5e41f889828213 0x1a2e1d583ef07ce 0x35b61eb87db1045)) (q (w 0x1d7c68f88a31211 0x35c63068d209adf 0x35b26b9c5950df9 0x1e4c4184d6d8fd2) (w 0x35de3f78a2e9aeb 0x33ea6bccd4f1a46 0x35ee1d58d3f0912 0x1e4c3a785230e51))))) (q (q (q (q (w 0x35fe3768d3a9afb 0x15126c0c42703b9 0x1d7c6954d8380ea 0x33ee1d58cfa9a57) (w 0x133a2e5c5cb0a89 0x17342a34d858072 0x5c00a88fe9b0f 0x1ac1724d898022)) (q (w 0x1fa46bb4d8b851a 0x36360a289129aef 0x27ca6c7c7930e5d 0xaba6c8c9691612) (w 0x353c6b0803518f6 0x364e12a81ca98f7 0x27926cac3890639 0x28c0ef4d979072))) (q (q (w 0x33be4f88cee9b33 0x2d726cdc79b1061 0x27ca2c6c5890b1a 0x265a6cec839106a) (w 0x1d8c37e4d9f953a 0x1e646774da18ebe 0x36963498da39696 0x369e310859d0d65)) (q (w 0xb526d4c7991695 0x1a2c4cb817b18da 0xeac1f88cdf1af6 0x1a2e69c84890e2e) (w 0x342a66fcd510319 0x328469cc7e908be 0x27c46bdcd39161e 0x34c24f8c8391b3a)))) (q (q (q (w 0x2afa6d5c93d073e 0x353c01a82af067a 0x36ac3f484551ac2 0x20d416b8cdf00de) (w 0x20d469f49f193e2 0x27c4117824719bf 0xb5c41a868a9b57 0x36ac4f8822f048e)) (q (w 0x27c615983ee8d17 0x12fa6d5c01709a1 0x9546508dad872a 0xddc4504daf891e) (w 0xb3c3954db186e2 0x20e44f34db38f2e 0xe54650468b8d16 0x2452698c4891a62))) (q (q (w 0x28e400b8011002a 0x1a2e698868a9473 0x1e4c31e87dd0e51 0x31226dac74f0a46) (w 0x363c6da872907ca 0x32126dac5230f26 0x1fbc1d781311756 0x17ec31e4c8594e6)) (q (w 0x36e62f9860e9b6f 0x206a6ddc4831941 0xc8419186ff0f82 0x120c6404dbd864a) (w 0x150a6dfc3950712 0x1bb43804dc189c2 0x36d63a78db49b87 0x97e1cf825f097d)))))) (q (q (q (q (q (w 0x36fc3a7879317c1 0x17ec68e4dc58f26 0x16742814d1d8c82 0x4c46e3c61f0c42) (w 0x1ffc4104dc9801e 0x2d2c1b48ca49b97 0x20826e6cd3919aa 0x373e18e8b530f02)) (q (w 0x36126e8c4d70a85 0x12746504dd3802a 0x30c6618863c9bab 0x35b2670c5f319c1) (w 0xe546ca4d6d88c2 0x1da43b6882a9b2b 0x376669c84829baf 0x20c26edc7db07a9))) (q (q (w 0x142431e4ddd8f42 0x14946d54ddf82a6 0x32a40f84dab8a3a 0x4c42684de187ae) (w 0x379627885609bc7 0x1bca67ac36f19e9 0xbc2ab46f38ed6 0x141c2ab476b8abe)) (q (w 0x37a609886209bcf 0x18ea666cccd07a5 0x134a6f5c52502f6 0x1e645bb4ded8c06) (w 0x37c63cd882c9bdf 0x37ce3bf86a50c49 0x37d60a1844b07a5 0xf5a6fbc3af07ad)))) (q (q (q (w 0x1c46c34df98c32 0x136c3b886fc9b0f 0x37f668489f89bf7 0x1c6a6ffc59f0a05) (w 0x1e422d8c5b10b5a 0x12641f34e019216 0x131c29f89f49c07 0xb041f34e058992)) (q (w 0x382619582929c0f 0x1852663c751198d 0x1c72705c4e50236 0x3f40e54e0d8f1e) (w 0x1adc2bb86b09c1f 0x2c438815e8d63 0xacc0a983ec8d6f 0x384e2e986e69c23))) (q (q (w 0x385604881390359 0x2fe6241845117f1 0x207a70bc837138d 0x12246654e198ef2) (w 0x12246398bf29997 0x386e3c98dbe97e7 0x143c70ec4dd0a85 0x31160278c449c3f)) (q (w 0x23f2710c77b0f7d 0x389600b8e238022 0x6a2713c835138d 0x1bf2714c3eb009e) (w 0x5bc31b4e2b8ede 0x12ec3d48abe9c5b 0x1ea65e0879b191e 0x1741b3872705a9))))) (q (q (q (q (w 0x38be04481ac8e4f 0x2c7e0b78b1f0c71 0x270a718c08509a5 0x320a719c9b90e76) (w 0x312c3884c8389ea 0x20f446084e89897 0x38de38a88329c6b 0x38e61ea8bab055d)) (q (w 0x12f271dc5fd0c45 0x38da71ec45b04ce 0x1fbc1e94e378fb6 0x390622b84b89c7f) (w 0x1c32605cc0b14ad 0x1c32721c77d054e 0xda46354e458de2 0x391e2fd863898d7))) (q (q (w 0x31e2724c12d11f9 0x1ea2725c3e70566 0x325c61a4e4d9bb2 0xb52727c2cf0f42) (w 0xcac68b4e5180b2 0x5540ac884c9ca7 0x395646c8571196a 0x236272bc3370975)) (q (w 0x135c30d4885910a 0x396e2fd861a9cb3 0x12f44188361088d 0x2df65be8255091e) (w 0x20c44178c6b16f1 0x13cc30d4e5d961e 0xd7416a4e5f8c96 0x398e2f287be9cc3)))) (q (q (q (w 0x319a5cec45d1739 0x137430a4e65827e 0x392609f8e489ccf 0x1b9a734c5d30dbd) (w 0x39b63228e6b8bca 0x198e32f86630c21 0x17ac2a080711255 0x150626384c90b92)) (q (w 0x2c0a737c3fd1599 0x39c626184bd083a 0x187a739c6f10fc5 0x342273ac61b006e) (w 0xebc6c24e778cfa 0x6226c2c3cf07a6 0x12346cd4e79822a 0x39f63268a829cf7))) (q (q (w 0x1b7a73fc11d0c25 0x39fa740c5e50c8a 0x1bf273fc4c70996 0x17ac3724e838e6a) (w 0x3a1e2f289f49d0b 0x1ca2744c2ab07ad 0x1c02745c79f0a3e 0x1e4c4154e8d8e86)) (q (w 0x3a4641c89de9d1f 0x1312749c7991061 0x30f274ac0170022 0x39c41e74c3d8fca) (w 0x3a6609083c29d2f 0x370a616c7ed1859 0x20d45084e9b8516 0x132c2648bdc9d3b))))))) (q (q (q (q (q (q (w 0x131c1458e8c9d3f 0xcf41564e8d899a 0x3a8e22d88249d43 0x2baa752c39b1679) (w 0x96c0d34ea78736 0x3aae04d81a89d53 0x28044b5867f1bf9 0x3ab64fc827504ce)) (q (w 0x208a757c79f0e61 0xf3a758c7e508b6 0x1882759c2a107fa 0x31dc5044eb589e6) (w 0x3ae620e882e9d6f 0x20826f3c76b1bcd 0x1f943fd8ebb88b2 0x15047434ebd8f0e))) (q (q (w 0x3a1e3fd8b288a83 0x69275fc7990021 0xa609981fb0052 0x18ba760c275034d) (w 0x68a761c4cb0992 0x188212cc259012a 0x187a762c61f0b3a 0x14a431a4da79b4e)) (q (w 0x3b263c7871a9d8f 0x1b9220fc41f1d71 0x9843734eb984de 0x18d402d86369d97) (w 0x3b3e295863a9d9b 0xc02768c0710319 0x3ad2769c0830806 0x1f9c6754eb58fd6)))) (q (q (q (w 0x3932675c5fb0c82 0x17542b04e4d8fd2 0x3b5e3f28e189dab 0x3b3276cc7d91045) (w 0x9d43714edb8fb2 0x3b7e34e86e29dbb 0x3aca770c6990dc5 0x17943724ee388a6)) (q (w 0x9d441b89de9dcb 0x3ba6037818e9dcf 0x187270cc7fb1c31 0x412775c13d09e6) (w 0x59409483af0c06 0x3bbe2ff861e9ddb 0x372a74ac0151d29 0x1e4c3db4dcb8ef2))) (q (q (w 0x3bce24184c09de3 0x1eea74aca0d1d29 0x5b47674ef586be 0x282e0488a0a9d9f) (w 0x692560c16d1581 0x17fc75a4ef7820e 0x3bee03081a49df3 0x3bf613486a30dc5)) (q (w 0x20c277fc8010ce1 0x147c2ab4f018b7e 0x3c1613a86e69e07 0xf02783c6011d99) (w 0x4d40d34f098866 0x3c363fd8c3c9e17 0x30f2787c0ab01cd 0x1ef2788c7fb08c2))))) (q (q (q (q (w 0x13cc2ab4f138baa 0x3c5628e85d50eaa 0x1d7278bc79d0f71 0x14d431a4f1985ae) (w 0x99c09a81f49e37 0x3bae3278eea9e3b 0x3a0e26684c71d05 0x2bbe09e864315dd)) (q (w 0x18da72dc4f31cb5 0xacc1714f1f8c02 0x3c8e30186369e43 0x1c2a792c3f91d21) (w 0x1f943d44f278fba 0x277c50883f90912 0x3ca65068839106a 0x1f743888ea10e15))) (q (q (w 0x17942b04ea18fa6 0xe6c1d88c229e57 0x12242608e1b1b2a 0x4ac77c4f2d941a) (w 0x5ac04281aa9e5f 0x38a60b58e289e63 0x332a799c16f1531 0xfe47964f3587f2)) (q (w 0x1e6474a4f2d84ea 0x207c34f868f1056 0x28443f287fb0ef2 0x280479689df106e) (w 0x1f9470c4f299e52 0x3cde1aa87909c33 0x3ade15982c91d6d 0x2a8641a88391541)))) (q (q (q (w 0x54c1598aa51309 0x18ac3178c770d7a 0x2a8439a84cb0992 0x3c947948a051543) (w 0x3cee24483ec9e73 0x41c0d38ead1d21 0x5bc26384cb0c26 0x277a748c9f91e4a)) (q (w 0x277a756c8390912 0x20d441c8a110f52 0x283475683e90faa 0x3ce44fe8f2502de) (w 0x179404d85609d5b 0x1d043a189f5136a 0x3ab45008f29140a 0x3cb679689de9e4b))) (q (q (w 0x26c79cce8d1369 0x3cb279ecf29140a 0x3cb67568a01106e 0x3a5434f878b103d) (w 0x33545a58b0f0b82 0x18043e987d9141a 0x3ab45008f2d1422 0x3c963998f248f17)) (q (w 0x18dc0b7878b0c75 0x150c4fa478b82de 0x131c26480611e7a 0xfec79c4f3d9e4a) (w 0x3ca450281ab1e73 0x1f9c30d4f3d9e7a 0x32ac4fc4f3f8d36 0x3cf4134896b1e7e)))))) (q (q (q (q (q (w 0x3ab450084c70996 0x299279ecf2d1422 0x32ac4b586a31c56 0x133426384cb141a) (w 0x33043bf8e949e83 0x27e434d86250bfa 0x3ca45028f3d1e82 0x3cb45088ead1402)) (q (w 0x1e2c4fe8e9f1e4a 0x25ac13486e48f17 0x381433981210b92 0x131c2658dfd0c26) (w 0x27d43a0864d13f2 0x3ab4500878b0ca2 0x28423c5cf29140a 0x272c5068f2d1af6))) (q (q (w 0xb241f5478b8f16 0x4f43f783d49bfb 0xbc01b81a89d2b 0x13c0288b1e9d5b) (w 0x3ade2648eb6963f 0x3282792c3a10785 0x3cf640f8781161e 0x20e450087fb0d36)) (q (w 0x3cb450887e7141a 0xc7472b8abe9e83 0xfb41d88367191e 0xfe42448bc107d2) (w 0x1f9c5068f4113be 0x27f2506cf2d1422 0x283472bc16f1d3e 0xeac3f683d4941b)))) (q (q (q (w 0x3cb61be84aa9d3f 0x1fb4150812907a9 0x3d0e04d81aa9e83 0xe447314f458ca2) (w 0x19247484f478efa 0x2a844fe4e91941a 0x2a867948a051d22 0x141c2cb859d0dbd)) (q (w 0x194472bce571d5a 0x3ca45068aa11402 0x3ca472b4aa18f16 0x68a72bc78b141a) (w 0xbc26584c917ba 0x3ca45508505006e 0x2844773878b141a 0x2e5c1d583d50fd2))) (q (q (w 0x3ca45508505006e 0x191c4fe878b141a 0x9a40d14e919cae 0x3b0c655815312d6) (w 0x191c4fe8e911396 0x27e426384cb1cae 0x2a842828037005e 0x395e3c58a0d1e52)) (q (w 0xbe42e6839d1255 0x27d43a08eb71c0a 0x28145cb8e8d136a 0x3ca45508505005e) (w 0x395c500878b141a 0xf543f48e9c9257 0x280449589cb0756 0x14145cb80371cae))))) (q (q (q (q (w 0x28343c58f291542 0xfd479c89ca8f17 0xcec156478b8f16 0x1e2c7948a049257) (w 0x283624d83ee8f17 0x3a7a550c3f307a5 0x25aa5cbc3f30542 0x175c6f74e0588a6)) (q (w 0x12b43dc4def8ae6 0x2432256c779187a 0x28b400a8011002e 0x125624a8c32945b) (w 0x18ec31b852f1bd9 0x1a8405581f29867 0xa841d683d083e7 0x2b261c08ac89bdb))) (q (q (w 0x2d6c3cb83850f71 0xe141804e57904a 0x14429b4e8d858a 0x3a462ab85610b82) (w 0x186601b86190a0d 0x16562ca865f0ae1 0x25a274ec0390559 0xd5415d4ead88c2)) (q (w 0x284a75bc71b0e3e 0x8d44914ee78de2 0x91c5a44f298492 0x444091884c9693) (w 0x5400b89189e73 0x213a7a4c95d0022 0x2c827a5c5ff0262 0x527a6c68f0c02)))) (q (q (q (w 0x2f027a7c5d30bb6 0x105418e4f51961e 0x3d4e411881f0682 0xf0a7aac2231cf1) (w 0x1fac72d49f793ee 0x26c32781ac9cb7 0x3d6609c8baa9eaf 0x68c0d380970ca5)) (q (w 0xe9401386b69eb7 0x1ade30683c3078e 0x3d760b786470c75 0x2ae23a6c74d1dcd) (w 0xfe460c4ab98d32 0x3d7e2d6851a9dcf 0x3c2613d827f1e11 0xbe27b0c8d511f5))) (q (q (w 0x1d45de4f638666 0x3d9e2428e069ecb 0xa0413e850f0e3d 0x3dae0b786389ed3) (w 0x357e13d827d1abd 0x3db63f781451975 0x269a7b7cbab18e9 0x3dce3258f71906a)) (q (w 0x9ec7bac4dd0e01 0x4e465e4f778502 0xac17f4f7987e6 0x3f40be4f7b853e) (w 0x17a42b04f7d858e 0x30361678c0c9eff 0x30ba701c2cf1c05 0x9cc0724c2f84ea))))))))) (q (q (q (q (q (q (q (q (w 0x30bc4d34f818bd6 0x26b441b8835133a 0x20dc6bd89ae985f 0x34c44ce4f83935a) (w 0x2c7c0d54f839f06 0x3e163bf8abe963f 0xf527c3c47119a9 0x5c45f4f898fc2)) (q (w 0x1b9a45fc011002a 0x3e361398f8b8bd6 0x3ad25d8c2a71761 0x2f027c7c5fb0c82) (w 0x167c2804f918f26 0x383670688309f27 0x3d5e13a813d1ead 0x32127cac7931711))) (q (q (w 0x11146f64c858bfe 0x63a6f6c3fd0fda 0x19245604f97846e 0x1bfc3b884e69583) (w 0xa0413d80050e02 0x3e662448b32800b 0x3e6e39585c10a65 0x3e760b580830345)) (q (w 0x108c4ce83f9185d 0x266c13d8f090782 0x266a617c27f1f06 0x336a784cf831e12) (w 0x1d6c4cc84bb06de 0x3c244ce87330912 0x3e0c4cd83c10846 0x3ad27cfc27f04f6)))) (q (q (q (w 0x3e864d48f739ee6 0x17bc4d188c3000a 0xf1408382810f9a 0x266c4d0827b04fe) (w 0x17bc7b940059f06 0x1a9c34a88be9187 0x205467f4f73935a 0x41c14087cd1186)) (q (w 0x9ec13f83c50782 0x268c4d08f831336 0x284c2a78b3a9187 0x1d0c4d589990592) (w 0x1f443f589a90e6a 0x187a7d1c6230c3a 0x152c2aa8a130fa2 0x26ac4cc82c91676))) (q (q (w 0x13cc4d487350e86 0x1a747b8454b9f46 0x1f342f788c30a96 0x41c784899d0502) (w 0x9fc1e2811512c6 0x3e7c7c1899b04f6 0x30bc4a189a31342 0x1fac27986228a97)) (q (w 0x1e5462285328aab 0x1d341cd872b0602 0x26a44cc86f10592 0x1cec3a087471356) (w 0xbfa461c5390e66 0x9bc03081f51ce2 0x142426b86590a86 0x1fac3a686230c3e))))) (q (q (q (q (w 0x284a738c2c90a72 0xc043e88c451f36 0x1c0426b839b0c46 0x9ec4d68e711352) (w 0xb2446185390502 0x18843e8872a988b 0x26a438084d70f2a 0x1caa738c28104f6)) (q (w 0x39c4378874d0b82 0x311434e8f730cb2 0x26644d582c90ea2 0x14e44618d5f1ed2) (w 0x1f342f786270a96 0x41c784899d0502 0x4544b183c10846 0x9ec13f89a3078a))) (q (q (w 0x3e0c4cd8c2f1286 0x1d0c7d089a08a97 0x146b148c38e8e 0x336c6af830d060e) (w 0x41c46182e100de 0x266c3e685ef078a 0x268c13f82811f06 0xfdc4cc827b04fa)) (q (w 0x250c784899d0a96 0x9bc3744005985e 0xc1e2f2864b0d3a 0xf02186c7991e25) (w 0x266c13d827f1016 0xc0a002c0051f06 0xec41f3454b8536 0x30bc5dc89429017)))) (q (q (q (w 0x167c1899b000a 0x1fc44d78ed71351 0x3e0c5dc899a9187 0x1c2c3398bba985f) (w 0x1f943bc86f1103e 0x1d0c39e89a91356 0xfe459e4bbb8e66 0x1294090899d12c6)) (q (w 0x336c1e083c506de 0x144d7827b1776 0xa0413f87cd0fe2 0x250c2f88f831336) (w 0x2db45644bbb985e 0x2db64d68b3d04ce 0x30f43518b1b19fd 0x2db44ce8839134e))) (q (q (w 0x108c090896307f6 0x9ec13f83c1078a 0x3e0c4cd8005135e 0x2dac7528962988b) (w 0x336e2018f831336 0x2db6201845b16d9 0x2684567c651159d 0x184433988c30e82)) (q (w 0x9d45b689630242 0x3e0c4cd8cdb134e 0x19447954b6d935e 0x230c3a089a10136) (w 0x1844309867309ae 0x1de472b48c38e66 0x1cec3a089ab1352 0x9a43518acf1342)))))) (q (q (q (q (q (w 0x269c461812112c6 0x1ccc5b6899d1072 0x26b45dd8999188a 0x1f343f88005135e) (w 0x3e0c4cd828104fe 0x230e61789430be2 0x2f6a4ccc4231635 0x26c3294b6d8ca2)) (q (w 0x208a5ddc1a70346 0x48421189630d46 0x9ec13f83c50782 0x258a5edcf831336) (w 0x188a617c8230d52 0x1aa44114c458fb2 0x33fe3cd8c8e99b7 0x26b43fd84ad187a))) (q (q (w 0x357e04d81a4895b 0x193434d8ed91919 0x12243d44d638fce 0x26b441c899d07f2) (w 0x230c4d187e70f53 0x395e4a18005135e 0x258c2188edd1339 0x266c2118d63026e)) (q (w 0x358e34d864d1f06 0x18941a08b0f19a9 0x1a6c3f389ad1502 0x144d78e57134e) (w 0x87272bc8c31346 0x192c3744e71892e 0x108c6174ed98bca 0x1fec1e283c1022a)))) (q (q (q (w 0x1f9c13d827f1cae 0x144d788c31346 0x1b8a002cf831336 0x3bf44d348c384d2) (w 0xf1409089631072 0x1f9c4d1827b04fe 0x69a617cf831336 0x26940b78e5787f2)) (q (w 0x30bc4ce8267000a 0xf14083812112c6 0x3e0c4cd827b04fe 0x22fa617c7e71346) (w 0x1d047bb48bf935a 0x338e2118ce29dfb 0x3c26002816f1349 0x268c5ed87d90c6d))) (q (q (w 0xf0400289a51ac6 0x9fc7c1899b04f6 0x358e2388f9097b7 0x30bc3d48bdb134d) (w 0x20e4686899c8f53 0x3c243d449ad935a 0x12b477e89a88f53 0x191c4d38839133a)) (q (w 0x19244d086431346 0x12b600289a50f52 0x108c4d187e719b5 0x9ec13f83c11772) (w 0x3d425edcf831336 0x2092617c7810f26 0x1fec5ed4cdb8f02 0xf125edc4ad1286))))) (q (q (q (q (w 0x250c5ed8963022a 0x3e0c4cd827f095a 0xdbc59e44ad84f6 0x1f6461889aa967b) (w 0x108c4d48c3d0e92 0x9f40b783c11dfa 0x266c140827b04fe 0x268425687331f06)) (q (w 0x269432189a30c92 0x323213ec7a9000a 0x268c2fd87e70c7e 0x9fc1e28bb9020e) (w 0x266c00289a504f6 0x1f9c4d642819f06 0xa0421189a3134e 0x9ec13f83c11772))) (q (q (w 0x3e0c4cd827d1286 0xa0641b827d935e 0x3c1c41587930a69 0x22fc40084ad97ea) (w 0x39b43738c1f0bbe 0x269c13a86470f53 0xa044ce827d106a 0x269245fc005134a)) (q (w 0x268a3d4c0050f52 0x26943d4863f1772 0x266c45f8943000a 0x1613e8f711f06) (w 0x9bc4b1843b0781 0x3e0c4cd827b04fe 0xa044ce827d000a 0x252a002c27d1ee2)))) (q (q (q (w 0x133446d427b8f16 0x9fe26688d684fb 0x1bba140c4cd0b09 0x133446e4585899a) (w 0x18662ce86188ddf 0x396a3c5ce7f04f5 0x193c79747a98c82 0x235e3f78aee917f)) (q (w 0x32f246dc64b1405 0x1cd463b48dd87e6 0x252e39a8c709287 0x9ea4b1c7351afd) (w 0x1fb45ce499b9a52 0x26863f58e5e933b 0x372a2a0c54104f5 0x194450549a38fca))) (q (q (w 0x269e3a88e8c934b 0x7ca4d4c4531e39 0x190478a41f384da 0x16563af85949357) (w 0x3e724d6c4011e81 0x1a4c4b649af87f6 0x11ae3fd846a92db 0x3722501c7351a89)) (q (w 0x19147344a0b8fde 0x2e762bf8dee95df 0x33ca5dcc3f117a5 0x1fbc6fa4bdb8e8a) (w 0x31de3f48cd69863 0x373a646c2671dcd 0x9bc5f94cbd8fd2 0x52c007815097e7))))))) (q (q (q (q (q (q (w 0x5461d789ac8297 0x37124d6c5ff1415 0x1a0c69b4a0b8af2 0x16362c5858c99af) (w 0x291a679c4991c9d 0x2492686c73d0e86 0x15c2694ce490102 0x33b269bc6750cf6)) (q (w 0x374a089c0050226 0x30ec7194ced802e 0x2ff45a6894e9aff 0x371639a8e9a969b) (w 0x27345bf8ce3136d 0x1e7c4154dc98e82 0xa441e24dcb8f9e 0xae403282e09b9f))) (q (q (w 0x37be0028e349ba7 0x207c6fac6730c21 0x38d635189689c67 0x1512727c59f1049) (w 0x5543174e5b8b92 0x195a72fc50f0bf2 0x39a637186e50bca 0x140a73fc139133d)) (q (w 0x3a3676280390e0e 0xb4503808309a5 0x143c38d4ee78fc2 0x3622784c6ed1dfb) (w 0x1fec3f14d899496 0x1a3c34f8d889e27 0x1fec5258da91e7a 0x179432586de9497)))) (q (q (q (w 0x257c63e89969e2b 0x1f241e24f1d93ba 0x3cf60aa862c9e5f 0x3d0604182c705fd) (w 0x53e009800d029d 0x18ac0aa8515169d 0x1b125a7c00514be 0x3dc64558f6991e2)) (q (w 0x18f26f1c1451bc5 0x19dc3074f738c02 0x21346f78f778ae2 0x21940924f83800a) (w 0xa5a7cdc005107a 0x4e47174f9d8642 0x59409481a69c5f 0xffc1d58f6c9f3f))) (q (q (w 0x3e8e1b3882c9f43 0x2b247d2c36705f1 0x188a7d3c7691746 0x15d42c084cf0d66) (w 0x3eae28186229f53 0x20d452aca5517a5 0x65c22a83ff1f5b 0xb0c41a8bfe9f5f)) (q (w 0x20c0d184b705f2 0xa841ea87e11f52 0xffc09e87ef02a2 0x3ebc22984551f42) (w 0x1d9c2f687ba82a3 0xb0c5d185790afe 0x3e9c13884b705f2 0xebc7d480830346))))) (q (q (q (q (w 0x4f43f783d50fc2 0x11543278fa107fe 0x20b22bfc453088a 0x17fc77381a3095e) (w 0x160c28186b30c46 0x1fbc3b687690af2 0x115432783ff027a 0x1704298457988a6)) (q (w 0x20b41b5805f0e46 0x1f6426982c31da6 0x1e74298805e8e47 0xb0c418805f86d6) (w 0x1fbc3918fa9134e 0x114c22a86430c9e 0x3e842bc8ac91746 0x12bc0a8857f088a))) (q (q (w 0x4f47d783ff0346 0x15dc3368faa8a63 0x1c8e2ff8f4b038e 0x1fbc0d1825b0a62) (w 0x193c7d083ff027a 0x5447d78453088a 0x1c8e3f787228a63 0x4f43f78ee71f51)) (q (w 0x1db424087228edb 0x2b2429881a10106 0x3ebc0a8857f0af2 0x114422a844508a6) (w 0x193c7d083ff027a 0x1d9c41a8c3e82a3 0x5441ff83d30fb6 0xe6c57a87ef027a)))) (q (q (q (w 0x4f40a883cf0532 0x1bb451f415187fe 0x12ec52184828903 0xf3c1d682991592) (w 0xffc09e87ef07a6 0x34ba1d6c1511486 0x15e61d68531895e 0x3bca2bfc2c305f1)) (q (w 0x2b2422883ff0af2 0x54452183ad088a 0xc04769876c82a3 0x114c22a8fa107fe) (w 0xbcc0d643ad8542 0x26c4d642f3896e 0xbcc1508301075a 0xbce09e83ff02a2))) (q (q (w 0x20c564857f0639 0xebc6d38fa90b06 0x115422284530fc2 0x1fbc1e783d508a2) (w 0x5447d083ff027a 0x15e62698fa8875b 0x160c18e83671711 0x11142bc85ff1b4e)) (q (w 0xa847d087ef08aa 0x2cdc17682e70532 0xeb417581a900b2 0xbae0a883ff027a) (w 0x1fbc17583ab07a5 0x2cea175c3ff027a 0x188426785030106 0xf4c3f083af1d8a)))))) (q (q (q (q (q (w 0x3e841ff813d0fde 0xbac1d682a102a2 0xbdc29881ac85db 0xeb417582ed05e6) (w 0x5460a883ff027a 0x8fe491823f12c1 0x8fc11482331241 0x1cc43b48bf0847f)) (q (w 0x177c35086e485d7 0x121c1fb83ec85db 0xbde31f8f3e85e7 0x30d21d6c5d30dc9) (w 0x11ba298c3f70592 0xeac5504579823a 0x4c461689ac8aff 0x16402e863a8b07))) (q (q (w 0x134028863a8e47 0x1da62918bf48ecf 0x1db60ab86c10c59 0x209a3cec8d30a35) (w 0x1e1c40f48278746 0x1f443ee8622934f 0x55c116818c935b 0x2bd60028bea9543)) (q (w 0x2d424fdc00513f5 0x146574b51800a 0x20f6002883c97d7 0x2102005c0050015) (w 0x146684841800a 0x2136002884c97e3 0x2122421c0051085 0x144504849800a)))) (q (q (q (w 0x228e00288a29143 0x211a44ec0051139 0x1444c4847800a 0xc4e00283129133) (w 0x351a616c0051969 0x140b04c3f800a 0x2b5e0028ad682c3 0x35c2657c0051b61)) (q (w 0x140844cb5800a 0x33460028d208213 0x3952690c0051add 0x1435b4d2f800a) (w 0x27de00289f68d6f 0xc02002c0051e71 0x257a6a3c083058e 0x21244504d6f87f6))) (q (q (w 0x36c605c820e9ae3 0x3956519828b1379 0x3b4e51085cd1279 0x3a6c37f85910eed) (w 0x357274dc28b0dda 0x210c450887706b2 0x20f44284d5d9092 0xa5442488889dcf)) (q (w 0x227444882ba9de7 0x30fc3308f608577 0x5448d4f398f9a 0x290e52180170022) (w 0x301a7a5c84d0ae1 0x25746dd4c07888e 0x9ac25f495d9a72 0x180c0b986369a73))))) (q (q (q (q (w 0x3e863bc87be9ec3 0xf12727c59d1c9d 0x33fc5e04fa78516 0x2cb63ed8b2c99ff) (w 0x4747d4c11512e1 0xd0c1a081fa9f57 0x3ec61fa8c6e9f5f 0x3ece0b687670349)) (q (w 0xcde1a08337097d 0x38527dac2a90e1d 0x141404e1587fe 0x21b27dbc50f0a22) (w 0x55c0c4486d9082 0x2e661f98b989f73 0x3eee165852f0e59 0x23627dec0eb1f35))) (q (q (w 0x2d927dfc6bb0d72 0x2d961f68c950582 0x3f0609c83f518cd 0x313a7e1cb0f1065) (w 0x10c474c4c4f8b46 0x3f1e26c8f4a9f8b 0x322c307811f021e 0x3f26288850b0be2)) (q (w 0x140401780370359 0x187401585589f97 0xfcc7b64fcd89ea 0x3f3e41a8a429edb) (w 0x146a7e8c7490e55 0xfaa7e9c8d9119e 0x191c7e74fd582de 0x3f66115818c9faf)))) (q (q (q (w 0xfa27edc11d0315 0xf9a7eec3e71ca2 0x39461d58cfb1ca2 0x1e727abcf5702a1) (w 0x3a74385479d909a 0x17e43e64e9d8e1a 0x304e02c8c129fbf 0xeac3f483f507a9)) (q (w 0x3f8e34e86e49fc3 0x185217bc5fb05ed 0xeac1f34fe5877e 0xc9c19686fe9fcf) (w 0x3fae3ea83e69fd3 0x2d427f6c0970abd 0x3c6a7f7c3a3074a 0x19247f64f1b9d9a))) (q (q (w 0x3fc614482e49fdb 0x1da605c50f1815 0x126c4174ee79dce 0x3fd623888309fe7) (w 0x297c30881531ded 0x5bc1f64ef78be2 0x3fe603a82e49fef 0x22527fdcb5105bd)) (q (w 0xf1a7feceb71092 0x4746694fff8506 0x400e14583c0a003 0x184a802c0570a69) (w 0x1c42a2500789ba 0x402e159894aa013 0x38263808e090df9 0x13aa806c3a30781)))))))) (q (q (q (q (q (q (q (w 0x1374669500f9196 0x22241495011823a 0x137433b8db8a027 0x5861d28160a02b) (w 0xb9280bcb510e3d 0x62a80cc28706ee 0x1c0280dc155021a 0x250a80ec28d09ca)) (q (w 0x151a15cc2b90a2e 0x564426501f80ea 0xfcc52d502182aa 0x121c1fb84c0a047) (w 0x3a8e3518ea2a04b 0x15125e8c14117a1 0xd5c38e502780e6 0xe844f8502986a2))) (q (q (w 0x2b5a815c3c105be 0x1374553502d8692 0x1940ac818a954f 0x40c602582e2a05f) (w 0x3ef2819c51b0086 0x17c452f862b0092 0xa34172503584f6 0x12442105037803a)) (q (w 0xc7400b81b9100a 0x30c06288fd0896 0x20166eb83ab017a 0x18ba7dcc22d1f71) (w 0x145c31750398b66 0x36e281dd021109a 0x232c2b884e90cbe 0x1541b282d4a07b)))) (q (q (q (w 0x95c506849b043a 0x25e47438a50a07f 0x103c3335041947e 0x1bf43e68cb52087) (w 0x1bb45a787770fee 0x43408d903b1212 0x35cc3074cb58be2 0x32d45a84d7389c6)) (q (w 0x297c0c1901905c6 0x265a65ac10d0236 0x411641b897d207e 0x1a8c823ca0d12c1) (w 0x1b9417182b3208a 0x12ac110822d030a 0xe8444f840b080e 0x16e40c08be6830b))) (q (q (w 0x102446c84ab0a2a 0x1fe633287f9081a 0x29120c2c5e50309 0x1f340c290459af6) (w 0xedc29c8cb50ff2 0x21242f886ed1ae6 0x410415c811b1086 0x375c0868117106e)) (q (w 0xc4444d87cc830b 0x2c0c287f98eca 0x43408d83b70be2 0x20dc82082b90dda) (w 0x1fa45254185822e 0x1e42525ca3d149a 0xb6463889430b6a 0x24244878d1f1406))))) (q (q (q (q (w 0x118441250499a82 0x25ac50886730ede 0x4122684cd091d06 0x45c6848e83a076) (w 0x1bb46b9810d0236 0x1a8c6b6504b8be2 0x232c2748f769adb 0x41362308a809eef)) (q (w 0xacc7728a0d131d 0x12ac3c8822118e2 0x227c2058407061e 0x15ac33087cd0742) (w 0x2124476890f0d12 0x1bb433983b72076 0x1b1447788e49dcb 0x18bc33185b30d12))) (q (q (w 0x3ee4772815514be 0x1394308858f098e 0x1f32772c5f10c26 0xb6c638504f8cc2) (w 0x3b92828c7611a56 0x14546a54ee58572 0x1fe42b88d4b969e 0x6240aa90210016)) (q (w 0x20dc77282390cf2 0x131c1db86ed0572 0x184c27286110b1e 0x95c7344ee58be2) (w 0x3a12829c6730c12 0x1bc49c905584c2 0x414c4bc8239031e 0x415e1218078a0a7)))) (q (q (q (w 0x198c2d98d191405 0x406c52f862f05ba 0x163c2638e8302aa 0x17c430984e50c22) (w 0x1fe46a588d89a33 0x352e2f8800b1086 0x2fac40683a70f99 0x18bc16e85b31406)) (q (w 0x352c0aa901b14be 0x1bb415c8d190cee 0x1394308858f098e 0x20361b885f10c26) (w 0x2fae45688e90d11 0x19cc0bf862720a5 0x3ee44c985f10c22 0x39a268ccee5147e))) (q (q (w 0x24e451f899304c2 0x182468c837d101a 0x3ee41db817f0c4e 0x20362f886110ce6) (w 0x408433188ed0d11 0x163c263862f0c56 0x24e62f886110c26 0x15742ad85e50ca9)) (q (w 0x3a0e693893c9a33 0x3a0c1308d27132d 0x189c3048e839cd2 0x19547bf89349dcb) (w 0x8e40c7806f1dca 0x182468c85091272 0x19cc7dc817f0c4e 0x17c430984d70c22)))))) (q (q (q (q (q (w 0x15ac3444ee58e9e 0x24e4829d0331eff 0x408411c88d311da 0x3b94030818b031e) (w 0x1844309858f098e 0x137441b87170be2 0x3b962f8861309ca 0x414e46988ed20a5)) (q (w 0x5fc3138e832089 0x19cc7dc86091bae 0x20dc1be85f10c22 0x25ba406c80d1dca) (w 0x19cc0c782391612 0x1ba2741c5f10c22 0x3a0c5fe85eb04c2 0x19cc37a8837194e))) (q (q (w 0x5fc31386570c22 0x28647dc89890c12 0x20342f8861309ba 0x16cc47786c4901b) (w 0x239441b868891df 0x163c7dc88ef17fb 0x20e42f886130c22 0x62411c88ef8cc6)) (q (w 0x20340a98a5f0c5e 0x271a406c5f11072 0x203441b8dd71af6 0x28646b68ca6901b) (w 0x41c37a8185208e 0x61641b880d022e 0x126c4188ebf1225 0xbb46b6817102ea)))) (q (q (q (w 0x25f2741cdd7106e 0x20dc7418ebf9a26 0x25846b689969d07 0x61482288371d06) (w 0x31c411082830566 0x1ddc3c884ab1406 0x102c184830f080e 0x183c3e683a1113e)) (q (w 0x41c65a865f0cca 0x243c48488490e2e 0x19742b7856b2076 0x20dc6848d4b0eda) (w 0x46c15c810d022e 0xedc3768d73101a 0x387a0c2cdd70be2 0x20dc8254cb580ea))) (q (q (w 0x61665a880d030a 0x213431780652061 0x110c2554d09a042 0xb8c15f830f06a2) (w 0x110e0c081832032 0x387e31785b30a35 0x22c4447844314be 0x234c08b88431082)) (q (w 0x17c408d810d1a12 0x18bc2d990329d07 0x3a0a772c5f114be 0x234c7728159106e) (w 0x43408d85f11a12 0x26141598a0c9d07 0x54c0c1815705c6 0x297a772cec30756))))) (q (q (q (q (w 0x223c33b865f0886 0x210c42085711162 0x36845c585110a16 0x2f6c26e8b7f0b1a) (w 0x17c47728d091d06 0x43408d8117076e 0x25e46b68a508887 0x3b9624d88309163)) (q (w 0x40c64cb90198f26 0x2584822c49b1f21 0x22c645890311ada 0x263c5229045147d) (w 0x55c17082831162 0x41c52f88b18306 0x1d8c3fc5045822e 0x387c08388b0a097))) (q (q (w 0x234c44782bf208a 0x45c2f8884d1082 0xdc61b8810d0236 0x56403284a90319) (w 0xdc641b844306e2 0x142c42688e30ba1 0x13742c68b8b0a22 0x43408d837117b6)) (q (w 0x35621b8c44306fa 0x280450489f50a82 0x110c1b783711336 0x368432f810886e3) (w 0x13745bf85110b1a 0x16cc08d85f117b6 0x20340c283708213 0x405428d41859072)))) (q (q (q (w 0x21341b8c8d30ae2 0x26fc7438e168887 0x614406811712ca 0x368422141859072) (w 0x2f6c26e81090b1a 0x43408d85b30f3a 0xfb41b78f208a83 0xfc46a68cfd090e)) (q (w 0x31ea406c9f3132e 0x1bd458489691a9a 0x63c110880d1163 0x35341cf8cfc9337) (w 0x29ec4f9893d132e 0x19dc4cd806f1162 0x184433986750cf2 0x297c0ab8153030a))) (q (q (w 0x115475648b18be2 0x1f14821889e9337 0x28265e3896893eb 0xa0c5c5cd671419) (w 0x31ee4c18d0f0756 0x54c3f4899b1a9e 0x20326acc10714be 0x27cc4cb897d04aa)) (q (w 0x1fcc4fa87cc901b 0x356440686771b43 0x352c45881170306 0x1bb480e8d731092) (w 0x54c0c283b70be2 0x297c0ab815902aa 0x1fa45468d3c9163 0x102e205889e951b))))))) (q (q (q (q (q (q (w 0x2a3267dc48719f5 0x18443398157030a 0x1b926acc5f114be 0xb3c0658e1f8bce) (w 0x126c506821d05a6 0xeac33e89e904ae 0x25a44c189f313da 0x3ab633986f516de)) (q (w 0x6f42f38f4f0e29 0x2bcc10c86e51062 0x265a38acdd704c6 0x3ab2790c9f319f6) (w 0x35647908c8b178e 0x1374272879d0b56 0x18ac0c286110c26 0x5640aa81530be2))) (q (q (w 0x35664588a5f02ae 0xb841728349057d 0x1fa44cd8d0e9d5b 0x45c08381852087) (w 0x21044478ead0506 0x35640c181550236 0x411652f81591162 0x7ec5d380ab19dd)) (q (w 0x1a443508ceea0b3 0x19cc36a89e920b7 0x112c68787d320b2 0xeac6738a0d059e) (w 0x28244c189ed1252 0x16dc0698bc71bae 0x110c05285ab0b5a 0xa1c8228f2119ae)))) (q (q (q (w 0x21648258ead0506 0x210441e800b111e 0x45c08d81810306 0x55c4588d59020e) (w 0x18ac0a9815502b2 0x6141db85f114be 0x24a474289e88887 0x358401a81489163)) (q (w 0x22c434481cd1a9e 0x5263398609100e 0x300c4948e1f13d1 0x8842f886110ce6) (w 0x339e02c8c349163 0xe841f88bc702fa 0x9340fe81ff01e6 0x1b3407485f10c4e))) (q (q (w 0x24f470f8a4483ff 0x22c40ff8be91442 0x22a443f88e50292 0x88436690510ae2) (w 0x18bc0c4806f0b66 0x352c07481552036 0x5fc30886630ce6 0x110c0c286f5076e)) (q (w 0x35cc80e8cb50572 0x34f20a4c5f10dda 0x7fe3f4899b1a46 0x24443cc82ed0021) (w 0x126c0b881751062 0x25a44c18257207e 0x22c66eb865d13d2 0x31c265ac3f11869))))) (q (q (q (q (w 0x32d665a82b30f22 0x22c2687c06f05c9 0xe8444f830f196a 0x1db4332890b0f9a) (w 0x2104424856b0d72 0x52408b810d1a96 0x1bb415c901d1ae6 0x6141db85f10e2e)) (q (w 0x16cc45441498886 0x198c344893911ca 0x17c430886130b1e 0x6248108d36996b) (w 0x17c430886cd0d76 0x2134032818a9a97 0x1b0c69e4d59a042 0x18bc004851a9e43))) (q (q (w 0x22ac8108d59119a 0x27bc790901b8ae2 0x1844309858f0cc6 0xa0c6b04f218be2) (w 0x1b0c5464d619a56 0x3c846b0901b208b 0x18442c786730cc6 0x17c430984e509ba)) (q (w 0x4fc0468d069ac3 0x6ec488831d014e 0x1541b28bd90372 0x95c10e821907de) (w 0x18bc4c181530936 0x16ac2d986c312d2 0x406c1d58c8b13d2 0x27bc60189f31a96)))) (q (q (q (w 0x184c2c784d70cc6 0x341e6eb85f10c22 0x17c42d98d510c5d 0x23d41698c349aa3) (w 0x114c1e7813f025a 0xeac1f88c8b12f6 0x34ac5298a4f0506 0x3c846a8901a9e43)) (q (w 0x13742728d611a0e 0x184430986630b1e 0xb82683c6f50be2 0x1943178d518096) (w 0x60c7564d6182b2 0x1504420862f111e 0x43408d85f11ac2 0x101c1d4843e9e43))) (q (q (w 0x1bec37c881b0f9a 0xea632f86650c1e 0x1f4439883dd1059 0xeac1e783d70f9e) (w 0x171c063844b087f 0x1a843488cef0f3e 0x8ac49485e70dca 0x25a414181070d8a)) (q (w 0x18bc28489e9022e 0xb740c682210be2 0x18bc28889e31bae 0x4084684884d11e6) (w 0x27bc08d8571115a 0xa1c1d48cd713da 0x341c08b810d1e42 0x2442063c5f1076e)))))) (q (q (q (q (q (w 0x6e417185e719ea 0x86415982d317b2 0x95c24d83ef043a 0x260c0a9818313c6) (w 0x16bc361862f1b06 0x27a406385ab0b66 0x341c08b89690be2 0x27cc6ce89ed0756)) (q (w 0xa0c08b81072086 0x5240c28d071e42 0x114472e40c78886 0x375c1d583f1079e) (w 0x341c79081070506 0x6142218149018e 0xa0c70283ce818f 0x184c3808107022e))) (q (q (w 0x131c26689df07e2 0x31e0c285f1018e 0x26ca0a4c45518ed 0x31e06381851a62) (w 0x61613786a31cd1 0xea614b8309113d 0x22243308ead0f9a 0x1d42858d2f111e)) (q (w 0x37bc42088490502 0x13240ac81552042 0x1cb2221c58f0c56 0x278c170874b0566) (w 0x110c26f801f004e 0x18ac28489ed0de2 0x13364f789eb0be2 0x2e2a67ac7551f41)))) (q (q (q (w 0x143c6f7801f004e 0xedc4c183ab099a 0x55c0ac815502a6 0x163c31584c914be) (w 0x13362f886110c26 0x9c6a184a905c9 0x143c6f78b8b803e 0x412c2214d078992)) (q (w 0x13240ac81550016 0xeac50644438c56 0x341a790c9971c0b 0x2e2c2214d078b1e) (w 0x184430984cd1a0e 0x5542f8862b076e 0x31ea266ca5f02b2 0x1fb452f81531336))) (q (q (w 0x40fc4f44b8b93d6 0x1a0c30785890daa 0x1c5c28785151f06 0x31ee2f8862b0992) (w 0xa5c1718305057d 0x27ca683cead1f3a 0x25a45c583ab18f6 0x412c52f81531306)) (q (w 0x21244448d070016 0x18ac2648841111e 0x12aa5c5c3b70be2 0xc24182832708fa) (w 0x263a23ecf9d052e 0x11845478a0d0d46 0x3c82230c3ab208e 0xb841598461106e))))) (q (q (q (q (w 0x22245c5883908fa 0x60c42088491172 0x41c08b811b0302 0x54c06383b7099a) (w 0x297c0ab815902aa 0x11862f8862b0992 0x133622a83f10985 0x17c430886731521)) (q (w 0x110c2878dee951f 0x18ac264815902aa 0x33e450444438b1e 0xfc464e4b8b893e) (w 0x225c7564c7b932e 0x31ec6458b8a993b 0xb9411082b306de 0x7c0138d4305c2))) (q (q (w 0x18443098a8f0886 0x297c0ab8153076e 0x127c0ff4a8f8be2 0x33e61f883ce83ff) (w 0x341425f4f218506 0xd241b780bb01a6 0x114c79082e105ca 0x16242c98a090912)) (q (w 0x20347c186830c1e 0x341c287851503fe 0x217c44788892096 0x60c42088490016) (w 0x41c08b811b0302 0x1324230849f151e 0x54c0aa815902ae 0xedc2f88a5f0c56)))) (q (q (q (w 0x16bc2b840bb818e 0x2c6f7904b1b06 0x18a40aa84c72042 0x25a41d5903e83ff) (w 0x260a230c98313d2 0x54c254885f9c0a 0xb841598d4302ae 0x7fc00f802705ca)) (q (w 0x198c81786110b1e 0x184c1db80c70176 0x8845c54a8f8be2 0x31ea682c2e506de) (w 0x2a3c6828be9099a 0xb9411082b306de 0x7c0138d4305c2 0xedc0a9815703fe))) (q (q (w 0x40bc05d8663018e 0x17c430886130b1e 0x290470f893a899b 0x8843668b55143e) (w 0x16cc03a806b00de 0x1334317818b0312 0x198c33984c70b1e 0x31c2f886110c26)) (q (w 0x20dc42f44cd8176 0x1a242dc87210566 0x54c08b8fbf207a 0x2394421884d02ae) (w 0x17c4005904b107a 0x223c42488891a0e 0x56408d810d1082 0x18342a1865f076e)))))))))) (q (q (q (q (q (w 0x1b1242fc6290306 0x197c42f85630cf6 0x210447881570176 0x564266811b021a) (w 0xdf42e8485f818e 0x360c230847d05ca 0x7fc7df8def0ad6 0x210c314815702a6)) (q (w 0x2c82588e11172 0x21244448d070e2e 0xedc0ac8841111e 0x23c40ab86c488c3) (w 0x337a23ec1591082 0x158c2b2847d1072 0x17c442f860f08c2 0x46c08b80bb018e))) (q (q (w 0x60c0c08157021a 0x9bc4c74461899a 0x3c84172447d84aa 0x114c23e8b8b06de) (w 0x54c7df849f1412 0x158c362485f82ae 0x203249dc5651173 0x217c49d88351a9e)) (q (w 0x23c48258461093e 0x17c4420800b1086 0x45c08380bb076e 0x5640a9810d0236) (w 0x1186266818302ae 0x1c5c44188931a0d 0x1b1481f88f111e6 0x15b42b483b71402)))) (q (q (q (w 0x28422b4c3ab130a 0x25ac2b48e771e22 0x55c0c18461140a 0x2ec063815302b2) (w 0x1186266811b022e 0x34244268f9d1ac1 0xa5c6b045699116 0xc2c82588870016)) (q (w 0x16cc32f86c48617 0x15a447b80bb0c5e 0x46c08684611d86 0x17c41db80c7099a) (w 0x203641b89ee8adb 0x15b605d86cb0ad9 0x25a44f987ed2099 0x9b4734485f93d6))) (q (q (w 0x38644be8a45127a 0x23ec3e6493b9496 0x2a84037893a91f7 0xc2c2b8868310be) (w 0x45c0bf86270c12 0x46c0868ec30ad2 0x1af433985f1076e 0x18bc2d9865f0ada)) (q (w 0x31c26684610176 0x2224683456d8be2 0x217e4208849111e 0x40f403a850f0a22) (w 0x16cc18586c50aca 0x3b0c2b488f70c5e 0x2ec2f8811b021a 0xedc06384cd08c2))))) (w 0x617 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,544758906216522944908151144581),(47,4848065412375731341483195644313735),(93,448185072943077627469840588825),(99,54710091912000628987699225),(132,1382787776556968236300184303709134478041620501),(137,14942159953224739758086),(164,76472970796820940098805928),(165,954862087519273109),(167,954862087519248519),(168,8265100717857529208985),(176,212945635988693620552458354692),(194,76472860089345346041520280),(223,1126020867819806867),(240,837758051981418645),(249,8301958157414907936913),(255,77831174629237149771062520008675963024849142756196356),(287,711654512695975969),(300,55616823417926319323906193),(303,869299194304913553),(317,548888),(318,222108194734179),(319,218259904036963),(320,224307217989731),(329,10773132750418941878276),(330,10773348923201055662084),(331,10773348927599370608644),(348,463926292795170823),(349,32038674249289998237229062),(350,1324114368224616454),(351,1324114368627269638),(373,8523413684433733386406),(374,123708816752797),(377,869287647956426902),(379,1139534415213011140),(387,1013427027637182621),(389,3671532117549765711209228941901849),(390,127557242003632),(393,1806001728584532012),(396,8781695134059420057773),(411,1067459227310989472),(440,555361594152593699966346006912925086269446),(451,1053948428160475281),(457,144131132672245765),(468,1000343807017002160010809196548),(470,1013430876330598560),(487,846777897163456660),(492,828761848849604741),(517,1819488887564034066),(525,9003029036947452944562),(527,1532059),(543,71939609554648582168281236),(545,1159774878890676208737496172833007182995972100),(547,1053948428361777309),(549,1053946228801650845),(560,448185072943046101169984446487),(564,1135012671898681500),(565,9261130317297867784340),(567,3984965149811403989012),(572,174826644299806),(573,1098984424568430756),(574,869283249305419806),(576,1035951066376331360),(577,128655814025388),(586,9224218816401206665373),(598,9224358443934855839944),(610,80273342496835),(614,448185072943046101169984446484),(615,108311694327940),(616,109411205955716),(617,116008275722372),(618,124804368744580),(627,11953868503918762827780),(628,11953940561512800755716),(629,11953940565911115702276),(640,954875284611965060),(641,1026932878649892996),(642,1026937276696404100),(643,1026937276964839556),(652,12027664488512367419398),(653,12027736546106405347334),(664,127006546477225),(665,963883583378350214),(666,1035941177416278150),(667,1035945575865442438),(672,1159777602312726637377119340176283370891943942),(677,70124486732196270763475077),(682,8449599694789079015572),(692,556719234275056916849845812340064046432260),(694,3894670828974063794521742460133401),(696,15053020595190753755202),(698,112709740839044),(700,32644834507272614469509145),(701,113809252466820),(703,1098981675319500948),(704,120406322233476),(705,65289853472986468395065491),(706,213861857525859),(710,468429892288651341),(714,15053034108739421585474),(728,468430992672694351),(741,3837359659931050491912),(771,981902380739747986),(780,125359158239381),(782,990910679573102740),(786,139104060408021),(817,52232909922324),(837,8412530502476195242009),(856,1135030266232471708),(859,15453999626671632325746908029262159878),(887,216060880781411),(889,15436906723),(903,1062977070777794724),(906,557139516014960345132813230230),(913,118761685573767),(915,131404995559591),(934,127008962560169),(947,118761685328007),(948,1040451924943102153),(949,8560262142083443769477),(950,409875400349704217),(954,1639370194458083372),(955,1639378441399271468),(965,5704802357),(966,1135037413527748780),(968,201218077605934),(974,252563344724350999821138575364),(978,72241914774010535626440844),(980,1031445275377049801),(1020,14757877198009343049746),(1026,33898985434555769976760203785593192488),(1029,104466155503782),(1030,12885925995),(1038,1130533811484336284),(1042,139104060407996),(1043,382838957635182617),(1054,1751936540138848260),(1055,76168082578372321199407124),(1056,1769950938648330244),(1057,1787965337157812228),(1058,869298094524981415),(1059,1751958533056086060),(1060,1823994134176776196),(1061,3318039),(1062,1842008532686258180),(1063,7748447747163028619411),(1066,3252489),(1067,3350793),(1070,3285261),(1071,17282032998591435869878471911140278276),(1073,3350799),(1075,3252501),(1077,3318037),(1078,19948382936384840604368900),(1079,3252503),(1081,833250047998459944),(1082,3350807),(1084,3350811),(1087,3350817),(1089,3219749),(1090,10810269458237556883522),(1091,3285285),(1093,3350821),(1094,3186983),(1096,3252519),(1097,3285287),(1099,3350823),(1100,1769972931565568044),(1101,1801471740275482642),(1102,1783483730447679532),(1103,1819486138784964626),(1104,1819512527466643500),(1105,1842030525603495980),(1108,14352044320389790793794),(1109,14499618272979467206722),(1110,14794766178158820032578),(1112,4665429631618367294788790045098012),(1115,3350845),(1116,12913153249393756446750),(1118,3350847),(1119,1031441426146336915),(1121,1013430876934217881),(1122,3252549),(1123,3285317),(1124,3318085),(1127,3252551),(1128,3285319),(1130,14942340130748496445506),(1131,990910129817165977),(1132,14610298737421724516418),(1133,1031448024021803144),(1134,1139510222869659781),(1135,8634116662475946819734),(1139,3219805),(1141,3318109),(1143,235234904737065154255557697556),(1146,80273342496875),(1148,1837536825943212090),(1149,122106083015010073623085106),(1150,756685010740740136),(1151,1026900988382969956),(1152,900800198816596040),(1158,954843394345042004),(1160,864771401797632064),(1161,1134987379439861884),(1162,963850593599782998),(1163,1035908187637710950),(1164,684627416702812184),(1165,1008886589873487968),(1173,810740302977540228),(1174,657604719426961424),(1180,2515256501637622763960323721560068),(1185,56631627399206),(1189,60480052568102),(1190,810728206269186100),(1198,1139516820744765464),(1201,56631627014151),(1206,1139531116745236680),(1219,711649014467035166),(1228,139102985756733),(1229,1139514621720789020),(1230,1031425481885720733),(1231,864775251229179968),(1232,8449622216635707965641),(1233,139103590383803),(1234,1031448023216103557),(1235,9335178535359664062637),(1236,8117436686676624883865),(1237,1031442526463713481),(1238,1022438075987951764),(1239,761196308224704647),(1243,3984965149812410720297),(1254,3837377668281373466665),(1264,1134992872366907445),(1272,104465551245351),(1274,1000283964893958988116212998162),(1275,2150098844208105591415719610859524),(1277,2150098844208105591415721020260358),(1279,8449581680390435315848),(1281,59380540940324),(1283,604183654732200676539210301577),(1284,815237304527880220),(1285,127007351972033),(1286,97867676246166),(1287,108312164229252),(1289,1044962122311188649),(1302,981901280825409620),(1308,981902380337037398),(1313,1008926177124515936),(1317,1026920229165105248),(1322,9298028309044914290812),(1323,463922444504809545),(1324,463924093772251215),(1325,104465954152598),(1326,6936804533563372576901),(1327,51682885672982),(1328,6383316631413488566420),(1329,9002880402216092672153),(1330,9335115479466718240918),(1331,1053969318747119752),(1332,1949907),(1333,626466878999079603339101806748),(1334,51682885394454),(1335,56826191963905616159858828),(1336,1013428127551529110),(1337,7969952822025367494789),(1338,270245118056046617),(1339,1067452076055625780),(1340,1067469668241670228),(1341,9297884160865784561694),(1342,833265447134036008),(1343,495453140528439366),(1344,139104597278908),(1345,8117540287063797440665),(1346,8117432151737090342976),(1347,869283249036984350),(1348,123709823844553),(1349,8006643616846426308648),(1350,1139531664151019550),(1352,139102986444981),(1353,139102986346669),(1354,128658364006559),(1355,977365238222061640),(1356,118761685950614),(1357,977365238222078024),(1358,16778797215),(1359,16779108542),(1360,391848903789715464),(1361,869281597823434782),(1362,101166211129494),(1363,3837377677628765970468),(1364,101167016435862),(1365,8597047484457519939624),(1366,9335151507164830122180),(1367,8006751703236677795904),(1368,73753182891143743537709225),(1369,101715093749800),(1370,101709120864280),(1371,833265441161150488),(1372,73752777004220180550230217),(1373,8006751703237483102272),(1374,8006598580850152505374),(1375,139104597409980),(1376,118210990121095),(1377,1026943867390058592),(1378,75867068878839691840135316),(1379,689132662241525788),(1380,1053948428160475305),(1381,8117540287063462060180),(1382,869298094524932256),(1383,1013430875927609497),(1384,8006589573650897764380),(1385,139103590645948),(1386,139104663273524),(1387,262470492037476332793191841836),(1388,131407344517292),(1389,16040542380),(1390,9002970478057333629075),(1391,869299194305118377),(1392,968384434159108228),(1393,6936804533563641110676),(1394,129757942775983),(1395,1139538264442929327),(1396,1139548159443738805),(1397,869295894964723865),(1398,544742282195181600853513895964),(1399,1013430876867518665),(1400,855785095612776583),(1401,1013416029701980302),(1402,2150128559605231334346751075393563),(1403,1071984270032773325),(1404,1139548159443640477),(1405,76473561155696537263022254),(1406,9335025395928627650708),(1407,101715093651496),(1408,833251703238492188),(1409,1053947328648847525),(1410,101715094102056),(1411,139101979771037),(1412,139102986346653),(1413,1139511872942481556),(1414,855785096015585430),(1415,15705039020),(1416,6641553030194527731764),(1417,7895931627206777421888),(1418,8560158546095726952584),(1419,725165861937872960),(1420,725165861937872926),(1421,139102986403949),(1422,1139541563179573456),(1423,65289927187891973176606855),(1424,1139531666702352538),(1425,1139534415280079053),(1426,46733808001044),(1427,1013428677374107801),(1428,1139548159779184797),(1429,1071984268623323333),(1430,139104060407987),(1431,8560118007651766665352),(1432,8560158544446727987336),(1433,869299194036560032),(1434,1139538263033618601),(1435,7969862734086948462728),(1436,8560158546095726968968),(1437,7416460413525734768776),(1438,9334921797190722723889),(1439,7969952819276588228756),(1440,65289410679057909577621637),(1441,8560320698775009566884),(1442,9003029041897000100018),(1443,45633759518740),(1444,711652310518341665),(1445,2072814),(1446,900803498021822473),(1447,1182079707477549035912689670677829907248103428),(1448,2150190453584585897409895756611588),(1449,1139539361270243502),(1450,2150183033198643116711202311913476),(1451,1139531116677685405),(1452,9002839869819446263869),(1453,1139539361270186141),(1454,3984965149814021595204),(1455,73753108901480723637256340),(1456,1126034062429536443),(1457,3837377660034230853670),(1458,8633932011591884415126),(1459,9335151503865624019122),(1460,414377900465627165),(1461,436895898602479645),(1462,68009493773195773224362132),(1463,8412616123095850721344),(1464,869299193499615293),(1465,76471494895158853034983492),(1466,130857454665901),(1467,76171108339870595209101516),(1468,16845750444),(1469,391830761847857160),(1470,1053948428026110109),(1471,454914145604223049),(1472,810733700538114069),(1473,8412616103304641421340),(1474,414377898519330836),(1475,869298093920936096),(1476,76171108339870595208839340),(1478,7010605009111549714582),(1479,184665178586136593),(1480,8412616116498780954676),(1481,83015275585556),(1482,9335178535360200933549),(1483,125906229469332),(1484,1098981675319500964),(1485,8634116660276118233255),(1486,1135034664748851407),(1487,1099002567986733203),(1488,3837251568591855493145),(1489,1053948428361834670),(1490,7084401004151520624668),(1491,990912328638914717),(1492,7379400237759766667285),(1493,9002839869819446468756),(1494,382835108740366361),(1495,756683907134595081),(1496,9335097462319832539309),(1497,864776896871931929),(1498,436895898602676292),(1499,16443621569),(1500,128655813943456),(1501,4543789653634645920312620712378516),(1502,436896994691325960),(1503,1126004373065261210),(1504,16980492478),(1505,328780366661976069),(1506,8560320698775009263749),(1507,12953493654),(1508,16779165855),(1509,238708374114467845),(1510,62870636653085369849487502),(1511,104465953898547),(1512,8449599696438547423365),(1513,1053948428026290336),(1514,81919790981202),(1515,53199193175658590463164552),(1516,113260906021007),(1517,3726625152843020312601),(1518,83018967040070),(1519,5111771392894879038909064716451988),(1520,130857454641328),(1521,113260906135695),(1522,3837251556495415623705),(1523,4058752127208035762198),(1524,562996688168656916),(1525,2515281263158786803703400460992540),(1526,8302007721203018006664),(1527,963857191877664901),(1528,262468981064678267941168398340),(1529,8634089642527449915542),(1530,120411020517574),(1531,118761685827731),(1532,70729281750956954652770452),(1533,2048193),(1534,117269346696365430649921564),(1535,869298644079460476),(1536,7822131103828367581207),(1537,68916151280401209981665300),(1538,58035228545009892223819799),(1539,70730462351584870983385245),(1540,109413756452999),(1541,3837386689776091471910),(1542,1071984270167023791),(1543,752161617890566242),(1544,995397782700515474),(1545,7969822193993922060423),(1546,604180027954741832651149353093),(1547,8633945522391034888349),(1548,1053948428026118301),(1549,8302025743848334500000),(1550,68915412937760300121620500),(1551,123709555335328),(1552,1013430327178428573),(1553,69520245219349387025907865),(1554,9224421502574499659954),(1555,7969822190145161576581),(1556,869295895099072672),(1557,8781442908838572581009),(1558,119989355976491107170304004),(1559,139104127631591),(1560,70730019589193056174588061),(1561,1040450275608019076),(1562,106115221569702),(1563,123709488275606),(1564,846777897163235461),(1565,126457259827241),(1566,139105000005820),(1567,262473817100029646078455365636),(1568,68010010282024888819695752),(1569,463918595878494230),(1570,9261364524271848161428),(1571,7969952822025031950489),(1572,15973769406),(1573,604184865318294815096062640276),(1574,968391031027835033),(1575,1067476821242126496),(1576,1071982620496699568),(1577,127008962560166),(1578,73752924623199418436657316),(1579,3837283095438514528273),(1580,9261364533069014925476),(1581,1040432680938946695),(1582,9335115476717939490980),(1583,4058752127208035786790),(1584,7010550965916021211281),(1585,9224227821950992711814),(1586,9298023808193663434908),(1587,8449437547608159715461),(1588,16778772591),(1589,131403989008559),(1590,139100570402991),(1591,101167217893526),(1592,495453140528439334),(1593,869295894897623190),(1594,1053943480022565014),(1595,76472970796818191319736488),(1596,463926292795432998),(1598,12148007065),(1599,1139539361270268085),(1600,130854635815084),(1601,7859218307238809895077),(1602,65289853477490068022427795),(1603,8523409190730717511816),(1604,6494006103054195196039),(1605,562997787881611284),(1606,128655813746841),(1607,1139539361538744494),(1608,562996688168853533),(1609,1135011022027219100),(1610,1053943479821238422),(1611,15973466291),(1612,1071984270167023814),(1613,73752444949314401467441285),(1614,123616502437752869096587270),(1615,138549068832798),(1616,1556652),(1617,1013428127148458119),(1618,128654538801311),(1619,9298185943824139460677),(1620,125355601207437),(1621,382851052867067933),(1622,8302007721203017785480),(1623,14905446628855839596585),(1624,129757943226544),(1625,129757875667113),(1626,168797668211076184868447184044558125268996),(1627,122407650373614628820762655),(1628,70125667436395982534803588),(1629,73751264213560905203613829),(1630,9335178529859219923118),(1631,1026937276695650388),(1632,123709823844559),(1633,1026930678283706420),(1634,1135032463845720169),(1635,15503999145),(1636,869295894964854944),(1637,1139539361538703520),(1638,9002857885867424759941),(1639,4624934140076169162931527503552660),(1640,25390246441303524251942918),(1641,382843355748802580),(1642,2072766),(1643,563007134804648013),(1644,2048111),(1645,139102986404013),(1646,414377900465430553),(1648,53332421550148),(1649,139095536541757),(1650,591805161919245383289701458056),(1651,869295895098876039),(1652,972895731106570441),(1653,1139528917520589001),(1654,8634058124478226407589),(1655,981897982156210240),(1656,3837377677628564643848),(1657,127006546526383),(1658,1139536613766406320),(1659,869298093987987615),(1660,869298094323564692),(1661,106115020087446),(1662,7121289988699447361695),(1663,1139539361538752701),(1664,328785314934104086),(1665,968379483134885918),(1667,48855051566222284086320996748709904388),(1668,67958890870528956026075907254936289284),(1669,139104597016749),(1670,126459138875433),(1671,3837138962656105013265),(1672,139104127295679),(1673,2072735),(1674,869298093987979421),(1675,37480722203628425615786028),(1676,574468863582090649856797507720),(1677,3984965149810598518789),(1678,127008023158985),(1679,1639378441399271473),(1680,37480722140567033904218156),(1681,1098984424568430740),(1682,118211795820694),(1683,2072807),(1684,497706605884873588310320414736),(1685,58830852235300),(1686,1139542110049312935),(1687,17614177713508382658974751463701684228),(1688,1581237),(1689,468430990793400358),(1690,1135025313731870844),(1691,123314344747336099095494722),(1692,7121298999746992775313),(1693,468430992672219143),(1694,139101106339870),(1695,105561438289950),(1696,468430992873758767),(1697,382828510462550021),(1698,486445941273698340),(1699,8560118009301034016903),(1700,58337460013472183867310204),(1701,2150175607069896760870261315764228),(1702,869298644079050780),(1703,139101174407316),(1704,3837242545447534395399),(1705,1139544859096899772),(1706,139104597057724),(1707,127558852673712),(1708,1012661248707172562111654150148),(1709,486445941273698372),(1710,83069744549394728829604359559300392495053092516052996),(1711,65289410611503914898604180),(1713,16980435007),(1714,2072751),(1715,752158315127275528),(1716,106115490054320),(1717,468429892825489444),(1718,9335065910730000933012),(1719,1135008822265348120),(1720,262463237744553761983627837444),(1721,3837377684775725842509),(1722,1892542),(1723,134702322122836),(1724,7121289988697568018516),(1725,16980459701),(1726,127008761372873),(1727,126457260343401),(1728,19647221428669554555518988),(1729,3837283095438648746009),(1730,73751743860435318383739014),(1731,3837359656632179695633),(1732,1026940575633997924),(1733,3837377657284981891077),(1734,76170185763930494244798588),(1735,127558852591782),(1736,8117432183074782183452),(1737,65893578449967793822720146),(1738,128655813984433),(1739,116561118240852),(1740,44531004028663239178086170507977293828),(1741,1556655),(1742,16913006689),(1743,1135044558003863582),(1744,8194402994507247179168885477113874),(1745,1139530566183944256),(1746,9335047913926362136640),(1747,5111771402567281864138860839272596),(1748,2072783),(1749,70730204196258027646017668),(1750,869299194305028256),(1751,106115489849501),(1752,44863351597381040143491275976083636230),(1753,127558852821167),(1754,15503909065),(1755,118211795796118),(1756,50583642480708),(1757,15705055404),(1758,4612154448320146055213),(1759,130857588760753),(1760,3837377671030823256069),(1761,468430992873914404),(1762,463926291520200745),(1763,604183655912936430039030988932),(1764,626428188391663516322424594473),(1765,16443564239),(1766,139103925870751),(1767,454892702778163205),(1768,887266306096152584),(1769,3837386660635610390535),(1770,11745460383),(1771,235),(1772,1139539361538760885),(1773,9261364504478491115668),(1774,15503704239),(1775,118211593429015),(1776,40546078726349731936860903593536077972),(1777,959376134184804486),(1778,70125667467949770584162437),(1779,574473094970082798742581878982),(1780,73752444949314404689027219),(1781,118761685852295),(1782,1031430430090764457),(1783,247610980104290664207699984388),(1784,16778772655),(1785,16980287693),(1786,121501739794452),(1787,9002857884217016221843),(1788,604181540181999570305777287332),(1789,4612154448320548937801),(1790,1040432680939102358),(1791,1067478469435760772),(1792,215511728767022),(1793,127005942497455),(1795,855785096216961193),(1796,722988418740655753939327975428),(1797,454914145603756037),(1798,855741110718054438),(1799,981886983952621719),(1800,104465952989207),(1801,1013428677307343008),(1802,65289410719601851297374341),(1803,138549739921448),(1804,16980418780),(1805,128658364178609),(1806,3837377677628094857224),(1807,1013430875927609489),(1808,1044961021591658672),(1809,579421832443704351003906195496),(1810,70730204155725628784558120),(1811,138549740183592),(1812,7969822200040766210183),(1813,1067410293070250052),(1814,118761685926041),(1815,65288783476248604302254213),(1816,7785431306752970793092),(1817,76473782561670207231377428),(1818,9335065932722111774748),(1819,855782345155928198),(1820,604183654732200676539210301572),(1821,9003002020299101733012),(1822,9334921800491069579417),(1823,7859159753297432559764),(1824,58337681387912967379746973),(1825,9003056068993060610221),(1826,9003074085041173471396),(1827,972895731307823254),(1828,6678478045741919027240),(1829,57430765635211376213024841),(1830,1139539361538703541),(1831,139101979844796),(1832,69520355926838725850808488),(1833,37480722203628425615786021),(1834,8412679160296561352741),(1835,7969862722541807911060),(1836,9003002018649834405957),(1837,941309501624598536),(1838,128655209939116),(1839,463918595274121235),(1840,1035925232349929606),(1841,1062977070509400240),(1842,8449437547608159789189),(1843,454914145604149268),(1844,8302025742749292298392),(1845,123709555286176),(1846,123709488177312),(1847,869298094323605664),(1848,788217906391597198),(1849,9224471042172816867506),(1850,9003002018649834406021),(1852,238708374383042582),(1853,1581231),(1854,8302025742199402438809),(1855,7084364959959796064320),(1856,123709823836361),(1857,9500898118144527344800569559332330378052384268309),(1858,123709823385745),(1859,139103321890973),(1860,73752924452054386326274181),(1861,1044962122311262409),(1862,4949484888639168088682494141178004),(1863,2048231),(1864,591805464962424588981524570308),(1865,1695934),(1866,7859141737249454194841),(1867,579414275993158908073238290580),(1868,382838957232504861),(1869,901257829137551587253078556713),(1870,604186074354943536044875022504),(1871,1031425481885646996),(1872,70126147096801536703266948),(1873,1139540463197888669),(1874,9334921797191528063129),(1875,869295894494961817),(1876,65289115531152180200521876),(1877,65289410679062857111486612),(1878,88859885123832280323784710),(1879,1040455772629680294),(1880,9335178527112722653341),(1881,8449478083853298245780),(1882,8449581680390569533588),(1883,88859885128367218314510342),(1884,1013430876397641885),(1885,9335178535360133603501),(1886,139103590424749),(1887,87421644406812),(1888,68010047216058627024666772),(1889,5839020054),(1890,9002984002601856114836),(1891,1040450275608510671),(1892,1076417492459208774),(1893,1013428677374107793),(1894,118761685926023),(1895,972895730904801415),(1896,328780366661992465),(1897,9298059812248247607377),(1898,8560262141533687939208),(1899,139105000005852),(1900,1013430876733251744),(1901,138003206561927),(1902,1013430876934512793),(1903,1013428677709660317),(1904,1013428677710028960),(1905,8449478080004202143892),(1906,1949855),(1907,178283313818643190094904737796),(1908,184665178586120209),(1909,8449599694788474871961),(1910,968373436022988947),(1911,9003002018649833898131),(1912,129757943226576),(1913,247607956756593339174915981316),(1914,1071986467646464175),(1915,534838459649385091711076327509),(1916,8449581680389965119635),(1917,7969714099905612644361),(1918,4058752127208774099017),(1919,120960977617050),(1920,14027448510),(1921,70126220906302428560302276),(1922,1013428677374386329),(1923,120411020517511),(1924,4058752127208975425609),(1925,65288783476248604570755222),(1926,16980418748),(1927,62871706577752443885592712),(1929,1139544861311647922),(1930,123709823819977),(1931,1062977069301235887),(1932,1049465172316979241),(1933,8486475169637500305608),(1934,1134975279308193816),(1935,120411020517526),(1937,118761685434515),(1938,98410317651988),(1939,9003074085041039106244),(1940,711647912471830561),(1941,8560302678878136598664),(1942,2398355985747239239697),(1943,54429382639636),(1944,7969898764533436194951),(1945,118761685950617),(1946,1139539361538506905),(1947,201218077605927),(1948,92797499525532719041088924540588278242945100880592900),(1949,106115221471382),(1950,423386199231766547),(1951,9335065929974743187652),(1952,8560118005452407775367),(1953,65289410679062857581273238),(1954,68009493773195773224362134),(1955,8560320698224448217257),(1956,981897982155882520),(1957,262470492037476332790507159556),(1958,1139534415481462938),(1959,8634089656273023344775),(1960,139104194740396),(1961,76473782561669116780339374),(1962,238707824627228694),(1963,64382716354892530093203609),(1964,73751264213560905472090245),(1965,4543789653634645879776375574003857),(1966,123709488152729),(1967,12027736547755672788998),(1968,14497276051),(1969,57128534157826009028919432),(1970,3579060203602160377881),(1971,869295895099072681),(1972,14462679751585358790686),(1973,972895731106496665),(1974,959366238378991749),(1975,73753108901480724912324756),(1976,262472306053458110236139733022),(1977,120410953269398),(1978,3837377684775725768740),(1979,555361594152588743370374906468866600747012),(1980,1139510222869700741),(1981,70124486754712069675851909),(1982,64683767101067584267813015),(1983,105181121531399714988720156),(1984,8301827550826086908040),(1985,1393940871248812579427992966671942448186441732),(1986,139104597156028),(1987,2072639),(1988,9002961468658854166676),(1989,123709554950289),(1990,123709554892945),(1991,1031442526463664276),(1992,16980435134),(1993,1067469673342738564),(1994,76170960756910256521871532),(1995,130618134431408136),(1996,106115221495968),(1997,163423802254450952530827460612),(1998,10773348927599706152964),(1999,65289927187903518518485139),(2001,137451705589927),(2002,72240106916522971331068040),(2003,454892702778335252),(2004,7822122094977765023765),(2005,954848886466486293),(2006,9298028309044914290785),(2007,8744747577974843482260),(2008,99517547618454),(2009,7969961801733610045575),(2010,8707908163811694452869),(2011,2028486098790218399601680219283477),(2012,391848903789715476),(2013,8560329705974398263431),(2014,163423802254450953630540414980),(2015,119687567288493311217205314),(2016,1031423832416788613),(2017,137454927298732),(2018,382841706011574301),(2019,17614096571487847391846150224063021060),(2020,20771337597365468860754538394114605085),(2021,534854177566896264415896928409),(2022,66498890031625530464845957),(2023,1008926177124515965),(2024,1071983720276967590),(2025,2150187984958800258232302042628102),(2026,968375086901149849),(2027,65894464024312463240667261),(2028,139625333820366856),(2029,382835107062530056),(2030,8486358059002610696360),(2031,549493036447842323),(2032,1139510222534156436),(2033,1013427028106674333),(2034,3394583752918373408805),(2035,104465954152614),(2036,468429893160902701),(2037,134702926594214),(2038,70125630574459423940616337),(2039,2150190453584401461496005454520324),(2040,3837161484502867968005),(2041,2048159),(2042,1949759),(2043,968378385838686361),(2044,3837251556495415607321),(2045,144297005627674727207321776929832091926532),(2046,2109625644049131934415444317880324),(2047,90713736257556),(2048,382843355748802585),(2049,454896551270432809),(2050,1035941177416278159),(2051,454910297112125460),(2052,3837283095438648614929),(2053,91816603738213),(2054,32989308690468),(2055,15052993570294320373764),(2056,3726625148993857298457),(2057,14905203422929881440260),(2058,563005484866117705),(2059,144297005627753958997277645950011090026500),(2060,1892511),(2062,3837377684775725506565),(2063,3837283095438514528281),(2064,15089828501747556081668),(2065,104465752727702),(2066,869291496448458911),(2067,3837283095438648746001),(2068,468430992672546863),(2069,470462553483873065505227350052),(2070,2150158270771006118241827769647143),(2071,391835709247488007),(2072,138553968263198),(2073,807168341448865030987638505513),(2074,232759024658408804971605827588),(2075,3837377657284981858309),(2076,427889798859579414),(2077,1012666085185398941849200246788),(2078,67792777968065419576748815993490915332),(2079,69521536464407450164109462),(2080,8486317493615514615836),(2082,76472675473221492698374208),(2083,6567788573550717419548),(2084,1010196552594665051445745033257),(2085,1801498680323637266),(2086,1139544860908757149),(2087,441403896880578610),(2088,3948071662766717739017),(2089,4549520817836272895047241051886736629379178524),(2090,123709823377553),(2091,5354734418376218543577812869103620),(2093,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968572,get4 s1968572 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968572 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1572367c6cf0319 0x278c36780610eaa 0x27ac4f7857109b2 0x15a431785b30a12) (w 0x46c08684611d86 0x135c1db80c7099a 0x1ae42f8856d0c1e 0xc2c36386550176)) (q (w 0x20e40bf86090c4e 0x36c2ad430b8616 0x1e642e3875518a2 0x179c372869119de) (w 0x884115892901b7 0x135c3178509031a 0x13644f1858712d2 0x36a367c5f10c1e))) (q (q (w 0x1b3c037892904da 0x15c42c384d913c6 0x27ac4f7896913d2 0x3b0c2b4862f0a12) (w 0x1db430784d7076e 0x375c6bd40db8be2 0x24ee3aa8d188d9f 0x292c49d86cf1441)) (q (w 0x5fc3138609106e 0x183c03084d70a12 0x2a8403a85f10c5e 0x15b418586bd01b6) (w 0x43408d8117018e 0x118431785b3099a 0x290205dc0bb0be2 0x3e7417140db8dc2)))) (q (q (q (w 0x114c691430b85c2 0x2ee69880ba88c3 0x2f410b81e501c1 0x3864928e491a52) (w 0x2ac18e88051ce1 0x7d40fd82a70376 0x3a2447e41e587ae 0xb3c0dc8e490896)) (q (w 0x283481f821905a6 0x1fb44b282570936 0x3ee44bf80c71382 0x26fc52f83ab02a6) (w 0x37ba10bcdd70176 0x85a266c01f0a7a 0x13340c782470472 0x297c315815502b2))) (q (q (w 0x184c2c789b5018e 0x85e05d85f10c22 0x17840de81b91c45 0x40fc492821905a6) (w 0x1b9c038849b141a 0x16ac2d786570a8a 0x40846f785710a72 0x31c0bf86270c12)) (q (w 0x184c2c789c5136a 0x95c33185f10c22 0x5540a98fb912fe 0xeac10b862902b2) (w 0x7922b6cdd70176 0x7966eb83ab0fda 0x794225849718c1 0x90c49285e701c2))))) (q (q (q (q (w 0x137c00f89b9031e 0x27040a9856d0036 0x18443398613018e 0x3ee44bf82570be2) (w 0x2d52070cdd70176 0x62c2d9801f0a7a 0x7c0c741e58c5e 0x184c3088d4b0d9a)) (q (w 0x344c4e3456d8be2 0x26fc070896517d2 0x85c33181e50ada 0x26d40638fb912fe) (w 0x1844309858f138a 0x852070c0bb0be2 0xd7402a831d0376 0x33f41f6899d1c92))) (q (q (w 0x25fc1f88d23090e 0x114c3f6815302ae 0x198c0f242179bae 0x1844309858f14be) (w 0x95410b46cd8be2 0x25fa10bc15712fe 0x1b340a9815719f6 0x27144da80e11366)) (q (w 0x385a070c0bb018e 0x1b864d9897f1a26 0x31c4e08157042e 0x2ec070811712ca) (w 0x14f449d89b8842f 0x135c3708aa100c2 0x27040bf86270c12 0x85c3178509018e)))) (q (q (q (w 0x1b8605d89b30be2 0x27144da88a917f9 0x197c4d9862f0b66 0x1a0c82689c6900b) (w 0x1b843078673100a 0x259406389c10fda 0x85c52f80e1022e 0x26cc41c80bb0be2)) (q (w 0x11844b242178176 0x1fb40708107022e 0x2ec10b80c71382 0xe8c7f484408177) (w 0x31e4e4828b078e 0xa2c1e3842f1d35 0x85e554898081c3 0x1f341d080c701c2))) (q (q (w 0x15ac330879d0dda 0x132442488b50d12 0x38640c83c6818f 0x2722370c5790516) (w 0x31c3708805906e 0x55c0ac815309ba 0x23b430886130b1e 0x18ac2648d591212)) (q (w 0x73452f81550be2 0x26166028a5e92d7 0xfaa502c77918b9 0x26146578be50566) (w 0x19843e683a10746 0x23b40a986890ade 0x212413e81cd1ab2 0x5640aa8def0a1e)))))) (q (q (q (q (q (w 0x110c2c7862b0992 0x17c452f86130c22 0x19dc4068d2e930b 0x25ac6f7850b130a) (w 0x132452f815902aa 0x1844309858f0c56 0x41442b8480d8be2 0x27724b5c4c90f3a)) (q (w 0xf1a4c2c9811a26 0x2a3e1458a4b8862 0x54c0638d3f130a 0x564308858f02ae) (w 0x13246ac890911da 0x137452f81550c56 0x259a063c5f10c26 0x18440638c8b0dc2))) (q (q (w 0x2582063c80d0be2 0x27bc6974b8b9d7e 0x142c26486790472 0x15c25fec5f10c56) (w 0x2ff44bd8b8b0cee 0x13346f7818f0a16 0x5546ac880d018e 0x132452f815702b2)) (q (w 0x1844309858f0c56 0xc4c45940c78be2 0xf1c1d183230882 0xc4e4f789c9175a) (w 0x272418981d9078d 0xd242f886110952 0x203640b83c68627 0x3a1449348b39392)))) (q (q (q (w 0x128c1e389d517fb 0x88418988b30486 0x9c6a182e105ca 0x184c33980c7003e) (w 0x2612063c5f10c22 0x4744e48313906e 0x297c0ab8405018e 0x2532063c17f0176)) (q (w 0x55c4c248b3802e 0x1dda63dca5f18a3 0x33ee1e38cdf865a 0x242463d85790516) (w 0x297c31584c92042 0x17c430886130b1e 0xb8c1a980d498f7 0x1f341d188a106e6))) (q (q (w 0x294126856f0cc2 0x344c5294cfd8d12 0x19e46978d05932a 0x9f4756828519fa) (w 0x63c287853b0a16 0x31ec22184cd1bde 0x23b4424849f02ae 0x2104447887b2042)) (q (w 0x13240aa883d10b2 0x163c52f81590c56 0x110e2f886110c26 0x259c42cc4870e29) (w 0x26044ea8b9110f7 0x31ee33986f50dc2 0x88432b86e31481 0x63c29c850b1a5e))))) (q (q (q (q (w 0x19dc63d84cd1bde 0x19cc2c784431916 0x189c30486110c26 0x5640aa815302fe) (w 0x18ac2648a5f02ae 0x1c544e744438be2 0x19cc33b85710a16 0x253263dc9db0992)) (q (w 0x6e467ec0150022 0x20c42e286a10d22 0x2e4457987150432 0x1bd466b8c7b0c1e) (w 0x375c4c084870be2 0x2a743ed8a0c95e7 0x2614579830b0566 0x60c4c089d508fa))) (q (q (w 0x2224221811d1702 0x5540a990211092 0x132452f815702b2 0x249a221c5f10c56) (w 0x259c11b8af39c3e 0x277424384bf08b6 0x8844c089d5139e 0x348e2b7868898f7)) (q (w 0x22bc45a884711d6 0xe8c0ec83230882 0x127c63d8bad078e 0x273a694c36f0ce6) (w 0x54c4c089d510f6 0x322c406867314be 0xb8417283491a52 0x184c2c784df004e)))) (q (q (q (w 0x46c0358d430c22 0x297c0ab80c70886 0x622063c0bb0be2 0x32d40ec8431180a) (w 0x2eb41e3875f0742 0x184c26385790516 0x26120ecc5f10c22 0x7660ec89c91f72)) (q (w 0x40bc4ed81ff03c9 0x27bc2b841e5898e 0x360c0c785af0472 0x40846f7893900ea) (w 0x198c81781550c52 0x1844309858f098e 0xe943e644438be2 0x1b3426687650ec6))) (q (q (w 0x110c406c62f0316 0x198c81781d903ca 0x1844309858f098e 0x23467241d98be2) (w 0x1c9c4a682d50bce 0x8741b3805517b2 0x2a943ed83b31066 0x15c42d582170936)) (q (w 0x26044ed81532042 0x110c477862e8887 0x259c7dc898104ae 0x1b844e489d51722) (w 0x131c26b86630dea 0x17c430886130b1e 0x31c20281d91916 0x15c20ecc17f0176))))))) (q (q (q (q (q (q (w 0x17242d7822101b6 0x1d46c18657031e 0x18a48108def0a72 0x40bc0bf862702aa) (w 0x18240f2880d098e 0x131c3398663205e 0x17c430886130b1e 0x1bc1108af281b7)) (q (w 0x2e44628818b0312 0x1844309867313aa 0x79606d86f50be2 0x3564221c9090eed) (w 0x2eb41e383a51fd2 0x7942bc828b0dee 0x1844309858f098e 0x26020f2c0db0be2))) (q (q (w 0x1c9e0a9815710b2 0x1c9c0c5806f15e5 0x259c4ea8b9104de 0x7640f28c8b0dc2) (w 0x184c33980db0dea 0x31c05d85f10c22 0x76608e8c5081b7 0x26120f2c76d1309)) (q (w 0x15c442680651542 0x7960f289db1396 0x63449382211d09 0x1504741806506fa) (w 0x4240f28d730dda 0x1a8c0ec862f0b66 0x4345c085f113ba 0x42608e89d51396)))) (q (q (q (w 0x4220ecc849113d 0xe1c5ec4109906e 0x1f6c2e284bf07de 0x1c54417883103d6) (w 0x6ec10e9015139e 0x375c13784870432 0x1c543508cfc83cb 0x16ac2d78bdb139e)) (q (w 0x6f40dc81e50ae2 0x40844c084870432 0x276c4e5815302ae 0x32820f2cdd704de) (w 0x12246d781eb88ae 0x17c43b68981070f 0x12fc3d084468a83 0x27641b784891062))) (q (q (w 0x15042b8903b1a12 0x335c0f2862f0b66 0x2724137818513ba 0x17c431386090212) (w 0x272c0868b8102fe 0x375c08e89d513b6 0x1fec53b881e8213 0x1b8c29c8656830b)) (q (w 0x1b142b2903d03cb 0x272c304898104ae 0x150647b89d513b6 0x277435187e50309) (w 0x4244eb89d51702 0x31c4e48837023a 0x61606d80bb023a 0x174c2f380110161))))) (q (q (q (q (w 0xd0c3c287fd0cae 0x208c37281fb0dc6 0x1a8c751845b0fca 0x22ca370cdd704de) (w 0x3c04393c011002a 0x195c37385410b32 0x159432e903d0a72 0x272c31386090ad6)) (q (w 0x375c4ea826f13b6 0x183c33987148a83 0x54c0ac81ff139e 0x16cc2d7862f1b06) (w 0x276c4e585f10ae2 0x5fc4c085411172 0xab20ffc8f713aa 0x1c4400884bf0662))) (q (q (w 0x206c3aa87990846 0x135c26c8591139e 0x15c42c386830c1e 0x20040ff86c30eda) (w 0x20c43e787d70fe2 0x27741378489105e 0x41c5c089d70dc2 0x4242b486090c4e)) (q (w 0x272c4ed85f1021a 0x27540c2817f018e 0x375c05d80db023a 0x42625489c881b7) (w 0x121c645871512cd 0x26044e7810918f6 0x31c6a1820113aa 0x54c26f86110ce6)))) (q (q (q (w 0x9c172836f0316 0x2ec2f8811b0c26 0x3012084c0db00d6 0x3ab20c2c17f080a) (w 0x22642dc888f0e36 0xb84172834915ae 0x265424383ee83ff 0x128c191818503fe)) (q (w 0xf1c1d087c90746 0xb941598109175a 0x9c0a9862905c2 0x198c0c582010b1e) (w 0x1ac6a186110c26 0x36c00380010236 0x1e05d85f1018e 0x2724063c4871f21))) (q (q (w 0x5645a7883913b2 0x26044ed862b0992 0x19ec33a8a5f02ae 0x17c4308867d13ba) (w 0x36c3688d4281b7 0x33da06dc5f10c22 0x277422d8bc10f5a 0x2e442e488350aae)) (q (w 0x19d467086d509ae 0x2772084c48704aa 0x16b436a867d1f22 0x40845a7857113b2) (w 0x60441c89c9090e 0x56406d811b13b6 0x26042f8862b0992 0x2ed20c2ca5f02ae)))))) (q (q (q (q (q (w 0x1bd4084818509c6 0x182431386c70caa 0x55c4c0850902fe 0x60441c89c91702) (w 0x17c43158a5f01b6 0x1b542c48dee8213 0x143c28a8d370c1e 0x223c44481091a0e)) (q (w 0x60c81088411092 0x276c06d811b0302 0x132452f815902aa 0x110206dc5f10c56) (w 0x22d41d18fe91072 0x212437b8bad078e 0x55427285790516 0x18ac2648a5f02b2))) (q (q (w 0x184433e861316d6 0x63a084c5f1023a 0x4240c0c4cd0da2 0x47430886130cf6) (w 0x5540ac84c901b6 0x36e2f88a5f0c56 0x344c084c83513b9 0x2ec06d86bd1302)) (q (w 0x19f46824183800e 0x1e2c08e86110ada 0x1c06d86bd0306 0xf1a003c0bb0be2) (w 0xf0a06dc42f051e 0x2aa44e383a10866 0x26cc20281839a26 0x25fc0a989b1023a)))) (q (q (q (w 0x5fc05d8a5f02ae 0x322c4b24185800e 0x26e46898715138e 0x1844339861309ba) (w 0x54c2f889b1023a 0x25fc4df8185090e 0x1c05d8a5f02ae 0x18240f28dee8a83)) (q (w 0x19cc4da817f0c4e 0x98c0ac81550b1e 0x7964df815712fe 0x12fc57d8b8707dd) (w 0x271a2b4cdd70fca 0xe842118569102e 0x7940138bad078e 0x98c24385411382))) (q (q (w 0x54c0ab897f030a 0x1844309867314be 0x2ec2f889b1023a 0x415a0c2c007137e) (w 0x18bc0c581890086 0x60a0f2c8572042 0x16cc317818382a6 0x139426e81e50ae2)) (q (w 0x184c2c789c5136a 0x61433185f10c22 0x26cc7dc897f080a 0x2ec4d8811d02fe) (w 0x60c3664185800e 0x10147dc897f030a 0x4744e289b51366 0x5fc05d80071362))))) (q (q (q (q (w 0x176c7a78e248307 0x259413783ad0dca 0x335440089c71916 0x13744dc8489105e) (w 0x47430886730c26 0x26fc05d85f11362 0x6166eb8183000e 0x55c4bf82631cd1)) (q (w 0x26fc0c181850d9a 0x27144da86270c12 0x26c408e86110ce6 0x5fc05d85f1000e) (w 0x20e406389b28307 0x163c2728b4f1386 0x19f44e386750c26 0x25fc0ac85f10c22))) (q (q (w 0x60c2b68a5f02ae 0x26d44e289b1023a 0x5640c080070176 0x15b452f862b02aa) (w 0x1844309858f0306 0x26c44da89c5023a 0x2ee2f880bb000e 0x2146548df71221)) (q (w 0x266c01481a503f6 0x2aec13481350fd2 0x27a44f1896913e6 0x24fc743895e8053) (w 0x35b2063c94712aa 0xa0c4b78a21026a 0x1ddc1108a03159e 0x412418484070956)))) (q (q (q (w 0x2134483840b113e 0x1bb43e680f11092 0x1fa48268b8a8303 0x1e74820815b2062) (w 0x163c339827b0302 0x606063862b0092 0x6044ba8b091489 0x19cc0a980290ce6)) (q (w 0x230a014c0c70dea 0x2e444b381818ca2 0x31c01489d50307 0x15ac33086790cee) (w 0x19cc52f80bb0be2 0xa626e84e50dea 0x56c0c2cd131281 0x25643d08f5083cb))) (q (q (w 0x79442685710a2a 0x1fa45498a8116a6 0x17c4315804904f6 0x20dc4af43ad9bae) (w 0x2ec4a38949075a 0x13942c7867314be 0x17c430886130052 0x102e6898988875b)) (q (w 0x280c11082d90955 0x1e443bb8acf18e2 0x31f44c742d98816 0x109c20682d90a83) (w 0x1f3479c8309061e 0x1a2478e86ed1a7a 0x242c078815b0a36 0x213446788e51206)))))))) (q (q (q (q (q (q (q (w 0x15c446c88a91156 0x18442c7867304f6 0x184c26e84e50092 0x2a4c63a42d98be2) (w 0x15a66eb89f307ea 0x15e66eb83f518e9 0x1d3c32ec5e50aad 0x15e237bc6510dc3)) (q (w 0xfd478547159526 0x19cc0a987148edb 0x74c65784aa8f0b 0x1a24113820f0362) (w 0x212441e847111ca 0x3c741fa815b14b6 0x2ec13d85690e2a 0x1242c7867302a6))) (q (q (w 0x139452f85f10c56 0xeb416c85b70052 0x297c30886130052 0x74e2f8862b0176) (w 0x2eac16981291235 0xeac2bc83eb1eb2 0x276216cca3f07ea 0x1c5628485150dc2)) (q (w 0x15c4426815b1309 0x27545c886510e2a 0x135c05d827b03a6 0x297c31580490b1e) (w 0x184c01484e50dea 0x74e1d685f10c22 0x3c438ac8090f99 0x1bb428a8571109a)))) (q (q (q (w 0x9a43b6480d8092 0x333a3b6cabb12d2 0x20dc3b6485788ba 0x60c52f84dd02a6) (w 0xb620c1c6f50ce6 0x1d3c3c987290fa2 0x275450c880d147e 0xeb40e98c8b0306)) (q (w 0x54c05d827b0052 0x18ac28486110b1e 0x184c26e84e514be 0x25744af40298be2) (w 0x2144894183928e 0x69c0d5812903a7 0x52465386511c2a 0x291216cc3ff04ea))) (q (q (w 0x54c1ff82d90292 0x3b721d6c6f514be 0xeb44ea8b910ca2 0xeb637a80bb0306) (w 0x333a3b6cbc7128d 0xffc406c13508a6 0x216456886e290b3 0x2c5c406487b84ea)) (q (w 0x127c1ff887b12ea 0x2e445888ace901b 0x322c3b6880d13aa 0x2ec014849f075a) (w 0x18443398a5f02a6 0x17c430984dd0dea 0x3c400587f88053 0xa43b287630f9a))))) (q (q (q (q (w 0x184c05d827b09ca 0x297c2f8862b0092 0x22044488d068053 0x257a1d6c8a911b2) (w 0x1fe64ab86731c32 0x1fe2406c8971a0d 0x1fe62f88611106e 0x251c3fc8bc71291)) (q (w 0x2c2a3fcca5f02a6 0x25a443dc13507ea 0xa04440880c9167 0x1e144c2480d8b0a) (w 0x1246f7815b1e3a 0xeb23c2c58f04f6 0x3c440687cd0cc2 0x142c29e850f10be))) (q (q (w 0x163c13d85f10f0a 0x15a44e443ad8092 0xfd41f5478582a6 0x277470c89d6916b) (w 0x1f341d088b49173 0x11cc10748c38cc2 0x57c05c822715ea 0x239443788630d12)) (q (w 0x22a446c857115ae 0x3274140486f84f6 0x83a477c2e10e32 0x57c11384730362) (w 0x239c44c884b0d12 0x1454756888f112a 0x23bc461886f0b6e 0xd2402481530be2)))) (q (q (q (w 0xddc1be82e10566 0x1d2c6c7486f85ca 0x226651e8a19147e 0x9c3c2886f1171) (w 0x297c1d68003003e 0x17c4315858f0ce6 0xfd41d58f6e875b 0x27ac50487ed026a)) (q (w 0x20dc3c2cdd71392 0x142c7a5486f82a6 0x322c43748c389be 0x17c43088613075a) (w 0x2ec01487f914be 0x21be1fc8f3a875b 0x56c78e8a8d1309 0x9c7ce8881107a))) (q (q (w 0x12413d82e305c2 0x3c74548898491cf 0xacc47384cd02b6 0x19cc0a9827b10de) (w 0x239e24f80490b1e 0x2912477c4550985 0x239c315490b9522 0x3a5a473ca5f0be2)) (q (w 0x2c5c09a89a908a6 0x375c24f83ff1412 0x259c1fc8bf29273 0x24e66eb893913aa) (w 0x322c52f867302a6 0x2ec3fc83ad11ce 0xa42f886110c26 0x386441b8a52875b)))))) (q (q (q (q (q (w 0x17c430886730ff3 0x12f43ff8b0291cf 0x115457488ef07a2 0x298c4bd8be914a6) (w 0x239c4f7827507fe 0x29243e687ed0742 0x1d8c4ad8a4113b6 0x2ec01483ad0eca)) (q (w 0x375c2f886110ce6 0xeb645989f28053 0x22ce28a82b715ad 0x1f32473cb0912d1) (w 0x20e46c848ef8812 0x257633f867d0ce6 0x25744dac8391391 0x21d4001815e92bb))) (q (q (w 0x163c13d8d3716aa 0x99c42c48758cea 0xffc63b897d10b3 0x12241f44a8d9a9a) (w 0x1f54579c3f915d3 0x259c3fd845b1046 0x1bd40c18a8d13ba 0x297c33981530176)) (q (w 0x2bee4ae867f0cfa 0x127c50483ab14c5 0x19cc0a98a8d0fda 0x2e1e33f867d14be) (w 0x259c5c5c7fb1d61 0x60c5c389dd13ae 0x19cc05d895d15f6 0x1844014867f0cfa)))) (q (q (q (w 0xeb44a440298be2 0xeb45468182875b 0x2a362448e3c92bb 0x62396c2d30e59) (w 0x120c1f44afb82d6 0x1a147a54b879bae 0xb925dac11f0cf2 0x257a5f9c01d0046)) (q (w 0x8c6b34c5187ea 0xeac81a88b5003a 0x54c33985690d0e 0x22d263dc94914be) (w 0x9b47424c9d8756 0x255449f891f19c3 0xdf41598c9d19cb 0x740118bf305c2))) (q (q (w 0x297c0a98673206a 0xb8c06b807699ef 0x11d423982bf195e 0x16dc2858515041e) (w 0x223c8258bb50b5a 0x2104424800b10a6 0x75c0ed81d110da 0x3ac13d8cf7023e)) (q (w 0x297c2f8862b0092 0x248412e8e8483b7 0x24ba67bc97512c2 0x1d8c3e64cfd9d0a) (w 0x2b3c67e4d058eca 0x2ec0ed8c7a99fb 0x2aec77b41db8052 0x18ac30780610a7a))))) (q (q (q (q (w 0xdcc44e4d098be2 0xa1421783c69a53 0xa1419183c69a5f 0x9426e885e9a87) (w 0x259c59e8bf29a97 0x352c3078bb5206a 0x1844e7850b0a1e 0xfe40d381a30ca2)) (q (w 0x18ac024815304f6 0x41c4ed89470be2 0x155a59eca5f01d6 0x2fce32885e50eaa) (w 0x33ee1458cfb08dd 0x9d46acc3f90345 0x26dc67189cc9ac3 0x375c79a4ce38c1e))) (q (q (w 0x35b62878eac9acf 0x13746e44d7b8a7a 0x36be33c84409b23 0x19440308d6d1441) (w 0x9d41fc81a70346 0x27226b6ca4512be 0x22447564dc9875a 0x22ce170889d1166)) (q (w 0x37de52c8a5716a9 0x25dc5238c2f14c9 0x135c5028c2f9bae 0x38163c98c98940b) (w 0x29345288e178e92 0x19e433b8a051c3f 0xa2c6f7850f1186 0x14242c786730506)))) (q (q (q (w 0x205c67d8dee9c47 0x223c71183c71af6 0x9ec42688411212 0x1844309858f02a6) (w 0x297c2f8862b0092 0x389668989909c47 0x540654e3d95a6 0x8742eb85eb0bbe)) (q (w 0x1e6c12e8dd70dca 0x126c41788311002 0x38f4522895f132e 0xf0c1458423102e) (w 0x54c1d2815b078a 0x22bc6d740cb8ce6 0xd2425288471166 0xb941d188171a86))) (q (q (w 0x7c1e283c705c2 0x163c13d8e230512 0x184c31580cb0092 0x32e52f85f10c22) (w 0x292457987f913dd 0x256c682846f0742 0x297c0a980cb0ebe 0x32e2f886110ce6)) (q (w 0x22a4463850b09d1 0x163c34488e511d2 0x143c46a827c8ff3 0x14542c248af8a16) (w 0x22bc2748b551182 0x163c3fc88110f9a 0x22bc46a88fa8ff3 0x32c01448c78a16))))))) (q (q (q (q (q (q (w 0x8c425540cb8176 0x227417184751dce 0x9ec4248843195e 0x387c76b8c2e91f7) (w 0x143c7db87cd0fe2 0x20dc28481210be2 0x9ec5a888fa9b5f 0x255c5678a1a91f7)) (q (w 0x255c4bb8269147a 0x388e70c8e1f947a 0x257c4be81811441 0xef46d78e23148a) (w 0x9ec0a981210516 0x30ba6d7c8370ce6 0x314c5284c2f9c32 0xacc6178c53949a))) (q (q (w 0x20dc1d18caf05be 0x109433088f8985f 0x3edc61783c10f9a 0x142409085f10a1e) (w 0x4440918849000a 0x40aa617c8370ce6 0x3b9c11884ab08e2 0xe8c1dd8caf05ca)) (q (w 0x414a71ec27b1092 0xb7c5a8879d0ac6 0xf04252842f084a 0x48c0908c2f1c7a) (w 0x20dc13d80050222 0x337e66f89cc985f 0x36bc6178d6b0e0a 0x444091886d02a6)))) (q (q (q (w 0x9ec02480051212 0x348a617c8370c1a 0x48441b8c2f0ace 0x9ec024800511da) (w 0x1f34404883a8acf 0xef448e85f11f6e 0x1f3428a827c985f 0x17c434188091eee)) (q (w 0x36be6eb8f509a47 0x20ea587cdd7161d 0xef46178d239a46 0x247409181111092) (w 0x2362617c27b000a 0x20ec71ec6830cee 0x1448e88430a16 0xfba724c1110246))) (q (q (w 0x2aec6434e71961e 0x22644a489ed13c6 0xb7c81582b30912 0x321e1bc8d289133) (w 0x3ab40308ee71132 0x20ec3418f770a2a 0x14242f883a30776 0x223c002891d1086)) (q (w 0x392408881231082 0x3924691827b185e 0x247409181111092 0x27ba44cc27b000a) (w 0x375c4ad897b191a 0x273440c883a985f 0x30bc44c828b0e0a 0x54c090860d0ace))))) (q (q (q (q (w 0x9ec0248005123a 0x226641b8c528acf 0x314e51e86a312ed 0x1c4c3788b5b12f1) (w 0x375c3f28779187a 0x135c5028c531a47 0xb8c1a382b31132 0x1fc43fb8caf113a)) (q (w 0x3edc26c88d90f9a 0x17c4285850f0a7a 0xa1414185090242 0x1a8c4b74899877a) (w 0x1d543874a059432 0x314c5028d298ef2 0x2882724c2831c46 0x29144af8a4d17e6))) (q (q (w 0x54c09088991c92 0x44442488430a12 0x135c13d80490246 0x20dc2f885670c1e) (w 0x32bc19788fa9133 0x9ec42483a30776 0x10bc2128ffa91f7 0x1e7447d83c1094a)) (q (w 0x37bc2b185910b26 0x223c43688991af6 0x44409180491082 0x17c42b3860f04f6) (w 0x294c3518e189133 0x2264520897b1492 0x199a44cc8370242 0x1454255896b040a)))) (q (q (q (w 0xc1477382bf0462 0x32bc3bb82e505be 0x1f241d183bb0dfe 0x2424424886d0f8a) (w 0x9ec0248841111e 0x35a333c28b1a56 0x22747738f5f06a6 0xb9416f8e9b014a)) (q (w 0x1294253842f084a 0x138c69586670782 0x20dc44c828b09ba 0x1448488d30242) (w 0x444024884310b6 0x159c307827b0246 0x199e2f88a5f0c56 0x23643e687f31075))) (q (q (w 0x17c42858fb709b2 0x35844f54899877a 0x278a47dca3d12ae 0x34224b5c94f1ab2) (w 0x189c304893b1ab2 0x183c26b862b0a12 0x23ec4b580610be2 0x3574171822100c2)) (q (w 0x2d4438e8357069e 0x206c3fa87c1113a 0x210c43681531076 0x1e742c88565185e) (w 0x1243078def0ac6 0x17c4315827b14be 0x24ee71a89e891f7 0x23ea4b5cb0f19a9)))))) (q (q (q (q (q (w 0x41c14283bf1132 0x247409181111086 0x183c13d8049000a 0x17c452f862b0ace) (w 0x22660908667185e 0x255c4bb8c8d13d5 0x10ac5a84d599bae 0x158c3ce8c2f11f6)) (q (w 0x297c024860f1bde 0x20ec2f8862b04f6 0x357421c832e9abb 0x37bc2c9859105be) (w 0x124420888f1af6 0x183c13d8a5f0c56 0x3b9a197c83b0be2 0x357421582e1190e))) (q (q (w 0x35ec617884311f6 0x183c13d8841111e 0x17c43158a5f0092 0x36c247dc32f1076) (w 0xde40da8477049e 0xcbc47d8309060a 0x21dc43088bb10da 0x15942b1884310fa)) (q (w 0x21044478d7b1bde 0x183c52f862b0092 0x41c44c827b0be2 0x48c0248005123a) (w 0x18ac2b3827b0222 0x48433385f114be 0x12246848404865f 0x25a21bcc3ef07d6)))) (q (q (q (w 0x12241bc8949162e 0x2ec1e0902b0742 0xb9452f8153076e 0x2522430c2df0566) (w 0x12246d648999a12 0xde41d8831d1132 0xd1c1a980d70442 0xacc42d80a5113a)) (q (w 0x280c7af84391bae 0x218421188150856 0xedc17282df1dce 0x234c09181111086) (w 0x138c1458121185e 0x159c307832f09ba 0x2474333883b02a6 0x17c43158049000a))) (q (q (w 0x32c05d827b14be 0xd2477382e086f3 0x9ec421889d190e 0x2186215900c902b) (w 0x20ec1bc8dbd102a 0x1448e81110246 0x199c617827b0092 0xcbc26e828b0242)) (q (w 0x297c31585670c1e 0xcbe2f880bb0196 0x22e21bccee71d59 0x77a2b3c67303b6) (w 0xca4102c4ab040a 0x89c14b8f9d086a 0x10d42138b508ccf 0x3b9c06b82070956))))) (q (q (q (q (w 0x89c13d82e505be 0x32bc0d881de840f 0x164c3ce8207094a 0x35ec6f785630b12) (w 0x223c444904b0cce 0x2104424800b044e 0x183c0128fbd10da 0xcbc05d827b0ace)) (q (w 0x32c0758837093e 0x297c2f8862b0092 0x83c6b189d8840f 0x2ed44ee85b70a2a) (w 0x2ec13d81db03a2 0x17c4315804901d6 0x11d444e456794be 0x3b9c171466788e6))) (q (q (w 0x227410780b506a6 0x89c2558427039e 0x2d613d88430cce 0x32bc1be81b11b31) (w 0x2dfc27180b5094a 0x216c82585670c1e 0x210c424800b044e 0x8c1438fbd10da)) (q (w 0x127c19780bb04f6 0x12406580eb106e 0x81c52f85f10c56 0xdf47c08926894b) (w 0xb8416f806106de 0x1e4c39882b317c6 0x1bac3768da913b2 0x251c4ee87011a26)))) (q (q (q (w 0x2ec0ed860d13aa 0x20dc24f832f0196 0x81c2f8862b0a12 0x28410241db894a) (w 0xb9405a8ee7086a 0x2d611380eb04f6 0x2d41be904906f1 0x21b44268841111e)) (q (w 0x2dfc01284e31f7a 0x129469581db0c1e 0x3ac3158049040e 0x9ec2f8883714be) (w 0x2d619780cb0176 0x7445da85b7041d 0x2fcc4f141db83ae 0x8164f4894913d6))) (q (q (w 0x2f1c1f683f9128d 0x1c741598205161e 0x37bc2b1879d0f22 0x206c3e087f31f92) (w 0x247448785091076 0x183c26b827b109a 0x14f46a542058be2 0x76c10242078a1e)) (q (w 0xc14193832b08ee 0x412c14b831f0612 0x212400588bb1112 0x8c7de886d1086) (w 0x124075815304f6 0x76e52f85f10c56 0xa5e6e4886f018d 0x1db2184cc7b1391))))))))) (q (q (q (q (q (q (q (w 0x19cc52f81531272 0x2c4459e43278612 0x223c6b68d4f13aa 0x47c34388410306) (w 0x41c13d8309064e 0x18ac02480eb02a6 0xc260ed8a5f0be2 0x2134193c91d1075)) (q (w 0x124184860f004a 0x3ac2f8862b04f6 0x10b444e447794be 0x35c10181df087a) (w 0xb7c77382b7044a 0x80e13d884305ca 0x10b63fa842d1035 0x227418f843d0409))) (q (q (w 0x816216827b1086 0x10b410283051029 0x164c3ce84770406 0x412c2b185890b22) (w 0x3ef4436800b1bde 0xc243078025040e 0x3ac0a9827b03b6 0x297c2f8862b0092)) (q (w 0x2134343832683b7 0x124075827b1f7a 0x80e52f85f10c56 0xb8440982b3052d) (w 0x47c00e80231a36 0x76c52f81530406 0x27b455d86e08407 0x8164f4894913c6)))) (q (q (q (w 0x27545c886f713b1 0x8143b68bc709ae 0x36842b8429789ae 0x20ec14b85150dda) (w 0x2124005891d2096 0x2dfc01284e3109a 0x76c37a82030c1e 0x3ac31585090092)) (q (w 0x9ec2f88a5f02a6 0x2d419780cb0176 0x32e2b18f7e816b 0x76e1a88353041d) (w 0xb7c1a6834b041d 0x205416f41db83b6 0x83a101c27b16a2 0x3b9c1ab8359044a))) (q (q (w 0x1e745a882e318e2 0x210c44e856b0366 0x225c15f429784f6 0xc16285850f0ae2) (w 0x1844309858f1bdd 0x198420488f88613 0x265c3518960864f 0xd367428936865f)) (q (w 0x33f21a8c90b13a9 0xc3c4634357950e 0x17c44618305074a 0xe84579430589b2) (w 0xc3e4ad8d0513de 0x54c13d85f1060a 0x38644f543058092 0x348c4f5435993e6))))) (q (q (q (q (w 0x348c4ab443d93e6 0xd1c21e8e5712be 0x1fc43fb889d087b 0xef411088430f9a) (w 0x1b5408380eb1f6e 0xc142b786750c22 0xb8c1728283050a 0x135c26f853d0a76)) (q (w 0x1245b5815304f6 0x17c452b8a5f0c56 0x189c36385390ca6 0x294a182c8390c12) (w 0x25ec4f78a491716 0x19cc0028d3708ef 0x20e4182860f0c26 0x297c0248b6b04f6))) (q (q (w 0xc162f8862b0a16 0xe9446388ef0785 0x12962f888af1186 0x19ec69b80050c26) (w 0x159e28585f10cea 0x1f341bf87f10879 0xa0c14283bd0466 0x41c0a98ead10da)) (q (w 0x3ac42088a5111e 0x14ec36a822104f6 0x48c7db84d70a7a 0xc3c2b386110c1e) (w 0x54c13d83051072 0x297c315804916d6 0x14e432985f114ae 0x20d430486270d8e)))) (q (q (q (w 0x37bc2668ff0860b 0x1f346fb827c861f 0x22dc22084091a0a 0xf1446588c9050a) (w 0xc1d284e90786 0x27bc24483ee8813 0xe8c15983491166 0x350c1e282e10742)) (q (w 0x37bc266830f0512 0x9ec30688390812 0x18ac0248b6b02a6 0x19d41828a5f0be2) (w 0x76c15f44098cf6 0xe8c1de81b505be 0x1044206820e83b7 0x1b440ed87cd11f2))) (q (q (w 0x223c421887710da 0x9f413d80eb1082 0x3ac4248a590b6e 0x76e13d862b0092) (w 0xe8c1de8c8706f1 0x9ec420888f1086 0x1034368820e86f3 0xde43e688f90822)) (q (w 0x3ac424827d10da 0x29642db81db04f6 0x1441c84771a6e 0x19d420486130246) (w 0x1245b5827b0ce6 0xc1452f85f10c56 0x27ac6b3895683b7 0xde669489e2841f)))))) (q (q (q (q (q (w 0x34a461e845b12dd 0x3d6a1bcc20f06f2 0x36744af893d07f2 0x10260a986c70c4e) (w 0xef43e687f106f2 0xb8c17287190506 0x182443682331dce 0x1242f88b6b04f6)) (q (w 0x20e409180eb020e 0xd84418440d8442 0x1e7426b840c8823 0x37bc2c486d50ac6) (w 0xc1431580490246 0x9ec52f861101d6 0x2d40ed85f10c1e 0xe84738440d8176))) (q (q (w 0xdfc18f83230782 0xa0c17082b30692 0x3b9c20487fb06f2 0x54c304886d0466) (w 0x210c45385f116d6 0x1034110883904f6 0x135c6f785890daa 0x183c08380eb0246)) (q (w 0x12413d81db0c22 0xc1452f85f10c56 0x2d441a80bb016a 0xc1641c80b483b7) (w 0x130c5b9826712f9 0xeb46a6818307fe 0xb941b785f11172 0x2ec81a801d0046)))) (q (q (q (w 0xc140ed80290c1a 0x2d433f867d0ce6 0x8a42c486d4860b 0x9ec103886d1bde) (w 0x40d4024802501d6 0x297c307862b004a 0xa405a80bb0be2 0x259a0edc30503b6)) (q (w 0x242467d43059412 0xde627283a5109a 0x184c1e2867b0cfa 0xdfe145827b0c22) (w 0x19ec3068cdf136d 0xdfc13d80051212 0x17c43158a5f0092 0xb948248eac875b))) (q (q (w 0xcb4587902a8813 0x3445018e9b063e 0x3b9c11986d51ebe 0xa2c0a9886d0812) (w 0x2104447890911a6 0x9ec002827b0092 0x1241bf81230222 0x138c5bf862b14be)) (q (w 0x2ec05a83ad0c1e 0x2d441a81db0be2 0x240c44682be81a3 0x1bb41a480491a3e) (w 0x40dc80e8d1b05c2 0x19fc81a801d0046 0x76c05a80bb0cf6 0x18ac52f80d10052))))) (q (q (q (q (w 0x3fa40ef42338be2 0x1f343fb82970142 0x1bb482489f50366 0x16b47af85710b9e) (w 0x21b482582290daa 0x238c469800b1092 0x28613d8049109a 0x35220d9c3ff079d)) (q (w 0x2dfc05041df87fe 0x139481a84e3016a 0x18ac0ed82330c1e 0x297c07580bb0be2) (w 0x2d441a80d10052 0xa2452586888053 0x15c4456884d11d2 0x3894361815b02ba))) (q (q (w 0x2863398e191492 0x24f451085c9204d 0x2d67428acf0dca 0x278449e820b1e59) (w 0x9a4139825d193e 0x29144af80b50442 0x19cc13d86290142 0x3461d18cae8143)) (q (w 0x10c47e282270956 0x23a466a868908e2 0x292471288d5115a 0x12920edc6731c32) (w 0xa5e51082338a22 0x29144af8a4d17e6 0x14242d981db14a6 0x198c13d80a10c5e)))) (q (q (q (w 0x184c26b86110b1e 0x386471240a18be2 0x15602a82d4857f 0x1f6c3cd879307de) (w 0x24f2196c82f1062 0xf405e8875204e 0x3bea1bfc99714a6 0x13a429c85450ca6)) (q (w 0xdfc489801b0266 0x231410c821d0372 0x25f446c849b04a2 0xafc529895f132e) (w 0x189c30481530c52 0x1b1c2c7867304f6 0xdfe36486bb0d7a 0xa2418780d10789))) (q (q (w 0x8cc5aa80030002 0x18bc15f8a5311aa 0x1af435d8b6b06fe 0x19cc331827b0142) (w 0x17c430986110b1e 0x108c7ff8c5c8143 0xd32068c77915a6 0x25dc2a3826900e6)) (q (w 0x386451e89571c3e 0x1af436181db0b16 0x19cc306865f057e 0x20920edc12104f6) (w 0x1b943cd87a716b6 0x25dc62982691696 0x8ce6eb8a3d12ae 0xc3e52086a312f5))))))) (q (q (q (q (q (q (w 0xf0450282831a51 0x32bc2b883a309b2 0x574255884d1092 0x44409182010416) (w 0x1b0c090830f09ae 0x1444461420b8d82 0x105456c434d89b2 0x34a419c8ca11696)) (q (w 0xdfe6eb87fb187a 0x1b04105834d0c5d 0x48418781110be2 0x1e6c38d8d228417) (w 0x1c4c3dd86eb0f1e 0x15141b782830b92 0x11c01f82e305c2 0x1fec13d862910da))) (q (q (w 0x35ea1d6c7790fca 0x21043e6888f077a 0xd347db85110cca 0x281410583ad0c5e) (w 0x17c461e842306fe 0x1fec088812304f6 0x3864090830f09ae 0x293a105c1210466)) (q (w 0x310c284834d1c2e 0xdfc20583ad0c5e 0xc3e26b827b0be2 0x82c35e86b91c4a) (w 0x4842f881db0c1e 0x120edc1110246 0xd342b8862f02ba 0x82e08885f109b2)))) (q (q (q (w 0x82a1d6c6511cd5 0x872105c6c30d82 0xcb60b3849b065a 0x1b9449e85c918ad) (w 0x82c30786731d0a 0xeb4510832d132e 0x25f452985f104d2 0x20e452244098242)) (q (w 0x9ec0ed895f0812 0x28605d80290142 0x241c35d88eb0195 0x35ac3bb8d170862) (w 0x11bc3318d2f078e 0x76e14585f10c22 0x263a0c0c6a30301 0x9744b0440d9a26))) (q (q (w 0x10341d68181087b 0x10c6a841818816 0x140ae862f08ef 0x17c436186c10ae2) (w 0x12940c08184894b 0xa2c13d84dd09c6 0x34ac2f88ce30242 0x349c4c9453b8516)) (q (w 0x210c15c8d130acf 0x17c467184e31f7e 0x14ec35e828b1a56 0x14ee088812304f6) (w 0x18bc2b7c03f05c1 0x1ca439585090566 0x1e4c54f874f0fae 0x3efc42182b914a2))))) (q (q (q (q (w 0x1bd42f884e3194e 0x345a2e7ca451a56 0x26dc4e68d6b085e 0x265c24d85cf0c1e) (w 0x291435e86bb0d72 0x17c429d895f0812 0x76c08881230516 0x76e05d827b0052)) (q (w 0x11dc31780470add 0x2860ed80a088ef 0x83c51e827513d5 0x2d20edc0d112ae) (w 0x291413a83ad052e 0x76c52989f312be 0xcb205ac4d704f6 0x27cc4af899704b6))) (q (q (w 0x163c05a86bd057e 0x184430986630ce6 0x122466a40b58be2 0x2812107cd3d03b7) (w 0x82c7118c5306fe 0x484617827b041e 0x1024522429789ae 0x9ec14b856f92be)) (q (w 0x8ce70c8232852f 0xa5c30786730ade 0xa5e090827b0be2 0x3894339830f0c1d) (w 0xcb2187c5f1057e 0x257c4be899704ce 0x1af435c830f13e6 0x4840918111052e)))) (q (q (q (w 0x35ac1bc40b5816a 0xa2c3088613078a 0xcb435e8996852f 0x25f42048267148a) (w 0x48429d89f312be 0x2d41458477052e 0x2ec13d80290142 0xc449540a18be2)) (q (w 0x27aa14bc713016b 0x32344be430f83b6 0xde66eb89f312be 0xf1a204c0690a89) (w 0x213229dc285086e 0x13942ca856f874a 0x1844309846f078a 0x21b431745958516))) (q (q (w 0xe942d985cf8d86 0x184c1e2859509ca 0x1656145827b0be2 0x15c2314c3a30405) (w 0x213461788c30b9e 0x9ec2f883a51bde 0x23c40ad86c48b9f 0x1ae62b888ab109a)) (q (w 0x13a439082db0a89 0xd6a140c8cb0502 0x1c8216dc2dd05b6 0x13a44608585056e) (w 0x228c23c82db0a8a 0x16e43618281117a 0x18bc35c85af0b76 0x10ac40887f90f9a)))))) (q (q (q (q (q (w 0x34141e283c3050a 0x20dc33e8c910b9e 0x184c33186110d06 0x1742140c5f104f6) (w 0xad42a282e306e6 0x2b5c288806911c2 0x27a215acb551156 0x33dc58b8cfd15e6)) (q (w 0x13a44628c8719ca 0xfc023854505c6 0x16bc361862f02a6 0xe8c61782b50b66) (w 0x11dc142827b0742 0x13a4464827c85b7 0xfc02385450e42 0x1f3431785af0b72))) (q (q (w 0x10ac40887f9056a 0xa1416d8d050786 0x19cc648828108ee 0x184434188370cfa) (w 0x17c413d86130cc6 0x30bc45981fe8503 0x1f241d184390692 0xf141e382e105ca)) (q (w 0xa040008289003e 0x184c3318683106e 0x17c4648827b0c22 0x21b46bd862e83ff) (w 0x1d7c2c884a51bde 0xeec3e2860d1036 0xef423b8841111e 0x9ec08881230be2)))) (q (q (q (w 0x38f443690388503 0x17c423b8843094a 0x1a0c13d81110246 0xad441b8c2e856b) (w 0x32441de82810c1e 0x1f32140c1ff0be2 0x18bc1a68fb70cca 0x48c13d820b10da)) (q (w 0xb6e2f88d050222 0x27a44f18b170759 0x3f4216ec94912d2 0xb721a4c6f10f26) (w 0x206c1ddc7f117f6 0x35a2e7c3bf08f3 0x1dc31783530402 0x2054756851b05be))) (q (q (w 0x10ac21c88a10406 0x212436285cf0782 0x2104447883d10a2 0x16442c9883504f6) (w 0x13a42b185650b12 0x234c47b883705b6 0x324413d80051196 0xa0468281110246)) (q (w 0x1de0ff860d0be2 0x1d2441784891161 0x1c4c38787cf0faa 0x1f3440d86eb0ede) (w 0x80e2f886c10cca 0x2d54455820b1ed1 0xeec3e642db8246 0x1c8427488c10b0a))))) (q (q (q (q (w 0x18bc01f80470a8a 0xb6c2d985af0b72 0x17c4682812304f6 0x13642c8847885b7) (w 0x32446ac820305b6 0xefc41b828309ae 0xa04306807708ee 0xa405081ff0be2)) (q (w 0x1de05088350176 0x1b0c101c15f0c5d 0x2c2b888710b66 0x48c13d85f1000a) (w 0x1a42a1400b8222 0x93c10642db8a22 0x2b5c0da83730696 0xb8c13f87cd0fea))) (q (q (w 0x10c0258517008a 0x21fc43c815d0c5e 0x1b14682827b0ae2 0x9ec71e88ab11e2) (w 0x197c33e85f11a0a 0xd5c51f41b58d06 0x92c3c980d312b2 0x216c43e8831014a)) (q (w 0x1f3416e827f0912 0x27a216fc6731012 0x1c8416f435397f6 0x1b0c317803f008e) (w 0x16cc2d785bb0b72 0x2c16d8837036a 0x197c34182b5050a 0x341403b860f0cfa)))) (q (q (q (w 0x7fc09181110502 0x28464880290176 0x1dcc31440778be2 0x1e743768a030f9a) (w 0x2dfc2b586650c5e 0x129415a800b10da 0x11dc2ca81230222 0x1dc1458cd71a56)) (q (w 0xa405d827b0be2 0x14f468340778142 0x3c4050c62f1886 0xfaa0dac4e9109a) (w 0x27244a483f5133e 0xa061fc8c3483ff 0x25520ffc1ff0306 0x12a40ff42b59cd2))) (q (q (w 0x22b4474868903ba 0xb84159827b05ca 0x227c20784070d96 0xc013801f0042) (w 0x225446081b50036 0x235445485711112 0x163c33183a104f6 0x6d62f886110c26)) (q (w 0x9c00f88931d59 0x3c40af886d10e2 0x16e4361862f0e36 0x1f2413d81b50b66) (w 0xea2078c5f10c26 0x15f9112 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,6198574430962116272153),(5,17614197995917986568899581444951810054),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,6198574434810541547561),(42,1035923583082487951),(47,4848065412375731341483195644313735),(59,6198574430962116370473),(80,26858348636328408346801765014784863534197476737028),(90,98967322140813),(93,756661917842055193),(99,5608368697541545656344),(101,12839492374438441771036),(104,9335083946571133788180),(109,454899300049461268),(112,4612176961917619044372),(120,11327819770384101655207110701131482388842045145094),(132,138550545489972),(137,14942159953224739758086),(164,76472970796820940098805928),(165,954862087519273109),(167,954862087519248519),(168,8265100717857529208985),(175,122105197364107509208596484),(176,212945635988693620552458354692),(192,9334741604821411020828),(193,869278299288141848),(194,139098421706776),(217,7121289988698641997972),(223,1126020867819806867),(233,76169742915970285777748092),(236,19949416080169151068422148),(237,2072769),(239,58337349301477045922070652),(240,837758051981418645),(242,9334737096270760042515),(245,106115624312989),(249,8301958157414907936913),(255,53803323886426794674782232),(257,688320959004829347585030504454),(258,490283500006180849937463902232),(259,1159757182711809136869282310201778059092312070),(261,17614197988489741427524116663320698901),(263,16979066910),(267,6789212564924643311646),(281,9335043348197078695960),(287,711654512695975969),(300,55616823417926319323906193),(303,869299194304913553),(317,548888),(318,222108194734179),(319,218259904036963),(320,106114818818201),(329,10773132750418941878276),(330,10773348923201055662084),(331,604186074244249544311061151885),(346,66498816240119244431032344),(348,463926292795170823),(349,32038674249289998237229062),(350,1324114368224616454),(351,139102985682974),(364,310374907631885341806146844309800585175109),(365,3837314620635906121735),(366,7083982109455409184792),(373,8523413684433733386406),(374,123708816752797),(377,869287647956426902),(379,1139534415213011140),(386,702644009537273884),(387,1013427027637182621),(388,2028451434957481487536541967368196),(389,722988418703555085364703068164),(390,127557242003632),(391,139103522553920),(393,98960409002014),(396,8781695134059420057773),(403,1837536825943236669),(406,92369715454105),(407,8302030215556687446044),(411,1067459227310989472),(420,15504023718),(422,2150158273491421285300415744196626),(424,8265132243051094999092),(425,137453986644032),(427,557139515719632244285479567376),(428,990897479460094016),(440,555361594152593699966346006912925086269446),(444,1134975280113483800),(447,139103590490308),(451,12953313437),(457,144131132672245765),(470,123708548317337),(487,846777897163456660),(492,828761848849604741),(516,3837283095438648745991),(517,139101643276318),(518,139103254085662),(520,12752134319),(525,9003029036947452944562),(527,1532059),(534,563009333223710749),(542,8301759998481479745564),(543,71939609554648582168281236),(545,1837536825003573292),(547,1053948428361777309),(549,1053946228801650845),(560,1098984424098472084),(564,1135012671898681500),(565,9261130317297867784340),(567,3984965149811403989012),(571,3837314625581896466439),(573,1098984424568430756),(574,869283249305419806),(576,1035951066376331360),(577,128655814025388),(586,9224218816401206665373),(598,9224358443934855839944),(610,80273342496835),(614,247610980067397176060280905734),(615,108311694327940),(616,109411205955716),(617,116008275722372),(618,124804368744580),(627,11953868503918762827780),(628,11953940561512800755716),(629,11953940565911115702276),(640,954875284611965060),(641,1026932878649892996),(642,1026937276696404100),(643,1026937276964839556),(652,12027664488512367419398),(653,12027736546106405347334),(664,127006546477225),(665,963883583378350214),(666,1035941177416278150),(667,1035945575865442438),(669,238715522013962260),(672,1008905832601747486),(677,70124486732196270763475077),(682,8449599694789079015572),(691,139098824949790),(692,66498004443764564337590336),(694,262472608284899506942170570772),(695,15089733919010300411908),(696,15053020595190753755202),(698,112709740839044),(700,99517346291862),(701,113809252466820),(703,1098981675319500948),(704,120406322233476),(705,65289853472986468395065491),(706,213861857525859),(710,468429892288651341),(728,468430992672694351),(741,3837359659931050491912),(771,981902380739747986),(780,125359158239381),(782,990910679573102740),(786,139104060408021),(814,8560302678878136615108),(817,52232909922324),(819,14610298723676822274079),(837,8412530502476195242009),(856,1135030266232471708),(859,15453999626671632325746908029262159878),(870,262473514684107295087332081684),(871,2072757),(880,8523409190730717511876),(887,216060880781411),(889,15436906723),(903,1062977070777794724),(906,563003835732869170),(913,118761685573767),(915,8634058124478226268212),(918,1044962122311188615),(934,127008962560169),(947,118761685328007),(948,1040451924943102153),(949,8560262142083443769477),(954,1639370194458083372),(955,1639378441399271468),(962,58034084720783679491047452),(965,5704802357),(966,1135037413527748780),(974,252563344724350999821138575364),(978,72241914774010535626440844),(980,1031445275377049801),(1020,79327752317018450845533381432954128795916466720571396),(1026,105565196886068),(1029,104466155503782),(1030,2109623168774586121568638562516996),(1038,1130533811484336284),(1042,139104060407996),(1043,382838957635182617),(1054,1751936540138848260),(1055,76168082578372321199407124),(1056,1769950938648330244),(1057,1787965337157812228),(1058,869298094524981415),(1059,1751958533056086060),(1060,1823994134176776196),(1061,3318039),(1062,1842008532686258180),(1063,7748447747163028619411),(1066,3252489),(1067,4624934138867132626823659052572820),(1068,68916889154720540321357977),(1070,3285261),(1071,17282032998591435869878471911140278276),(1072,68723436593188),(1073,3350799),(1075,3252501),(1077,3318037),(1078,19948382936384840604368900),(1079,106114013405334),(1081,833250047998459944),(1085,139100368904345),(1087,3350817),(1089,3219749),(1090,10810269458237556883522),(1091,3285285),(1093,3350821),(1094,3186983),(1096,3252519),(1099,3350823),(1101,1801471740275482642),(1104,1819512527466643500),(1105,1842030525603495980),(1108,14352044320389790793794),(1109,14499618272979467206722),(1114,815249400230256790),(1115,3350845),(1116,990890882390327348),(1119,1031441426146336915),(1124,3318085),(1127,3252551),(1128,3285319),(1130,14942340130748496445506),(1131,990910129817165977),(1132,14610298737421724516418),(1133,1031448024021803144),(1134,1139510222869659781),(1135,8634116662475946819734),(1139,9335043398780318122012),(1146,80273342496875),(1150,756685010740740136),(1151,1026900988382969956),(1152,900800198816596040),(1158,954843394345042004),(1160,864771401797632064),(1161,1134987379439861884),(1162,963850593599782998),(1163,1035908187637710950),(1164,684627416702812184),(1165,1008886589873487968),(1174,657604719426961424),(1180,66498041211150269298409500),(1181,9335047902374241239068),(1185,56631627399206),(1189,60480052568102),(1190,810728206269186100),(1198,4624934137959958426033207128588312),(1201,56631627014151),(1205,2072748),(1206,1139531116745236680),(1218,98964368424990),(1219,711649014467035166),(1228,139102985756733),(1229,1139514621720789020),(1230,1031425481885720733),(1231,864775251229179968),(1232,8449622216635707965641),(1233,139103590383803),(1234,1031448023216103557),(1235,9335178535359664062637),(1236,8117436686676624883865),(1237,1031442526463713481),(1238,1022438075987951764),(1239,761196308224704647),(1242,105565196656692),(1243,3984965149812410720297),(1254,3837377668281373466665),(1264,1134992872366907445),(1272,104465551245351),(1275,2150098844208105591415719610859524),(1277,2150098844208105591415721020260358),(1279,8449581680390435315848),(1281,59380540940324),(1282,9335047906772287815708),(1283,604183654732200676539210301577),(1285,127007351972033),(1286,97867676246166),(1287,108312164229252),(1289,1044962122311188649),(1302,981901280825409620),(1308,981902380337037398),(1313,1008926177124515936),(1317,292763115253374996),(1322,9298028309044914290812),(1323,463922444504809545),(1325,104465954152598),(1326,6936804533563372576901),(1327,51682885672982),(1328,6383316631413488566420),(1329,9002880402216092672153),(1330,9335115479466718240918),(1331,1053969318747119752),(1332,1949907),(1333,626466878999079603339101806748),(1334,51682885394454),(1335,56826191963905616159858828),(1336,1013428127551529110),(1337,7969952822025367494789),(1338,270245118056046617),(1339,1067452076055625780),(1340,1067469668241670228),(1341,9297884160865784561694),(1342,833265447134036008),(1343,495453140528439366),(1344,139104597278908),(1345,8117540287063797440665),(1346,8117432151737090342976),(1347,869283249036984350),(1348,123709823844553),(1349,8006643616846426308648),(1350,1139516820946133145),(1351,3726535066004918345748),(1352,139102986444981),(1353,139102986346669),(1354,128658364006559),(1355,977365238222061640),(1356,118761685950614),(1357,977365238222078024),(1358,16778797215),(1359,16779108542),(1360,391848903789715464),(1361,869281597823434782),(1362,101166211129494),(1363,3837377677628765970468),(1364,101167016435862),(1365,8597047484457519939624),(1366,9335151507164830122180),(1367,8006751703236677795904),(1368,73753182891143743537709225),(1369,101715093749800),(1370,101709120864280),(1371,833265441161150488),(1372,73752777004220180550230217),(1373,8006751703237483102272),(1374,8006598580850152505374),(1375,139104597409980),(1376,118210990121095),(1377,1026943867390058592),(1378,75867068878839691840135316),(1379,689132662241525788),(1380,1053948428160475305),(1381,8117540287063462060180),(1382,869298094524932256),(1383,1013430875927609497),(1384,8006589573650897764380),(1385,139103590645948),(1386,139104663273524),(1387,262470492037476332793191841836),(1389,16040542380),(1390,9002970478057333629075),(1391,869299194305118377),(1392,968384434159108228),(1393,6936804533563641110676),(1394,129757942775983),(1395,1139538264442929327),(1396,106115221569686),(1397,869295894964723865),(1398,544742282195181600853513895964),(1399,1013430876867518665),(1400,855785095612776583),(1401,106114818711702),(1402,2150128559605231334346751075393563),(1403,1071984270032773325),(1404,1139548159443640477),(1405,5756073284763294662684),(1406,9335025395928627650708),(1407,101715093651496),(1408,833251703238492188),(1409,1053947328648847525),(1410,101715094102056),(1411,139101979771037),(1412,139102986346653),(1413,1139511872942481556),(1414,855785096015585430),(1415,1564844),(1416,6641553030194527731764),(1417,7895931627206777421888),(1418,8560158546095726952584),(1419,725165861937872960),(1420,725165861937872926),(1421,139102986403949),(1422,1139541563179573456),(1423,65289927187891973176606855),(1424,1139531666702352538),(1425,1139534415280079053),(1426,46733808001044),(1427,1013428677374107801),(1428,1139548159779184797),(1429,1071984268623323333),(1430,139104060407987),(1431,8560118007651766665352),(1432,8560158544446727987336),(1433,869299194036560032),(1434,1139538263033618601),(1435,7969862734086948462728),(1436,8560158546095726968968),(1437,7416460413525734768776),(1439,7969952819276588228756),(1440,65289410679057909577621637),(1441,8560320698775009566884),(1442,9003029041897000100018),(1443,45633759518740),(1444,711652310518341665),(1445,2072814),(1446,900803498021822473),(1447,1182079707477549035912689670677829907248103428),(1448,2150190453584585897409895756611588),(1449,1139539361270243502),(1450,2150183033198643116711202311913476),(1451,1139531116677685405),(1452,9002839869819446263869),(1453,1139539361270186141),(1454,3984965149814021595204),(1455,73753108901480723637256340),(1456,1126034062429536443),(1457,3837377660034230853670),(1458,8633932011591884415126),(1459,9335151503865624019122),(1460,414377900465627165),(1461,436895898602479645),(1462,68009493773195773224362132),(1463,8412616123095850721344),(1464,869299193499615293),(1466,130857454665901),(1467,76171108339870595209101516),(1468,16845750444),(1469,391830761847857160),(1470,1053948428026110109),(1471,454914145604223049),(1472,810733700538114069),(1473,8412616103304641421340),(1474,414377898519330836),(1475,869295895099048086),(1476,76171108339870595208839340),(1478,7010605009111549714582),(1479,184665178586136593),(1480,8412616116498780954676),(1481,83015275585556),(1482,9335178535360200933549),(1483,125906229469332),(1484,1098981675319500964),(1485,8634116660276118233255),(1486,1135034664748851407),(1487,1099002567986733203),(1488,3837251568591855493145),(1489,1053948428361834670),(1490,7084401004151520624668),(1491,990912328638914717),(1492,7379400237759766667285),(1493,9002839869819446468756),(1494,382835108740366361),(1495,756683907134595081),(1496,9335097462319832539309),(1497,864776896871931929),(1498,2150165700526935801809428260470790),(1499,16443621569),(1500,128655813943456),(1501,4543789653634645920312620712378516),(1502,436896994691325960),(1503,1126004373065261210),(1504,16980492478),(1505,328780366661976069),(1506,8560320698775009263749),(1507,12953493654),(1508,16779165855),(1509,238708374114467845),(1510,62870636653085369849487502),(1511,104465953898547),(1512,8449599696438547423365),(1513,1053948428026290336),(1514,81919790981202),(1515,53199193175658590463164552),(1516,113260906021007),(1517,3726625152843020312601),(1518,83018967040070),(1519,5111771392894879038909064716451988),(1520,130857454641328),(1521,113260906135695),(1522,3837251556495415623705),(1523,4058752127208035762198),(1524,562996688168656916),(1525,2515281263158786803703400460992540),(1526,8302007721203018006664),(1527,963857191877664901),(1528,262468981064678267941168398340),(1530,120411020517574),(1531,118761685827731),(1532,70729281750956954652770452),(1533,2048193),(1534,8302025724054104080400),(1535,869298644079460476),(1536,7822131103828367581207),(1537,68916151280401209981665300),(1538,58035228545009892223819799),(1539,70730462351584870983385245),(1540,109413756452999),(1541,3837386689776091471910),(1542,1071984270167023791),(1543,752161617890566242),(1544,995397782700515474),(1545,7969822193993922060423),(1546,604180027954741832651149353093),(1547,8633945522391034888349),(1548,1053948428026118301),(1549,8302025743848334500000),(1550,68915412937760300121620500),(1551,123709555335328),(1552,1013430327178428573),(1553,69520245219349387025907865),(1554,9224421502574499659954),(1555,7969822190145161576581),(1556,869295895099072672),(1557,8781442908838572581009),(1558,119989355976491107170304004),(1559,58828167282712),(1560,70730019589193056174588061),(1561,1040450275608019076),(1562,106115221569702),(1563,123709488275606),(1564,846777897163235461),(1565,126457259827241),(1566,139105000005820),(1567,262473817100029646078455365636),(1568,68010010282024888819695752),(1569,463918595878494230),(1570,9261364524271848161428),(1571,7969952822025031950489),(1572,15973769406),(1573,604184865318294815096062640276),(1574,968391031027835033),(1575,1067476821242126496),(1576,1135008823070654488),(1578,73752924623199418436657316),(1579,3837283095438514528273),(1580,9261364533069014925476),(1581,1040432680938946695),(1583,4058752127208035786790),(1584,7010550965916021211281),(1585,9224227821950992711814),(1586,9298023808193663434908),(1587,8449437547608159715461),(1588,16778772591),(1589,131403989008559),(1590,139100570402991),(1591,101167217893526),(1592,495453140528439334),(1593,869295894897623190),(1594,1053943480022565014),(1595,76472970796818191319736488),(1596,463926292795432998),(1598,12148007065),(1599,1139539361270268085),(1600,130854635815084),(1601,7859218307238809895077),(1602,65289853477490068022427795),(1603,14610298719827592028177),(1604,6494006103054195196039),(1605,562997787881611284),(1606,128655813746841),(1607,1139539361538744494),(1608,562996688168853533),(1609,1135011022027219100),(1610,1053943479821238422),(1611,15973466291),(1612,1071984270167023814),(1613,73752444949314401467441285),(1614,99516943638678),(1616,1556652),(1617,1013428127148458119),(1618,128654538801311),(1619,9298185943824139460677),(1620,125355601207437),(1621,382851052867067933),(1622,8302007721203017785480),(1623,14905446628855839596585),(1624,129757943226544),(1625,129757875667113),(1626,168797668211076184868447184044558125268996),(1627,122407650373614628820762655),(1628,70125667436395982534803588),(1629,73751264213560905203613829),(1630,9335178529859219923118),(1631,1026937276695650388),(1632,123709823844559),(1633,1026930678283706420),(1634,1135032463845720169),(1635,15503999145),(1636,869295894964854944),(1637,1139539361538703520),(1638,9002857885867424759941),(1639,4624934140076169162931527503552660),(1640,25390246441303524251942918),(1641,382843355748802580),(1642,2072766),(1643,563007134804648013),(1644,2048111),(1645,139102986404013),(1646,414377900465430553),(1648,123709823361169),(1651,869295895098876039),(1652,972895731106570441),(1653,1139528917520589001),(1654,8634058124478226407589),(1655,981897982156210240),(1656,3837377677628564643848),(1657,127006546526383),(1658,1139536613766406320),(1660,869298094323564692),(1663,1139539361538752701),(1664,328785314934104086),(1665,968379483134885918),(1666,7181320242),(1669,139104597016749),(1670,126459138875433),(1671,3837138962656105013265),(1672,139104127295679),(1673,2072735),(1674,869298093987979421),(1675,37480722203628425615786028),(1676,574468863582090649856797507720),(1677,3984965149810598518789),(1678,127008023158985),(1679,1639378441399271473),(1680,37480722140567033904218156),(1682,118211795820694),(1683,2072807),(1684,1139536613296603300),(1686,1139542110049312935),(1688,1581237),(1689,468430990793400358),(1690,1135025313731870844),(1692,7121298999746992775313),(1693,468430992672219143),(1694,139101106339870),(1695,105561438289950),(1696,468430992873758767),(1698,486445941273698340),(1699,8560118009301034016903),(1702,869298644079050780),(1703,139101174407316),(1705,1139544859096899772),(1706,139104597057724),(1707,127558852673712),(1708,1026875694917058584),(1709,486445941273698372),(1711,65289410611503914898604180),(1714,2072751),(1715,139101174235289),(1716,106115490054320),(1719,1135008822265348120),(1720,262463237744553761983627837444),(1721,3837377684775725842509),(1722,1892542),(1723,134702322122836),(1724,7121289988697568018516),(1726,127008761372873),(1727,126457260343401),(1728,19647221428669554555518988),(1729,3837283095438648746009),(1730,73751743860435318383739014),(1731,3837359656632179695633),(1732,1026940575633997924),(1733,3837377657284981891077),(1734,76170185763930494244798588),(1735,127558852591782),(1736,76468284715779237832204329),(1737,65893578449967793822720146),(1738,128655813984433),(1739,116561118240852),(1741,1556655),(1742,16913006689),(1743,1135044558003863582),(1745,1139530566183944256),(1746,9335047913926362136640),(1747,5111771402567281864138860839272596),(1748,2072783),(1749,70730204196258027646017668),(1751,16980492460),(1753,127558852821167),(1754,15503909065),(1755,118211795796118),(1756,50583642480708),(1757,15705055404),(1759,130857588760753),(1760,3837377671030823256069),(1761,468430992873914404),(1762,463926291520200745),(1763,604183655912936430039030988932),(1764,7084108205846123741208),(1765,16443564239),(1766,139103925870751),(1767,454892702778163205),(1768,887266306096152584),(1769,3837386660635610390535),(1770,11745460383),(1771,235),(1772,1139539361538760885),(1773,9261364504478491115668),(1774,15503704239),(1775,118211593429015),(1776,40546078726349731936860903593536077972),(1777,959376134184804486),(1778,70125667467949770584162437),(1779,574473094970082798742581878982),(1780,73752444949314404689027219),(1781,118761685852295),(1782,1031430430090764457),(1783,247610980104290664207699984388),(1784,16778772655),(1785,16980287693),(1786,121501739794452),(1788,604181540181999570305777287332),(1789,4612154448320548937801),(1790,1040432680939102358),(1791,1067478469435760772),(1792,215511728767022),(1793,127005942497455),(1794,127558852845766),(1795,855785096216961193),(1796,722988418740655753939327975428),(1797,454914145603756037),(1798,855741110718054438),(1799,981886983952621719),(1800,104465952989207),(1801,1013428677307343008),(1802,65289410719601851297374341),(1803,15504023750),(1804,16980418780),(1805,128658364178609),(1806,3837377677628094857224),(1808,1044961021591658672),(1810,139103522553886),(1811,138549740183592),(1812,7969822200040766210183),(1813,1067410293070250052),(1814,118761685926041),(1815,65288783476248604302254213),(1816,7785431306752970793092),(1817,76473782561670207231377428),(1819,855782345155928198),(1820,604183654732200676539210301572),(1821,9003002020299101733012),(1822,119688268305299409180672066),(1823,7859159753297432559764),(1824,58337681387912967379746973),(1825,9003056068993060610221),(1826,9003074085041173471396),(1827,972895731307823254),(1829,57430765635211376213024841),(1830,1139539361538703541),(1831,139101979844796),(1832,69520355926838725850808488),(1833,37480722203628425615786021),(1834,8412679160296561352741),(1836,9003002018649834405957),(1837,941309501624598536),(1838,128655209939116),(1839,463918595274121235),(1840,1035925232349929606),(1841,1062977070509400240),(1842,8449437547608159789189),(1843,454914145604149268),(1844,8302025742749292298392),(1846,123709488177312),(1847,869298094323605664),(1849,9224471042172816867506),(1850,9003002018649834406021),(1852,238708374383042582),(1853,1581231),(1854,8302025742199402438809),(1855,7084364959959796064320),(1856,123709823836361),(1858,123709823385745),(1861,1044962122311262409),(1862,4949484888639168088682494141178004),(1863,2048231),(1864,591805464962424588981524570308),(1865,1695934),(1866,7859141737249454194841),(1867,579414275993158908073238290580),(1868,382838957232504861),(1870,604186074354943536044875022504),(1871,1031425481885646996),(1872,70126147096801536703266948),(1874,9334921797191528063129),(1875,869295894494961817),(1876,65289115531152180200521876),(1877,65289410679062857111486612),(1878,88859885123832280323784710),(1879,1040455772629680294),(1881,8449478083853298245780),(1882,8449581680390569533588),(1883,88859885128367218314510342),(1884,1013430876397641885),(1885,9335178535360133603501),(1886,139103590424749),(1888,68010047216058627024666772),(1889,5839020054),(1890,9002984002601856114836),(1891,1040450275608510671),(1892,1076417492459208774),(1893,1013428677374107793),(1894,118761685926023),(1895,972895730904801415),(1896,328780366661992465),(1897,9298059812248247607377),(1898,8560262141533687939208),(1899,139105000005852),(1900,1013430876733251744),(1901,138003206561927),(1902,1013430876934512793),(1903,1013428677709660317),(1904,1013428677710028960),(1905,8449478080004202143892),(1906,1949855),(1907,178283313818643190094904737796),(1908,184665178586120209),(1909,8449599694788474871961),(1910,968373436022988947),(1911,9003002018649833898131),(1912,129757943226576),(1913,247607956756593339174915981316),(1914,1071986467646464175),(1916,8449581680389965119635),(1918,4058752127208774099017),(1919,120960977617050),(1920,14027448510),(1921,70126220906302428560302276),(1922,1013428677374386329),(1923,120411020517511),(1924,4058752127208975425609),(1926,16980418748),(1927,62871706577752443885592712),(1929,1139544861311647922),(1930,123709823819977),(1931,1062977069301235887),(1932,1049465172316979241),(1933,8486475169637500305608),(1934,1134975279308193816),(1935,120411020517526),(1937,118761685434515),(1938,98410317651988),(1939,9003074085041039106244),(1940,711647912471830561),(1941,8560302678878136598664),(1943,54429382639636),(1944,7969898764533436194951),(1945,118761685950617),(1947,201218077605927),(1948,92797499525532719041088924540588278242945100880592900),(1950,423386199231766547),(1951,9335065929974743187652),(1952,8560118005452407775367),(1953,65289410679062857581273238),(1954,68009493773195773224362134),(1955,8560320698224448217257),(1956,981897982155882520),(1957,262470492037476332790507159556),(1958,1139534415481462938),(1959,8634089656273023344775),(1961,76473782561669116780339374),(1962,238707824627228694),(1963,64382716354892530093203609),(1966,123709488152729),(1968,14497276051),(1969,57128534157826009028919432),(1970,3579060203602160377881),(1971,869295895099072681),(1973,972895731106496665),(1974,959366238378991749),(1976,262472306053458110236139733022),(1977,120410953269398),(1978,3837377684775725768740),(1980,1139510222869700741),(1981,70124486754712069675851909),(1982,64683767101067584267813015),(1984,8301827550826086908040),(1985,1393940871248812579427992966671942448186441732),(1986,139104597156028),(1987,2072639),(1988,9002961468658854166676),(1989,123709554950289),(1990,123709554892945),(1991,1031442526463664276),(1992,16980435134),(1993,1067469673342738564),(1994,76170960756910256521871532),(1995,130618134431408136),(1996,106115221495968),(1997,163423802254450952530827460612),(1998,10773348927599706152964),(1999,65289927187903518518485139),(2001,137451705589927),(2002,72240106916522971331068040),(2003,454892702778335252),(2004,7822122094977765023765),(2005,954848886466486293),(2006,9298028309044914290785),(2007,8744747577974843482260),(2008,99517547618454),(2009,7969961801733610045575),(2010,8707908163811694452869),(2012,391848903789715476),(2013,8560329705974398263431),(2014,163423802254450953630540414980),(2016,1031423832416788613),(2017,137454927298732),(2018,382841706011574301),(2019,17614096571487847391846150224063021060),(2021,534854177566896264415896928409),(2022,66498890031625530464845957),(2023,1008926177124515965),(2025,2150187984958800258232302042628102),(2026,968375086901149849),(2027,65894464024312463240667261),(2028,139625333820366856),(2029,382835107062530056),(2030,8486358059002610696360),(2031,549493036447842323),(2032,1139510222534156436),(2033,1013427028106674333),(2034,3394583752918373408805),(2035,104465954152614),(2036,468429893160902701),(2037,134702926594214),(2038,70125630574459423940616337),(2039,2150190453584401461496005454520324),(2041,2048159),(2042,1949759),(2043,968378385838686361),(2044,3837251556495415607321),(2046,2109625644049131934415444317880324),(2048,382843355748802585),(2049,454896551270432809),(2050,1035941177416278159),(2051,454910297112125460),(2052,3837283095438648614929),(2053,91816603738213),(2055,15052993570294320373764),(2056,3726625148993857298457),(2057,14905203422929881440260),(2059,144297005627753958997277645950011090026500),(2060,1892511),(2062,3837377684775725506565),(2063,3837283095438514528281),(2064,15089828501747556081668),(2065,104465752727702),(2066,869291496448458911),(2068,468430992672546863),(2070,2150158270771006118241827769647143),(2072,138553968263198),(2073,807168341448865030987638505513),(2076,427889798859579414),(2077,1012666085185398941849200246788),(2079,69521536464407450164109462),(2082,76472675473221492698374208),(2083,6567788573550717419548),(2087,441403896880578610),(2090,123709823377553),(2093,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968572 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a42d985af0811 0x11dc0af88c911aa 0x163c07880090002 0x17c430886130cc6) (w 0x5ac48d40f184f6 0xb7e2068a44836b 0x3c21b9c6bb0d86 0x3c603b80290176)) (q (w 0x276c1d4c6cf14a5 0x3ca078c0f100ee 0x3602079c1af02b6 0xadc1bb8caf15ea) (w 0x8475682e105ca 0x3cc4268027003e 0x225447886c5044e 0x2354455857117d6))) (q (q (w 0xafc78e41af8b1e 0x19cc13d81af0d86 0x3c468280770176 0x184430980290cc6) (w 0x232444441af8be2 0x11c2a2830b09d2 0x16cc2d7862f007e 0x11c31742b78002)) (q (w 0x222428880690616 0x415b88d516aa 0xeee0ed89c886ef 0xeac4ee43bf8756) (w 0xb8415981ff077e 0x213400d8027003e 0x23c413d86c501e6 0x6bc455857117d6)))) (q (q (q (w 0x198c308858f06ee 0x1dc0788d050c26 0x17c405d827b0052 0x26148228f1c8037) (w 0xddc0d7801b0d86 0x184c33186730b1e 0x9ec2f88d050c22 0x3c403b80290176)) (q (w 0x17c436586108037 0x244a00dc0290036 0x3ce0b180f182d6 0xeac6338bab18ea) (w 0x257c5268c510fda 0x1c9a0d7cdd713ba 0x22e4347869f1b52 0x3d2a0ffcdd713aa))) (q (q (w 0xefe36086c306ee 0x3ac44488950141 0x32dc1bb8b550143 0x1b043618025077e) (w 0x101e2e087b6877f 0x7fc08386cf035d 0x18ba204c107035e 0x9ec2f8886d040e)) (q (w 0x15044aa4207804a 0x23540508206881f 0x17c401284d906ee 0x9413d8b5504f6) (w 0x3a7c14184768143 0x29241fa80ef03b2 0x9ec188895b1a0a 0x1f5c38541d9820e))))) (q (q (q (q (w 0xdde0878bb48623 0x6c03b80bb0811 0x1af468989808813 0x252463e89828857) (w 0x10ac41c8d4f08f3 0x1af478e86bd020e 0xa405d801b0812 0x1e845a5401b80ee)) (q (w 0x10ae3a4870a8813 0x1296012834d0f39 0xffc13a8bf90979 0x1e1c15644a99bae) (w 0x10ae378842a8a83 0xc72241cdd70905 0x375c532431d9bae 0x16566eb88de8ad7))) (q (q (w 0x2e222e7cdd716bd 0x375c5ad45d19bae 0x112e6eb844a8c53 0x111a331cdd71745) (w 0x375c5bb44479bae 0x1aee6eb8c168d73 0x2ee2364cdd71529 0x375c58146d19bae)) (q (w 0x1c666eb8c8e8def 0x3292393cdd716a5 0x375c63f476d9bae 0x1e766eb8c748f23) (w 0x299a3e0cdd71929 0x375c00847f39bae 0x566eb80148023 0x373200bcdd7002d)))) (q (q (q (w 0x375c6df47f59bae 0x20266eb8cbc8fef 0x30c240acdd71b75 0x375c5fc483b9bae) (w 0x21c66eb8e4c90a3 0x2f4a43acdd71b29 0x375c6ec48799bae 0x22666eb8e1a9127)) (q (w 0x306244ecdd71995 0x375c6d5489f9bae 0x229e6eb8e5c914b 0x2df2456cdd71d2d) (w 0x375c64648af9bae 0x22ce6eb8f529163 0x3d3a45dcdd71591 0x375c67648bd9bae))) (q (q (w 0x23166eb8f949187 0x3f0a463cdd7180d 0x375c5cd48d39bae 0x237e6eb8cfe91ab) (w 0x6a470cdd716c9 0x21e2471c2d7100e 0x27cc4cb83ff04b6 0x1dc41a89dd12be)) (q (w 0xa435e88e3000e 0xeac55448e985ae 0x58c0da48eb9306 0x1dd4216889a91df) (w 0x21ac48487cd024a 0x222c44383210b0a 0xc2c17188811112 0x1444034862f008e)))))) (q (q (q (q (q (w 0x1f32034c4770012 0x2304464858502be 0x24012806909d2 0x1994050406988ee) (w 0x17c415b80690eca 0x6c03b8029000e 0x2032034c60d05ae 0x3bc31787cd0a7a)) (q (w 0x1c2f8820701d6 0x57e01282d700ee 0x3bc46085850f99 0x19940af8f8309d2) (w 0x1dc01485f10142 0xb5c00d800704f6 0x21b2050c069004a 0x276a0afc27b01d6))) (q (q (w 0x57c81c41d983b2 0x76401480690142 0xb5c0038077004a 0xfc18540698be2) (w 0x40cc050c62f008e 0x18ba103c4771f3a 0x2344103815f0a36 0x1b1447888f31106)) (q (w 0x1a42b1856509b2 0x1dc01480070be2 0x832034c02505ae 0x33e20e7c1cf03aa) (w 0xeb44e741d58cc6 0x81e4ea89471622 0x211c1a3820503aa 0xc844358125085a)))) (q (q (q (w 0xc2c17188811112 0x18bc28480430096 0x2423b815d0506 0x321c06b42b7820e) (w 0x217c421842d1dce 0x3ac10082091f7a 0x1fc45fd40d784f6 0x233437782050f9a)) (q (w 0x1424252851b01de 0x164c15b80d70c5e 0xefc2c484d90b22 0x76403486c30d82) (w 0x17c426b860d004a 0x23a400d802904f6 0x1a616b800700ee 0x22a444385b30141))) (q (q (w 0x4940ec886510d2 0x28613d80090002 0x57c31785b31ee1 0x16cc10140d784f6) (w 0x223c44a88ab1096 0xc00e80231d5a 0xe050827b01ae 0xffc3f681670b9d)) (q (w 0x276c524899513de 0xe083800312b6 0xfd43c28e65133d 0x35e4a489690756) (w 0x9ec7cd80ef0e29 0x740118eac81df 0x38f4448827f01de 0x28400186c3185e))))) (q (q (q (q (w 0x183c343865f0d06 0x1dc2f8801b00d2 0xb5c014800704f6 0xd84331400391d2) (w 0xffc13a84a90982 0xe843f68b5880d3 0x29244f7881b07fe 0x1d944ad89db1a0a)) (q (w 0x298c4bd40a18ebe 0x3be1d087ed0d0e 0x250206bc0d713d5 0x766543895504c6) (w 0x1c100cd3108f1 0x2c44196420385ae 0x1c10189471302 0x80e47482d700ee))) (q (q (w 0x3f045ef899f07d1 0x27ac1d583f50fda 0x30a47ee42099292 0x82213fc3ab0912) (w 0xefc26c82071a62 0x1c13d80770406 0x41c47182d70052 0x1a1c30781cd11d2)) (q (w 0x9d44ba42038be2 0x11844ba420784ce 0x214403488308413 0x24fa15bc20700d3) (w 0xfc410482b708c2 0x8266ac80d70fda 0x2fec26087db1845 0x2c441fc8489056f)))) (q (q (q (w 0x80c10489471392 0x41c16b8077000e 0xe47480030e2e 0x68c55d81531885) (w 0x3bc0504203835a 0x276c6828a4913de 0x1c2f8800312b6 0x6c08382d700ee)) (q (w 0x2fa406b400385ae 0x272400180070be2 0x238c4f982d700ee 0x35e20789d48143) (w 0x4d409c812915f5 0x267445340ef9272 0x824077893f0756 0x259a077cd5907e2))) (q (q (w 0x19cc07789471162 0x1c2f886111916 0x20d405082d700ee 0x444a640038006) (w 0xb5c001801a8143 0x3be63e89608007 0xb5c00d88370005 0x18bc1a590328007)) (q (w 0x2dc15c815d039e 0x3dc456b88cf1086 0x34c44f4401b91b2 0x2c441d640b793aa) (w 0x8120e7c9471722 0x57431785091a62 0x23647b888430572 0x135c5bf8cd704f6))))))) (q (q (q (q (q (q (w 0x2dc2f8860f039e 0x1dc01480030dea 0x802102c2d7000e 0x47c08782050d82) (w 0x2dc2f8860f039e 0xa400186f5106a 0x80616b800700ee 0xfc4171836f0981)) (q (w 0x11c01f848903b2 0x1b0c317847902be 0x183c0e782010b66 0x17c408f8835016e) (w 0xb5c0148077000e 0x20c2023c0030dea 0x8063c9815f8912 0x81616e8d31039d))) (q (q (w 0x20d405b8b7f0c1e 0x1dc00385f1008e 0x184400186f505ae 0x21644ba40478be2) (w 0x8264aa89d513d2 0x2e612780b90419 0x8c80e86ed1d59 0x8e0928001003a)) (q (w 0x27b45d28793087d 0x2c445fe424f83aa 0x3fd405c430b928e 0xc2c12783470f36) (w 0x65c58b83048173 0x172436f86e50cae 0x21fc29c80b918ae 0xdc47e98f7110c6)))) (q (q (q (w 0x3b431785090b66 0x189c304800901d6 0xa432f827b0be2 0x1bf437681070d06) (w 0x183440987050506 0x19cc33e86870412 0x1dc00186f5008e 0xd5a004c2d7000e)) (q (w 0x18bc734803f01a6 0x1b0c052824b03b2 0xb742d985af0b76 0xb6c454885d10fa) (w 0x3e6c432886910ce 0x1c141438009024a 0x182430688131a36 0x197c13d85f10c4e))) (q (q (w 0x1a1c10486830052 0x1bd402386730cfa 0xb5c00380770006 0x137410282088013) (w 0x1a1c2f880090c26 0x1bd402386730cfa 0xc16b800700ee 0x276c69889ee8013)) (q (w 0x2616b80770012 0x112c023cc6b11a5 0xf541e787cf08ba 0x25d41d583f5026a) (w 0x8a052c95513aa 0x22011c8671122 0x353c1dd4009906e 0x41c0878dc906f2))))) (q (q (q (q (w 0x1c03b85f10c22 0x34f205cc00905ae 0x34e78e89851a9e 0x31440ef8cf314a1) (w 0xeec4ee40ed9a9e 0x3b60c180ed024b 0x27244a48fe113e5 0x11dc15c828301da)) (q (w 0x1b0c36088d91086 0x2e4069c27b01a6 0x1dc01484e509c6 0x2400182d7000e) (w 0x183c2f88611020e 0x25741dd40b98be2 0x19cc35e867f1e3a 0x8161a889e881db))) (q (q (w 0x329c48986511c29 0xb640a4816b02c6 0x5260c183f104ea 0x27cc1fa879118ed) (w 0x47c06942099292 0x1a143098107021e 0x494104895d0292 0x3b433985f1040a)) (q (w 0xc37a80090172 0xb5c003802900ee 0x34e1bb86128173 0x244a076c8390171) (w 0x25f407482691682 0x19444ee8c510046 0x1424370402392be 0xae40ae8a510c5e)))) (q (q (q (w 0x8c087884d023f 0x194446c85711c52 0x288436186c10756 0x257c78e8a4518a2) (w 0x9ec03b802913ba 0x2dfc0768009000e 0x139426b8611020e 0x17c416b860f09c6)) (q (w 0x2eac45340238006 0x82636780228293 0x12ac21a84270035 0x249c4b3837d021e) (w 0x1b9c110827304d2 0x194466a84710bca 0x26144e786c30d82 0x8c10489d5128e))) (q (q (w 0xa4003827b00ee 0x2dfc30880ed0012 0x2e430784e309ca 0x6e00185f105ae) (w 0x2a4c011cb0f105d 0x43e4a3895f0ff6 0x2d040d381631225 0x32ba104c65104d2)) (q (w 0x114819820d08e6 0xae40ae88cf0c5e 0x7440eb8cb711b2 0x8244be868506ee) (w 0x17c451086511c52 0x2e4001800704f6 0x3b40048a450cbe 0x41c16b80290d86)))))) (q (q (q (q (q (w 0x315c742893c808b 0x2fac4be858d04d2 0x183402282db06ee 0x19cc001800704f6) (w 0x3b40048a450cbe 0x11616b80290d86 0x18bc048850917d9 0x210c074815b1226)) (q (w 0x2fb205cc65111b2 0x47c05c80851812 0x13942718ca70ca2 0xeac022861309ae) (w 0x3c745228c510d86 0xc37a827b0be2 0x6c339810f0cbe 0x1dc014800901da))) (q (q (w 0x2a22022c2d7000e 0x2a4c45340b98ca2 0x47e1fa80e98756 0x2762022c6cf0089) (w 0x75e6b986ed0f26 0x2e4416d83771839 0x75c5f580b9139e 0x27744c286c31696)) (q (w 0x17c4087804513aa 0x1bd4003827b00ee 0x19cc07680090006 0xb5c014801b0cbe) (w 0x1e00b89128007 0x176c2e988bd0022 0xa63cf8b4a8037 0x4400b8015122d)))) (q (q (q (w 0x1dc36789da808b 0x240018a5305ae 0xc05d89448007 0x1de41a895e8013) (w 0x265a05dc7d71055 0x1e6c33140ed906a 0x8261cd902483af 0xa6422887cf08f5)) (q (w 0x92e1d588a717f6 0xc55b89490012 0x114c1378e6e849f 0xb6613b8f8a850f) (w 0xf3a16dc3fd0495 0xc160838117174a 0xb24185c7511b1d 0xa6418286108643))) (q (q (w 0xfcc2f888a7062a 0x241278d310756 0x20d4508856c849f 0xcb608e8108860b) (w 0xc161278077060a 0xd2e55a81d91665 0x2e044c083f7115d 0x12241a58611023a)) (q (w 0xd2e00480030be2 0xbb43cc86911e91 0xd2a15ac955056a 0x1842182c305049e) (w 0x27244a4834b823a 0x25641598c7086a3 0x1f6c3c78531186a 0x2ad42448bfb1062))))) (q (q (q (q (w 0x17c41a880090006 0x12f41c0844686af 0xfdc1b8c4890982 0x2754207c26f077f) (w 0x1844213c11d1702 0xd4418286bd06ae 0x93e2f88009049e 0x265a182c0031c4d)) (q (w 0xc53e88351d4e 0x26fa182c24f060a 0x76443c406980d2 0xc53e830502fe) (w 0x100c7534305849e 0xc41a89c7132e 0x22bc4b24357849e 0x10b64bf89b10242))) (q (q (w 0x263c5b68b7f1311 0x5fc0ec839b15d6 0xc2f8842d020e 0xc161278357060a) (w 0x2dfc216c3ad1371 0xc2f88403137e 0x18420ecc17f03b2 0x17c41ab81d9060a)) (q (w 0x2dfc4f141d9849e 0x26cc2f88a7d16da 0x2dfa182c25d0006 0x48416e83578be2) (w 0x5fc08383051392 0x3674308898313d2 0x76612785f103b2 0x26fc13a8bd500d1)))) (q (q (q (w 0x12ea034c0030be2 0x2cc424185d103ae 0x75e1cd809b0eb6 0xc53e824b00d1) (w 0x130c228848285bb 0x120c25e43058982 0xc141c0838d0cc6 0x32444588964860b)) (q (w 0xc2f889c71362 0x2c446488206886b 0x25d221fc6bd0be2 0x2754308812106e2) (w 0x73c30744618be2 0x2dfc4b741cf8be2 0x17c446381cf0242 0x1304246839b0dea))) (q (q (w 0x41c5b684610736 0x10fc308846102fe 0x28820e7c6bd0be2 0x29140838b6d16fe) (w 0x200c1c6846c887f 0x9d421f861088c3 0x10d42f881cf148a 0x93c0ec86bd05ba)) (q (w 0x93c16e84350806 0x3caa0e7c1d90d7a 0x135c16ec09b0eb6 0x2dfc30789e31576) (w 0x14245ee443593d2 0x194404d8cad0352 0x26cc2f88434887f 0x186436f44358006)))))))) (q (q (q (q (q (q (q (w 0x11ce3ad85e51e56 0x76435e81cf0869 0x1fb462541cf849e 0x35320ecc2a10eae) (w 0x29344af8eb3022e 0x93e0048107106a 0x20d4508856d12bd 0x2582127c1cf049e)) (q (w 0x10d623e897504c6 0x45c51e8ee312e9 0x205223bc10712aa 0x255c23dceb308a2) (w 0x45c23d897688fb 0x11dc083828708fa 0x184412781cf0012 0xcb403b424f8be2))) (q (q (w 0x1ee43be848280ef 0xad41cd87571062 0x48449f895504de 0x189c3048957128e) (w 0x73c12780770012 0x5c00a80a0850f 0x1dc21382868143 0x1c3203bc24f0012)) (q (w 0x1d5c127c29d0efa 0x17c403b8610850f 0x29f441a806880ef 0x10b44df40698006) (w 0xe1c4bf86bd0416 0x2594133817f04f6 0x183c03489b10242 0xc2f889c70c22)))) (q (q (q (w 0x1af4076406980ee 0x9d423d8a3c81db 0x3b215ac40310f2 0xe6c15a80ed95d6) (w 0x3b215ac1070806 0x48410340ed8806 0x1224260432d9622 0xe6c076832d084f)) (q (w 0x1dc03482b50806 0x1df43874069839e 0x3b63ab829d00ef 0x1a62f880690c21) (w 0xc4d98107172d 0x1a44f585f106a2 0xad62f88611039e 0x2aa4196c7db105d))) (q (q (w 0x119a216c1670936 0x6e410c81f1082a 0x20c0a989110162 0x80c621808f012a) (w 0x94417686c913da 0x48410589691306 0x76421f89c913c6 0x27a408389df0be2)) (q (w 0x183c55a84d701da 0x27ac00189b30be2 0x73c15a8d9d02fe 0x2c3c650406980d2) (w 0x96471b821c8163 0x26bc0b3849b1552 0x17c403486108373 0x22ea0e7c1db00d3))))) (q (q (q (q (w 0x2bac56681d98892 0x80e201898104b6 0x96622a889315bd 0xad6008801711f9) (w 0x112424188bb0981 0x9d4233cacd08b2 0x45c585896888ef 0x17c41a88949020e)) (q (w 0x11f64ef856c88f7 0x26cc23e83f308f5 0x17c41a889490006 0x2ca466e896888f7) (w 0x25241a8847b13d2 0x1a40e787fb0be2 0x11f624e8d9a88f7 0x9440dc44a58e4e))) (q (q (w 0x2724090896909d3 0xc4d981070fea 0x2ad44c185f10c22 0x73c03480030d7a) (w 0x15fa28dc47b02fe 0x26cc298c7e90f22 0x2d2a2b2c1070006 0x15b637288250f4e)) (q (w 0x16162b684630045 0x4844b4893b162e 0x27a43fd85651392 0x1a423d85f10c22) (w 0x11ec1fd81cf0a36 0x1a600181cf1366 0x10841f382111ef9 0x73e470831d0762)))) (q (q (q (w 0x18ba23dcd3b1d6d 0x2228dc84d0086 0x1a22b2c3f507e6 0x146c55045939072) (w 0x146e2f8810d02ae 0x1e0088015000d 0x15c2306c6511abd 0x2752332cf710a36)) (q (w 0x1a2364c955023a 0x112c52e46ef906e 0x5d40b882c11226 0xeac24d8aa907ce) (w 0x1b0c36086648e0b 0x138c4be8705132e 0x18443078e0b022e 0x271c2c980690be2))) (q (q (w 0x15943778a110006 0xf3c19f88a68ccb 0x58c489829f0076 0x19441d58e290352) (w 0x194404d84730136 0xc4e384d7194e 0xc8452847158aca 0x32b23afc5090a1e)) (q (w 0x183a3b2c6510136 0x1bd4332895f0e2a 0x164c3778a450be2 0x29345ea8b968ccb) (w 0x1bbc4e385f10cca 0x82c51046658006 0x9a40dc8b6d132e 0x4844af8d6f12fa)))))) (q (q (q (q (q (w 0x18443078107023a 0x2844522866513ba 0x17c42c986ef138e 0x90c49045938006) (w 0x1d5c3bc870e8ccb 0x184408381488ddf 0x1c56288862e8293 0x11ca16ec65105b9)) (q (w 0x1fec02344738ca2 0x1fa42f881488eeb 0x164c0a4c5650756 0x24fc09089468f0b) (w 0x10f44ba47919702 0x18a4412443d9632 0x6243c886a30feb 0x2c3c0ab822d0f02))) (q (q (w 0x201c4ea8985128e 0x18a466d480d8932 0x1b24351884b961e 0x335424c86110f22) (w 0x2e4430748598be2 0x398a42ec6f50be2 0xe4442e885f8eb6 0x27540ff8b0f0f02)) (q (w 0x217640380031362 0x2c044b2843f12dd 0x402c180486384d2 0x1d6c1c88a3f147a) (w 0x2c3c3c9809b06fe 0x218c4df8a1907f6 0x9ec2f8843d0416 0x2d2c3c78cd502fe)))) (q (q (q (w 0x219626b8121020e 0x2c1c41286971485 0x2c3c3cc86290f02 0xafa433c49912ea) (w 0x201c197818116fe 0x29fc28b800a8303 0x2874502823309c6 0x1b041058793075a)) (q (w 0x48443288670302 0x1e3c42e86110c1e 0x17c46898b4b19aa 0x21640bf827b0006) (w 0x1a42c987851072 0x606314856c80d3 0x1a2105ca9111cd 0x1c144be42bf8d96))) (q (q (w 0x1dd4393432f932e 0x15b641b894889c7 0x2db22c9c4e50c25 0x271c5228a210802) (w 0x26a422988ac8d83 0x24447e46cb826a 0x1e1641b89e88eeb 0xc1442cc83712d1)) (q (w 0x278c55d8a8890bb 0xb243908a3e90cb 0x16cc2dc83e70566 0x28044c78f710936) (w 0x3ee408d851a90d3 0x21a43618571016e 0xeac034865f0d06 0xc4df8a010aca))))) (q (q (q (q (w 0x21a205bc2bf12aa 0x41c4ba8fb90d0a 0x291410285311612 0x197c3398955016e) (w 0x26fc2b283ab00d2 0x1e7205bc2bf0006 0x81614c829f11de 0x1fa45cc845f09c5)) (q (w 0x8140528687148a 0xc4df80b702fe 0x15941d582bf00d2 0x2de4ce8856814b) (w 0x259409a8269114e 0x15941d580030012 0x146e41b891089c7 0xa645878047039d))) (q (q (w 0xeac2bf83cf0f9e 0x215e5878e06808f 0x21a61d5845d174a 0x2c3c14c839105f1) (w 0xb1c1f583e7009a 0x2974023812d1222 0x21ae1d5862710d2 0x11c22e88570895)) (q (w 0x159443540478756 0x1a4339868709c6 0x215e41b80a504de 0x3f41f382c71221) (w 0xf3c19d879d161e 0x29741d581fb03ea 0x216442b8e6890d7 0x29434384e305b6)))) (q (q (q (w 0x182431380690ce6 0x2c3c2258ae290af 0x3f40fa486d8932 0xb1c160817d0896) (w 0xeac436902307ce 0x21a6434886a90fb 0x4d413486cb106e 0x3d8c1e746cb8aca)) (q (w 0x64c587829910d7 0x221e1d588b507ce 0x2162445c2c71169 0x23c435485984ea) (w 0x5ac445486b8532 0x1b2c42c885c9123 0x19cc34384e310ae 0x138e052856500d2))) (q (q (w 0xc4e3811f0011 0x41c023887c8d97 0xcbc16d89f31f72 0x189c0e68b090e0a) (w 0xcbe074897c808f 0x265c0c481531551 0xb6c382c9f31f72 0x1c1216dc3ab0442)) (q (w 0xb6c18289f30472 0x11c197811701d2 0x1b2c2b283ab021e 0x43e1f2882e808f) (w 0xb6e04d86510351 0x43c16d8c791441 0x221c15982c914a2 0x9d4134856508d6))))))) (q (q (q (q (q (q (w 0x244a087c17f035e 0x4a409c81911116 0x47c36583ab021e 0x19cc05284e3008e) (w 0x21ac48940a580d2 0x22d41f38163161e 0x31e4528410f8756 0x43c197c2b30592)) (q (w 0xc0d789af0d82 0x244a087c56502fe 0x43c09481391122 0x1b2c023811f014a) (w 0x19cc15f83ab09c6 0x18c0c6404780d2 0x15c408d810d109a 0x272436181571f72))) (q (q (w 0x9b41378981124e 0x39a44e5822104ae 0x19cc3138609128e 0x1a0c15f89d50cbe) (w 0x11c034868712ce 0x18c458880480c7 0x11c034868712ce 0x1fec406882e80c7)) (q (w 0x574059820c814b 0x273a059c37703a2 0xe440598c1d10be 0xc4d889cb0f02) (w 0x249c059c9dd0fca 0x884134827312ce 0x1fec2c2410f8d86 0x14fc2888376823f)))) (q (q (q (w 0x2ff20e8c5f10c26 0x47c4b382270166 0x2c3c45980a5021e 0x1b0c41784710932) (w 0x277409289850ff6 0x11c15f89d500c6 0x1e12023c0690ce6 0x8840c48157086a)) (q (w 0x1394021807880c7 0x18bc0c5822b09ba 0x21540ab81890d9a 0x19f432f8e3d1ee2) (w 0x2962f886130d06 0x283438d82c9147d 0x10cc1e183a10f92 0x263c0a983bf13d2))) (q (q (w 0x16cc2dc86c30c5e 0x25543648063014a 0x280402383b70be2 0x1a1c4ba8003137e) (w 0x2c5a031c0690cfa 0x5ac57840b3906e 0x49c099891a821f 0x26fc2018370841b)) (q (w 0x25d403180b30006 0x1e14034867d0d0e 0xc72031c0690cfa 0xbf4059c3850722) (w 0xdcc5f543778eb6 0x17c4309858f0cbe 0x55c7aa43739402 0x1b241b982df09c7))))) (q (q (q (q (w 0xedc03482bf12aa 0x265a16fc063008e 0x271c6b789c70372 0x109479c437382fe) (w 0x1bb442183a50786 0x244a2c2c61309ca 0xdcc08783b30266 0x59c128849b1552)) (q (w 0x5fc4e389971ade 0xdce1fd84e884a3 0x8cc6b98e8f0901 0x19cc2f88beb0ff6) (w 0x5fc13d80690cbe 0x18c522840d0d86 0x2b5a240c2df057e 0x28fc25583a31a82))) (q (q (w 0x1e4c2388fc501b6 0x38645a58cd5147a 0x76c4f48431044e 0x1b0c24081210d0a) (w 0x1a432f8673081a 0xb7c0bf827b008e 0x18e03182bf148a 0x163c47b80050c25)) (q (w 0xafe32f8f710d8a 0x39a412b826f1305 0x19cc313860905bf 0x2fea206c06900c6) (w 0xfdc55484818fb6 0x54c206896112d2 0x16cc00485f10c5e 0x1a432f86831ee2)))) (q (q (q (w 0x103641b80630d8e 0x9ec26388172001 0x10360238069081a 0xe8c06a83230881) (w 0xf1c45b887f049a 0x84476818f078a 0x16ec065801f004e 0x415f86130b5e)) (q (w 0x1a42f8811d196a 0x8603186c7008e 0xd6a065c18512bd 0x10bc4468847057a) (w 0xe8c38d84a30942 0x16cc2dd85b911ca 0x63c1e28f2f078e 0x9c0008beb0d12))) (q (q (w 0x8465a858f003e 0x32c08e878b0c26 0x197c00185f1081a 0x18c363804700d2) (w 0x24fc20789488003 0x2942c98cb48043 0x4740ab8ec30d9a 0x11c03480030be2)) (q (w 0x29636180630d8e 0x405288370041 0x212a06ac0630012 0x3544af8cd50932) (w 0x19cc00080a5127e 0x83c53d400180d2 0x2942052ce690d8e 0x20c413c87931a26)))))) (q (q (q (q (q (w 0x33c25584711cd2 0xca44fb80a306ea 0x216c43b81b703ba 0x1f24013871b1086) (w 0x3f1411c8827078e 0x554052849f0862 0x16cc2dc862f02b2 0x32c3c586131ee2)) (q (w 0x19cc2f886270c12 0x73403186c70cbe 0x1a1434380470242 0x2522051c0690002) (w 0x622065c95f03b6 0x29fa067c1570446 0x255c4ac85850a2e 0x2d2c3c78e191d1e))) (q (q (w 0x257c06588d90ff6 0x28c36180cf04f6 0x409086870d0a 0x1a432f86730be2) (w 0x22c44d94001808e 0x4cc48840a392ca 0x126c1b9810f024e 0x2582065c3bf1306)) (q (w 0x10f405180cb085a 0x25a2065cab30d8e 0x278a06ac27504d2 0x145b6815d0e2a) (w 0x5fc13d85f1020e 0x2b3c0768b6e800b 0x17c430984d70162 0x49e06a80030146)))) (q (q (q (w 0x4ce55d8f4313c5 0x19cc1df8005024d 0xc05180cb1566 0x1184260400581aa) (w 0x49e2448acd17f6 0x1a0c2b8800512d2 0xedc034865f100e 0x2acc0bf827b008e)) (q (w 0xc05180cb0d86 0x16031800101aa 0x76c065c11f12d1 0x19cc06a800506f2) (w 0x40bf806300d2 0x331c7848978800b 0x41c3e8823310c6 0x184c3c784991166))) (q (q (w 0x163c3fd8b4b19aa 0x1b0c41b8beb12fa 0x17c4134843d12ca 0x1b1c32f86730006) (w 0x120c2c17f04f6 0x57438a41b7906e 0xf0c26f856e83bb 0x17c40ee800b0c26)) (q (w 0x2e13d86c30ae2 0x271a0eec11f04a1 0x47c510420f823e 0x14fc08f875e8467) (w 0x83c1fd8b6d0466 0x162c2c78613020e 0x6dc0ee86c317d6 0x197c33980030be2))))) (q (q (q (q (w 0x6140bf827b0d8e 0x1a40318001000a 0x2aa40838f24836f 0x25e20dcc1670372) (w 0x1f944bb8f091d1e 0x1e3c24c8ad11166 0x1fec5a58cd50dc6 0x6140db883712fa)) (q (w 0x1b1c0348673000a 0x2192002c00100c6 0x300a0c2c2750d8e 0x22cc3f281850a72) (w 0x27cc3fd882f0932 0x11c09086730be2 0x9d403480050d0e 0x26e20c2c00100c6))) (q (q (w 0xc4bf800b0172 0x159a05cc43102fe 0x3dc42d985b90e36 0x5fc13d86c7132e) (w 0x11cc21f41b784ba 0xdd449783fb0136 0x36c56b84750956 0x1b0c0058b550dea)) (q (w 0xe8c01380b9036e 0x32ac7e283c70f92 0x97413981850862 0x197c33985f10442) (w 0x40bf827b00c6 0x1a1434380470242 0x25fa0c2c069000a 0x265a0dbc9c71a26)))) (q (q (q (w 0x2acc69f889d085a 0x83e0ed89b283bb 0x49c4f94233938e 0x1f945b781d0824f) (w 0x194455d85c91166 0x335437186e50932 0x8cc09387fb03b6 0xc55981dd0d86)) (q (w 0x18c36383b70ce6 0x734000817f04f6 0x1a40028687008e 0x344c05c4127830a) (w 0x264a05cc003138e 0x18bc38d81531bfa 0x7467b885b30b72 0x145c5a587931439))) (q (q (w 0x574328862f1442 0x2c46c88430dc6 0xfec0dc81d10d86 0x1f241d280270172) (w 0x32ac7e283c70742 0x1a140c281270862 0x9ec00281210d0e 0x19cc2f8800102fe)) (q (w 0x1b1c02380690cbe 0x124418e400180c6 0x7648124005892e 0x11e3f4857e8017) (w 0x2f1c031c15314bd 0x252205cc9f300d3 0x96447541278306 0x2405c8a5f02a6))))))))) (q (q (q (q (q (q (q (q (w 0x2e641a8125106a 0x17c42b283f706a1 0x353456f41858012 0x6e64be89f310da) (w 0x11e0dc899b008d 0x61405c815714bd 0x2e641c8835024e 0x30120c2cfad13e5)) (q (w 0x119c4ee41b9978e 0x5f407a804683a3 0x2f1c12a8c35058e 0x82c4f9897d0756) (w 0x19f433980090c4e 0x2e433e81250cfe 0x15941fb89c883b3 0x19cc105818483bb))) (q (q (w 0x27220c2c67f0cfa 0x7740ec818503a2 0x20e405c867d0012 0xe340e740b98002) (w 0x61624484bb0702 0x61422c806311c1 0x189c4af84890ff6 0xd2c55a895f08ce)) (q (w 0xc2f88351106a 0x6120e7c3b70012 0x24fc3fd889d08b6 0x25e20ecc94912be) (w 0x82e55182550fe6 0x2d3c10587f313d9 0x8840c78061003e 0x82e2f8815902ae)))) (q (q (q (w 0x238445d8e4112f9 0x12241f483b108ce 0x27b40138b4e8467 0x2a941d082c9175a) (w 0x82c1198983180a 0x55c0ac878b0c26 0x76408e8a5f02a6 0x19d400485f10c4e)) (q (w 0x73c33d867f0cfa 0x27b20ecc0010172 0x2aac3a984e5169e 0x24a2105c9e30be2) (w 0x18404c818f048a 0xfdc4f1820b0aba 0x18ac26b834d0a12 0x5640aa878b0c26))) (q (q (w 0x76455a8a5f023a 0x17c40e786750cf6 0x195400480010006 0x2e436386090c4e) (w 0x1a44d940b99072 0x259a034c0031362 0x372402389dd1d4a 0x96423c404782fe)) (q (w 0x80c4e441cf82fe 0x73e0bf8f1d039e 0x27747698b9703ad 0xe6c46f84ba83af) (w 0x9c40eb81d98912 0x27cc29889c883af 0x74618281d08407 0x80c11486d503ae))))) (q (q (q (q (w 0xc55a8107008e 0x75e0bf883500d2 0x1842105cbc713b9 0x17c441a81cf03ae) (w 0x1a40bf8003156a 0x11c57681d0839f 0x19f433f817f1b92 0x2ad403481cf0ce6)) (q (w 0x25f2023c17f0006 0x99c44f41cf83b2 0x20aa0e7c835039e 0x75e29b81d18b82) (w 0x69c02787750ca5 0x41c4b282670346 0xfb41d9861116d6 0x18244d9848915e6))) (q (q (w 0x2ad436385f10c4e 0x73a0ecc17f0006 0x2382119c5f116d6 0x295c4f1424d961e) (w 0x33ba128c5f10eb6 0x15ac58382558d2e 0x34f215ec78108c6 0x1b5415e89690452)) (q (w 0x2cd43dc85c90b7e 0x1e0465989ed04a2 0x8cc4f9824d0722 0x297c0a981d9106a) (w 0x7660bf8003156a 0x26cc4e38a8d12c9 0x73a119c17f156a 0xc119817f156a)))) (q (q (q (w 0x9463c0856a839f 0x93215ec75b0ab9 0x1e6c3fa42bf84a2 0xafa194c7a70647) (w 0x73c4f9896900c6 0x19cc33e867f0466 0xc55a804703b2 0xc9c3e6404782fe)) (q (w 0xf0c6e7884d0df2 0x11a0e7c613078a 0x62023c0b90002 0x2e60088017002a) (w 0xc7463883b113e1 0x3e443c7879b1386 0x9444e08b0f1b5e 0xce441241d99c32))) (q (q (w 0x1d6c1c887810606 0x11e41c80468467 0x2c3a15fc02112a9 0x452f432796ea) (w 0x54c1d581b886a3 0x6e60a98bc71292 0x55c244832d042d 0x54c0dc89471392)) (q (w 0x6e600481dd06a2 0xb0413a820503a9 0x7561d58c35060a 0x2e5c16d8b6f0c1d) (w 0x24420eecbc70be2 0x27a40ee81290272 0x54c45a8bc7058e 0x21cc03483ab14be)))))) (q (q (q (q (q (w 0x3e644e441dd8006 0xc43980691622 0x7540c88304842f 0x4d443441d5978e) (w 0x15a2182c1cd162e 0x25a434382031cfe 0x77433981d5060a 0xc4398069042e)) (q (w 0x7563d08bc080d3 0x7763f487271045 0x1a40dc42038ff6 0x257a034c0470002) (w 0x14c40dcc99702ae 0x2f540a983ab1552 0x242f8883714be 0x246210bc00100d2))) (q (q (w 0xc1649f812d027e 0x9345548a930371 0x20dc52f81530756 0x1a400082170ce6) (w 0x55c18941b98012 0x6e44a38a5f042f 0x251a0dcc0690002 0x6e452f8565042e)) (q (w 0x222a0dcc0690002 0x117c1e842178756 0x10041d5879d040a 0x297c0a983138fd2) (w 0xcb600189bf148a 0xd465cb8531194d 0x5260018149138d 0x183a1adc75f1441)))) (q (q (q (w 0x2bfc16d85f106a2 0x5245ea81530006 0x20dc1968a5f0be2 0x402380690372) (w 0x17c45bf81fe8293 0xb6a196c9cf13ba 0x297c0a9832d17aa 0xc4d885f115fe)) (q (w 0x6e441b814913aa 0x526000804700d2 0x3de41ea80f50369 0x10041d582050626) (w 0xc4df8a450fd2 0x31bc4598a5a836b 0x297c3fd87e902a6 0x252a102c003138e))) (q (q (w 0x1d6c3de431398d2 0xb1c489432d8bca 0x32741978a2086a3 0x8120d7c17f035e) (w 0x81416d81af0a62 0x6d452f81530ce6 0x11c03488370292 0xc0dc8aff0002)) (q (w 0x3a41a88c9c835f 0x54c0d781290272 0xc57f820514be 0x6e441b81490ce6) (w 0x8ca074c00100d2 0xd3406941af8136 0x34e33c85f10a16 0x6bc4ec8c79139d))))) (q (q (q (q (w 0x2cb465983eb0566 0x9343c083911172 0x277400189b115fe 0x19cc0748a5f02a6) (w 0x1a40dc88370292 0x38f453d40698002 0x9c54084b91086 0xf0c1e285150846)) (q (w 0xe341d087d5147e 0xbcc1268aa90592 0x26fc50089e907ee 0x184c1a586730006) (w 0x3a64c7849b0be2 0x143c0a4c0270611 0xe8451f83c5039e 0x28045528aa90592))) (q (q (w 0x73a0dac5f10c26 0x1d641f78a3d0742 0x24d20dcca0105e2 0x18404c818f0486) (w 0x184c26b81b90aba 0x28fc3a68a3c8133 0x6e650c850f09ba 0x3a441b81b50132)) (q (w 0x18ac4c785090936 0x55c0ac81550c26 0x1b241a58a5f02a6 0x189c304865512aa) (w 0x1a41db80010be2 0x2660238003137e 0x81c4ba820d1775 0x17c464840e98806)))) (q (q (q (w 0x291422c84ba836b 0x43c1c680e9036a 0x189c3048489049a 0xc4df89e90806) (w 0x1d6c18640e980c6 0x1a5c5bf8a431432 0xe445838a3d0ce6 0x25d42318c3d04a2)) (q (w 0x9343fd85f10242 0xc4df83fb02a6 0xf140e78148821f 0x9320a4c6130c22) (w 0x19cc1fd8153035e 0x20dc522810f0c22 0x297c00189bf0be2 0x1a4023809901d2))) (q (q (w 0x43c30981b90002 0x29142848003137e 0x297c2f8862b106e 0x1a404c800101d2) (w 0x4840104099808e 0x1be43e64021823a 0x3a61e183c51022 0x43e0a98ae91809)) (q (w 0xf1407480270ff1 0x25a2074c4c90786 0x189c30483f705be 0x55c07483a1021e) (w 0x11c6488677057e 0x297c30986110ce6 0x2401085f10002 0x292074c0690132))))))) (q (q (q (q (q (q (w 0x189c15f80a582ae 0x34c1d08148835f 0x1242648155021e 0x612087c5f10c22) (w 0x257c3fd846708b2 0x189c126810f1292 0x2ad2087c1530042 0x3a40d7810f014a)) (q (w 0x189c30486110ce6 0x297c02380030be2 0x26400480210002 0x42f8862b00d2) (w 0x25ac35182508043 0xedc08e879112be 0x297c41b81530132 0x29603480210002))) (q (q (w 0xacc164871d12b1 0x2c3c6d783ef0f1e 0x3a612887c90742 0x73c2118ad312ad) (w 0x1844339878b0786 0x1d4c6c7410f92be 0x236428a89590592 0xf1c4a780271086)) (q (w 0x24fc218867901a6 0x257c0f2810f01d2 0x14243c581530012 0x297c31588370092) (w 0x18442c786730002 0x842f880a50c26 0xbbc2ad40e980d2 0x6c5548a0d05e2)))) (q (q (q (w 0x1e2c0a48a210742 0x294200dc61309ae 0x143c087cca70e9a 0x8640de801b0a72) (w 0x25f44cb82570936 0x6e2f886130a12 0xacc164871d1325 0x2c3c6d783ef0f1e)) (q (w 0x5243c087c90742 0x1d3471241498f16 0x52428784dd1326 0x6c68989610ad6) (w 0x12428481530012 0x19cc309862b106e 0x5540ab85f10c22 0x8405280e914be))) (q (q (w 0x6e00080690132 0xbc41648d191439 0x12ac23883e907de 0x214c450807906ea) (w 0x21044248b4f01b6 0x63c0138061099a 0x8e41d083a3078e 0x3f14218867901a6)) (q (w 0x135c07481550036 0x29430886130b1e 0x2400186270c12 0x124284878b02a6) (w 0x8452f85f10c56 0x278a004c00100d2 0x25e200dc96f077e 0x35643a689ed1162))))) (q (q (q (q (w 0x14444218e3d16fe 0x17c4284850f0a16 0x6c315817f04f6 0x17c455980a316da) (w 0x44408380010006 0x1a409080d50246 0x37f200dc0990012 0x24ec06540218766)) (q (w 0x5fc5598379113a 0x10240c0407981aa 0x48400d8078814b 0x26403480470006) (w 0x135c076401b8012 0xefc2f886131806 0x1302065c0d50146 0x32a074c489071a))) (q (q (w 0x3a409989690a72 0x3540518063049a 0x17c464880031566 0x26403480470002) (w 0x2272051c01b0012 0x2acc4d989c704ea 0x1d943f981d68197 0x182404d82db029e)) (q (w 0x1fec0018ab30c4e 0x19cc3f289a68223 0x33ba0a4c6111806 0x4440a4414f8f3e) (w 0x27cc3fd8063049a 0x32c55985f104ea 0x14e40a440638006 0x3a44f981330ff6)))) (q (q (q (w 0x18c52f8153049a 0x2acc03c81cd0196 0x6c05180030be2 0x1a41db80470002) (w 0x76200dc0090132 0x18e4e389650d46 0x25bc287832112f1 0x14241348b0105b6)) (q (w 0x1a8c7d7856a80f3 0xecc6fe89788147 0x28c4b780190a1e 0x9340d1808f06b6) (w 0x1e430683fb135e 0x20dc0a9800300c6 0x1ee2031c121020e 0x1e63a887930722))) (q (q (w 0x18aa051c6a30149 0x452f85f100c6 0x1a404c80090036 0x22841ba80d880c7) (w 0x36c03d85ad0b6e 0x210c184885311b2 0xf1c01388411092 0x10c433c80d30746)) (q (w 0x2594492815b1f8a 0x163c024827b036e 0x1ee2f886130c22 0x25f406882dd1705) (w 0x184c26b86110ce6 0x24ba052c2690be2 0x199c255837505ba 0x210c18480db1142)))))) (q (q (q (q (q (w 0x1adc1a680271092 0x19e41d283a3078e 0x1ec0528fc50862 0xc110826904e6) (w 0x20dc024817f04f6 0x17c430984d70c22 0x32e00a82b4814b 0x19cc0a981d912c9)) (q (w 0xc4e380630c22 0x452f85f1106e 0x19442ac40d98036 0x1ec4dc80970bce) (w 0x3640e6822701a6 0x9ec00181b702b6 0x20dc024850902fe 0x18c30984d70c22))) (q (q (w 0x452f85f10c56 0x1a404c80090036 0x35bc7a28a2080f7 0x1844339811f02fe) (w 0x2b3c4b781530be2 0x34e2f886110ce6 0x1adc712842315a5 0x291a06cc67304f6)) (q (w 0x31b46fe88b30fca 0xe843fd83fb07d2 0x56c424827d0f9a 0x2fac330810f01b2) (w 0x143c28584dd09be 0x5fc13d80d30a72 0x19cc024850902a6 0x17c430986110b1e)))) (q (q (q (w 0xfec6fe8a1c81a7 0x210c56788d90a2a 0xe941e3834d004e 0x3f1421886790742) (w 0x9ec052807b01a6 0x20dc024815302fe 0x240008a5f0c56 0x163c33980470132)) (q (w 0x17c403186130c22 0x3bca000c0690036 0x322a004c027085e 0xeac6fe401b822e) (w 0x1d6c748832c808f 0x2c56640638736 0x22ec181400b84c6 0x1a61508ded0eb2))) (q (q (w 0x1ee161808305f1 0x246a04cc4df1f8d 0x2132052c17102ea 0x1b92069c10d0236) (w 0x2e3418e40d98bae 0x1f9418840e9800a 0x43e76b87570ef2 0x278c5108ea512dd)) (q (w 0xb2438e8a4e8223 0x4ce3b187610566 0x92c4f788370751 0x276c2b28003138a) (w 0x9a408f41498002 0x20dc5208a530d46 0x99c1b8411f9072 0x25ec08f89ef02ab))))) (q (q (q (q (w 0x47e08e812112b6 0x256c26b82dd143d 0x293c7dc86131dfa 0x1fec6898e8f132a) (w 0x20e441b8a4114a6 0xc4e287630ec2 0x30d20adc0010be2 0x2fec3ed89ef0266)) (q (w 0x271408f815b13de 0x47e00081490006 0x256c4f7811d02b5 0x52408f8b0507ee) (w 0x60018001138a 0xbe4001c333161d 0x13c42ac411f87ce 0x3d9c33141338bb6))) (q (q (w 0x14dc2ad41498756 0x6be3cb872a82b7 0x6d618e8b790929 0x1c320dbcb7516f1) (w 0xc720dcc7790eae 0x20c48941cf8f0e 0x112c1e741d7811e 0xdc7c941d9826a)) (q (w 0x5a0f2c7110e1a 0x1db2102c6910d42 0x13bc387420d9baa 0x1e6c2e842338ef6) (w 0x282125c44708ae 0x14da128c68f0d3e 0x9ce2ae85610b7a 0x2b5a13dcc0909a1)))) (q (q (q (w 0x184a13ec6830cee 0x125c1f742b58df2 0xb0e2ee87be857f 0x130a16dc77d0f7d) (w 0xa5216fc267088e 0xbc61e183c5085e 0xbce1c783830639 0x4741e180091759)) (q (w 0x3b5c3eb81b88013 0x2cc78b41b98fca 0xc72188c44f0c52 0xfbc3ef83b1035e) (w 0x177c4614321800a 0x29ac08787fd0bae 0x612087ced70372 0x6161fb84670ff6))) (q (q (w 0x9520dcc6291045 0x173462b42558d56 0xd2e1228ee8865f 0x2621a6c68f0195) (w 0x21147ee4099898e 0x2664237435187ce 0x98c4bf435b878e 0xdce6a98f9086e3)) (q (w 0x1c421bac35d0e5d 0xde63f2870b0a82 0x1e4c7c88d110f71 0xaac388438d9132) (w 0x120c66a43a989ee 0x2562204cebd077f 0x10360008733071a 0x13bc46185d50f7d)))))))) (q (q (q (q (q (q (w 0x1c3438587fd10ea 0x26fc3a18a3c885b 0x10f645d8300885f 0x30f44d187d70859) (w 0xe32216c7790fca 0x21d4572443f8e66 0x1de461e84490e32 0x11063fd87331a1a)) (q (w 0x25e413a8b6b147d 0x270c201815508ce 0x17c4206843f0882 0x11044e1440d8002) (w 0x9644ec4441887e 0x49c220843f0806 0x49e0008807081a 0x96624181630b29))) (q (q (w 0x10364a7842d12ad 0x10b64dc842d1381 0x10b4201839b1ad1 0x1cd40008733081a) (w 0x103609380010e7a 0x10b612d816718e5 0x10fe21e83670f71 0x22ec04d87190ef2)) (q (w 0x201c4b2811112ee 0x28f2088c45b0892 0xd9c19687b90ef2 0x2ad221ec09b087a) (w 0x113e09380010e7a 0x255c38c88bb15cd 0x270222fc449128a 0x17c45b5446195ce)))) (q (q (q (w 0x10f423b8a1888e7 0x1ccc43a846108e6 0x1c6400087350e7a 0x113c22f81110892) (w 0x1cd439e8733081a 0x10fa088c1270002 0x29dc04d87191176 0x273c4a389b110e6)) (q (w 0x115422488070222 0x1cd439e8733081a 0x2088c1270002 0x44609381110e76) (w 0x1c6422c848303a9 0x12246368e50824f 0x2a0eac3f10756 0x179467a400b87ee))) (q (q (w 0x1e2c1d28308881b 0x1cf416b84408613 0x54480443d8002 0x83a21fc0170022) (w 0x189c0c2420f887a 0x446107811102fe 0x1c640c2c79b1b5d 0x446088820f88b2)) (q (w 0x53a068c67301a1 0x393c61e87b90ffa 0x3a7438583390662 0x1f943bc86f10e1a) (w 0x1d0c39e89eb13da 0x9520a7c73305ae 0x2da44b443118622 0x1de461e86730622))))) (q (q (q (q (w 0x27b439a89eb06b2 0x1ccc40385f11a4e 0x1fec0a789b31392 0x1e2188c1110002) (w 0x3a3c4f640798f02 0x44400087fb0e6a 0xc7446a81ae887b 0x1e5c2ea87b68883)) (q (w 0x268c3fe831d19de 0xdd2224c779187a 0x1e5c3db87b90a92 0x1c2c27784490e4e) (w 0x278c4f686f11762 0x1fa439987470e7a 0x154c1bb43758ef2 0x278c3dc87bf1a5a))) (q (q (w 0x1c9c226873b070a 0x1f5c3788c3d13da 0x26cc15086ef0e1a 0x10f44f5877906ea) (w 0x1fa408880010e66 0x1e0418e41118622 0xdd619987b88623 0x1f4c3e781c10ce1)) (q (w 0x18a4231818486ef 0x10f639c8d44830b 0x1c32224c23912e9 0x405a227ce9d0662) (w 0x117e3e483a50746 0x3912230c1850f21 0x108c1e344638e92 0x11d61a38ad688e7)))) (q (q (q (w 0x6320e7c7ff039d 0x73c412406580ca 0x11920e7c6291046 0xb3c15f4477882a) (w 0x11e619c8712857f 0x30320e7c6a3039d 0x19bc30344958f42 0xec45b084210206)) (q (w 0x108632287688207 0x3cca24bc3ab1ed9 0xeac7e044a18c86 0x11e1f980468947) (w 0x3d02119c7550465 0xffc7ab44b987f6 0x13361fd8d468993 0x3a2a1d4c7ed0751))) (q (q (w 0x132c5f844df8e9e 0xc961928d208997 0x522274c4c71bdd 0xff4034414987fa) (w 0x6d622581b480d3 0x552288c26f113d 0xfdc23341558806 0x73e3f281ce88cf)) (q (w 0x9fa0ffc1ff13b9 0xfcc436427f87e2 0x17e3cb805e8a2b 0x602298c73916c5) (w 0x1cdc78441818d46 0x154e1fb8f988a83 0x17a12cc3f904b1 0x116c125405f86ce)))))) (q (q (q (w 0x116e1598c0a8497 0x208c41287ff0621 0x1c40c745658c52 0xfba2b4c2430acf) (w 0x16c126456f8fb6 0x1d943f98b350a6e 0x15c66d4809b0bca 0x3a22bfc7551559)) (q (w 0x1c9a074c00518c2 0x177c72787b70f2e 0x118c38582ab0a02 0x1de43f487490de2) (w 0x162e11c81888b0b 0xf120dec1bd0431 0x18642ac458f8512 0x904123893e8b27))) (q (q (w 0x1ee41af88308b67 0x1c9c3cd87790eaa 0x253a2dbc7fb187a 0x95c37245b99752) (w 0x256408b89788b77 0x270439a89c28b9b 0x1cf451f460d9a1a 0x20e40884619937e)) (q (w 0x4693860c8cab 0x1ccc2278cb08cbf 0x1bc43bc87e50002 0x1d1c50c444f8cbe) (w 0x113c41c89bf0b6e 0x198632f80010222 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,12819341489),(2,12819202207),(3,1135026966690889852),(4,136127071215480290500650524182880366772230),(5,1139534413736255647),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,562997787881611289),(16,1040432680334966931),(17,2048172),(20,16980435151),(34,1035947774888738918),(35,127005741097110),(42,1035923583082487951),(47,72241213829253783685759111),(49,4665511347147453021144332090482857),(50,184665178586136583),(52,8449514115399096279176),(59,1044961020786090148),(60,139103724478633),(61,55617081744409742328144007),(76,262470492295739760873408970758),(80,981897982156111924),(81,1139537714418548893),(82,1008893737839919200),(88,172),(89,12483698857),(90,98967322140813),(91,544749234551770163685759361172),(92,981897982155915292),(93,1949923),(99,5608368697541545656344),(101,981897982156013608),(103,391830211957825556),(104,9335083933370082041876),(105,15089819494548301324294),(106,1013398437112578076),(107,1008859096579031064),(108,123709823770784),(109,454899300049461268),(112,4612176961917619044372),(116,6346400624718176764049),(118,125907236135081),(119,815237304728928284),(120,9297848146915528573052),(121,1134991228871409788),(129,619043772456578838027178574011),(132,138550545489972),(135,626466879183601087271725768860),(136,139094060081216),(137,14942159953224739758086),(143,57128534180344007165771912),(146,98964368523316),(147,139103724642493),(153,68010047270111171421732997),(164,106115557138601),(165,954862087519273109),(167,9334917291388581707817),(168,8265100717857529208985),(170,106114214764697),(173,4706088545150464936051577227116678),(175,1949889),(176,212945635988693620552458354692),(192,1139534412461113501),(193,869278299288141848),(194,16980091037),(215,1044962122311000230),(217,7121289988698641997972),(218,815247201609703581),(219,1130534363924660398),(220,9335178535359059706013),(222,8080529676185585819798),(223,1126020867819806867),(231,1139536614907035805),(232,16778911943),(233,76169742915970285777748092),(234,1139537162515423400),(235,9297920205609078169724),(236,6789217066326187810969),(237,2072769),(238,1139548159443640494),(239,58337349301477045922070652),(240,837758051981418645),(242,604184865318429938479321612437),(245,106115624312989),(249,8301958157414907936913),(255,810716109359284276),(256,1892545),(257,139102986346670),(258,1013431426018943123),(259,869283249036984348),(260,106114214789279),(261,1135013219036790836),(262,1409183),(263,16980123837),(267,815244451555491975),(281,125907840344228),(287,711654512695975969),(293,8560316177031829520541),(294,101166613864598),(295,9003056068993060544681),(296,9335065932723052249140),(298,9335047910077265846336),(300,1040437628338643091),(303,869299194304913553),(313,574473699433001609407595872390),(317,896317492863058052),(318,2535563671855448907461402672087084),(319,1035934029315375264),(320,106114818818201),(323,1099004218327802025),(329,10773132750418941878276),(330,10773348923201055662084),(331,604186074244249544311061151885),(346,3726688205987186515988),(347,69520355926838724978278553),(348,463926292795170823),(349,32038674249289998237229062),(350,7969898772232433639560),(351,1040429382202810518),(353,1062977069167222960),(364,123709555220625),(365,1044961021591421101),(366,1013420430231675033),(367,7121271971552024567961),(373,8523413684433733386406),(374,123708816752797),(376,722987208486467894123423760388),(377,102266461036689),(379,1139534415213011140),(386,6678405983748827086872),(387,1013427027637182621),(388,2028451434957481429006789376000004),(389,127006881947814),(390,127557242003632),(391,139103522553920),(392,139104127238318),(393,1126004367360303142),(396,8781695134059420057773),(398,12483674284),(400,8560329676284295897238),(401,1139542113203749021),(402,4575283464424686755886),(403,130857454665919),(404,1139542112129917085),(406,1071980419862626473),(407,3837359656632179826705),(411,1067459227310989472),(420,15504023718),(421,436871705521192977),(422,76472860120867245636517928),(424,69520355926840925075423400),(425,137453986644032),(427,454914145738465353),(428,990897479460094016),(429,626464154635858883737326747668),(440,8301904120267162320926),(441,1139544861647052988),(442,1071986469257060525),(443,1103502869683200157),(444,626467786025566774630070681732),(447,139103590490308),(451,12953313437),(454,139103792062657),(457,144131132672245765),(468,8560320698774204096645),(470,123708548317337),(477,139100301033524),(479,16980123820),(487,846777897163456660),(492,828761848849604741),(515,1062977069368598727),(516,16980418753),(517,139101643276318),(518,1139536614907257008),(519,123708011520157),(520,12752134319),(525,9003029036947452944562),(527,1532059),(528,1040455223679312073),(531,106115221553312),(533,1099008066954502340),(534,869295894897615001),(535,1026943871617933408),(538,869283245211238428),(542,486445391383175204),(543,981897982156275784),(544,8560329705972452130985),(545,1837536825003573292),(547,106115557081245),(548,8264843959344669401113),(549,103915996954781),(551,9335092931778277204053),(557,6161680951611394547785),(559,17614380569785721819540063253036343300),(560,9334903780592853884949),(561,1099008066954502308),(563,139101174309024),(564,1135012671898681500),(565,9261130317297867784340),(567,3984965149811403989012),(569,103907405889556),(570,433311053604868139712348897324),(571,7084410015749225414812),(572,73753182891143743202107565),(573,88859885128367218314510359),(574,1433759),(576,1581235),(577,12953575596),(586,127558852845743),(587,117110136447109),(592,14430150809),(593,125906229338245),(594,139100905971871),(596,8301904131263621701780),(598,9224358443934855839944),(604,1044928033289609351),(610,80273342496835),(612,7859218305040390627481),(613,32039670540121858879045636),(614,1044931881915850887),(615,108311694327940),(616,109411205955716),(617,116008275722372),(618,124804368744580),(623,127008761307337),(625,391842306719981593),(627,11953868503918762827780),(628,30225949719762040749342724),(629,11953940565911115702276),(640,954875284611965060),(641,1026932878649892996),(642,1026937276696404100),(643,1026937276964839556),(648,123708011643037),(650,860287045972762772),(652,12027664488512367419398),(653,864771401797632125),(664,3800484171886811750438),(665,963883583378350214),(666,1035941177416278150),(667,1035945575865442438),(669,238715522013962260),(672,495452590638293065),(677,70124486732196270763475077),(681,12953395360),(682,8449599694789079015572),(690,1139544860908699805),(691,328780366661976081),(692,328798508603834385),(693,1139540462862049430),(694,105563317837848),(695,138001461330070),(696,626467785877938781593913335961),(698,112709740839044),(700,99517346291862),(701,113809252466820),(703,9335151505515361149124),(704,120406322233476),(705,65289853472986468395065491),(706,76473081517835373067698357),(709,292749920375586836),(710,468429892288651341),(711,238718270792957957),(713,564567459035597412695129890952),(714,1040435979876663446),(728,468430992672694351),(729,702645111263600673),(731,139103590490293),(732,7379400274594278998037),(733,1013430876397363357),(741,3837359659931050491912),(742,8486204919017993052181),(743,9002839869818171211924),(744,9298230997419579277484),(771,981902380739747986),(774,126459139391593),(780,1035951070872674400),(782,990910679573102740),(786,139104060408021),(788,139100905914525),(810,139094731186261),(814,8560302678878136615108),(815,1139536061325303893),(816,9335092955967533015125),(817,106115557138606),(818,5756032705080064180249),(837,8412530502476195242009),(856,1135030266232471708),(860,9298230997419579539660),(861,869295894964732061),(868,8264952076524132671509),(871,2072757),(872,12953493664),(880,8523409190730717511876),(889,15436906723),(891,105015844151461),(903,1062977070777794724),(908,139101174472878),(913,118761685573767),(915,139100905971886),(918,1044962122311188615),(947,118761685328007),(949,8560262142083443769477),(950,11678351519),(955,1639378441399271468),(962,123158188236896),(966,1135037413527748780),(968,810733705034899477),(974,101167217868950),(978,72241914774010535626440844),(980,1031445275377049801),(992,101167016542358),(1019,15973490865),(1028,1139548157161939118),(1029,104466155503782),(1034,1581228),(1038,1130533811484336284),(1042,139104060407996),(1043,382838957635182617),(1053,7859141737249454276765),(1054,1751936540138848260),(1055,76168082578372321199407124),(1056,1769950938648330244),(1057,1787965337157812228),(1059,1751958533056086060),(1060,1823994134176776196),(1062,1842008532686258180),(1063,7748447747163028619411),(1064,7121303501147932459156),(1071,1062973220607885481),(1072,68723436593188),(1075,9335128984766095556636),(1079,106114013405334),(1080,139101174431925),(1081,833250047998459944),(1082,12953534641),(1084,106115221594272),(1085,139100368904345),(1089,3219749),(1090,10810269458237556883522),(1099,3350823),(1100,15503728817),(1102,139101174431904),(1105,1842030525603495980),(1106,8043748802220925706372),(1107,12349489324),(1109,14499618272979467206722),(1113,9335178535359059845294),(1118,1013429776953188487),(1119,1031441426146336915),(1122,9298203975272059240620),(1129,16779165868),(1130,1040433780048076967),(1131,990910129817165977),(1133,1031448024021803144),(1134,1139510222869659781),(1146,80273342496875),(1151,1026900988382969956),(1152,900800198816596040),(1158,954843394345042004),(1160,864771401797632064),(1161,1134987379439861884),(1162,963850593599782998),(1163,1035908187637710950),(1164,684627416702812184),(1165,1008886589873487968),(1174,657604719426961424),(1185,56631627399206),(1189,60480052568102),(1190,810728206269186100),(1201,56631627014151),(1205,2072748),(1206,1139531116745236680),(1218,98964368424990),(1219,711649014467035166),(1232,8449622216635707965641),(1234,1031448023216103557),(1237,1031442526463713481),(1238,1022438075987951764),(1242,105565196656692),(1243,3984965149812410720297),(1254,3837377668281373466665),(1264,1134992872366907445),(1275,2150098844208105591415719610859524),(1277,2150098844208105591415721020260358),(1279,8449581680390435315848),(1281,59380540940324),(1282,9335047906772287815708),(1283,604183654732200676539210301577),(1285,127007351972033),(1286,97867676246166),(1287,108312164229252),(1289,1044962122311188649),(1302,981901280825409620),(1308,981902380337037398),(1313,1008926177124515936),(1317,292763115253374996),(1322,9298028309044914290812),(1323,463922444504809545),(1325,104465954152598),(1326,6936804533563372576901),(1327,51682885672982),(1328,6383316631413488566420),(1329,9002880402216092672153),(1332,1949907),(1334,51682885394454),(1335,56826191963905616159858828),(1336,1013428127551529110),(1337,7969952822025367494789),(1338,270245118056046617),(1340,1067469668241670228),(1343,495453140528439366),(1344,139104597278908),(1345,8117540287063797440665),(1346,8117432151737090342976),(1348,123709823844553),(1349,8006643616846426308648),(1351,3726535066004918345748),(1355,977365238222061640),(1356,118761685950614),(1357,977365238222078024),(1358,16778797215),(1359,16779108542),(1360,391848903789715464),(1363,3837377677628765970468),(1364,101167016435862),(1367,8006751703236677795904),(1368,73753182891143743537709225),(1372,73752777004220180550230217),(1374,8006598580850152505374),(1375,139104597409980),(1376,118210990121095),(1377,1026943867390058592),(1378,75867068878839691840135316),(1379,689132662241525788),(1381,8117540287063462060180),(1382,869298094524932256),(1383,1013430875927609497),(1386,139104663273524),(1389,16040542380),(1390,9002970478057333629075),(1391,869299194305118377),(1392,968384434159108228),(1397,869295894964723865),(1399,1013430876867518665),(1401,106114818711702),(1403,1071984270032773325),(1404,1139548159443640477),(1406,9335025395928627650708),(1411,139101979771037),(1414,855785096015585430),(1415,1564844),(1416,6641553030194527731764),(1417,7895931627206777421888),(1418,8560158546095726952584),(1419,725165861937872960),(1421,139102986403949),(1422,1139541563179573456),(1423,65289927187891973176606855),(1424,1139531666702352538),(1425,1139534415280079053),(1426,46733808001044),(1427,1013428677374107801),(1429,1071984268623323333),(1430,139104060407987),(1431,8560118007651766665352),(1434,1139538263033618601),(1435,7969862734086948462728),(1436,8560158546095726968968),(1437,7416460413525734768776),(1439,7969952819276588228756),(1441,8560320698775009566884),(1442,9003029041897000100018),(1443,45633759518740),(1444,711652310518341665),(1445,2072814),(1446,900803498021822473),(1448,2150190453584585897409895756611588),(1451,1139531116677685405),(1454,3984965149814021595204),(1456,1126034062429536443),(1459,9335151503865624019122),(1460,414377900465627165),(1461,436895898602479645),(1463,8412616123095850721344),(1464,869299193499615293),(1466,130857454665901),(1468,16845750444),(1469,391830761847857160),(1472,810733700538114069),(1474,414377898519330836),(1475,869295895099048086),(1479,184665178586136593),(1480,8412616116498780954676),(1481,83015275585556),(1482,9335178535360200933549),(1484,1098981675319500964),(1486,1135034664748851407),(1487,1099002567986733203),(1488,3837251568591855493145),(1490,7084401004151520624668),(1491,990912328638914717),(1493,9002839869819446468756),(1494,382835108740366361),(1495,756683907134595081),(1497,864776896871931929),(1499,16443621569),(1502,436896994691325960),(1503,1126004373065261210),(1504,16980492478),(1505,328780366661976069),(1506,8560320698775009263749),(1507,12953493654),(1508,16779165855),(1509,238708374114467845),(1510,62870636653085369849487502),(1511,104465953898547),(1512,8449599696438547423365),(1515,53199193175658590463164552),(1516,113260906021007),(1517,3726625152843020312601),(1519,5111771392894879038909064716451988),(1520,130857454641328),(1521,113260906135695),(1522,3837251556495415623705),(1523,4058752127208035762198),(1524,562996688168656916),(1527,963857191877664901),(1530,120411020517574),(1531,118761685827731),(1533,2048193),(1535,869298644079460476),(1536,7822131103828367581207),(1541,3837386689776091471910),(1542,1071984270167023791),(1543,752161617890566242),(1544,995397782700515474),(1545,7969822193993922060423),(1546,604180027954741832651149353093),(1549,8302025743848334500000),(1551,123709555335328),(1552,1013430327178428573),(1553,69520245219349387025907865),(1554,9224421502574499659954),(1555,7969822190145161576581),(1557,8781442908838572581009),(1558,119989355976491107170304004),(1561,1040450275608019076),(1562,106115221569702),(1563,123709488275606),(1564,846777897163235461),(1565,126457259827241),(1566,139105000005820),(1567,262473817100029646078455365636),(1568,68010010282024888819695752),(1569,463918595878494230),(1570,9261364524271848161428),(1571,7969952822025031950489),(1572,15973769406),(1574,968391031027835033),(1575,1067476821242126496),(1576,1135008823070654488),(1578,73752924623199418436657316),(1580,9261364533069014925476),(1581,1040432680938946695),(1583,4058752127208035786790),(1585,9224227821950992711814),(1586,9298023808193663434908),(1587,8449437547608159715461),(1588,16778772591),(1589,131403989008559),(1596,463926292795432998),(1598,12148007065),(1600,130854635815084),(1601,7859218307238809895077),(1602,65289853477490068022427795),(1604,6494006103054195196039),(1608,562996688168853533),(1609,1135011022027219100),(1611,15973466291),(1612,1071984270167023814),(1613,73752444949314401467441285),(1614,99516943638678),(1617,1013428127148458119),(1619,9298185943824139460677),(1620,125355601207437),(1625,129757875667113),(1628,70125667436395982534803588),(1629,73751264213560905203613829),(1631,1026937276695650388),(1632,123709823844559),(1633,1026930678283706420),(1634,1135032463845720169),(1635,15503999145),(1636,869295894964854944),(1638,9002857885867424759941),(1639,4624934140076169162931527503552660),(1640,25390246441303524251942918),(1641,382843355748802580),(1642,2072766),(1643,563007134804648013),(1644,2048111),(1645,139102986404013),(1648,123709823361169),(1651,869295895098876039),(1652,972895731106570441),(1653,1139528917520589001),(1655,981897982156210240),(1656,3837377677628564643848),(1657,127006546526383),(1664,328785314934104086),(1665,968379483134885918),(1669,139104597016749),(1671,3837138962656105013265),(1673,2072735),(1674,869298093987979421),(1675,37480722203628425615786028),(1678,127008023158985),(1679,1639378441399271473),(1682,118211795820694),(1683,2072807),(1684,1139536613296603300),(1688,1581237),(1689,468430990793400358),(1690,1135025313731870844),(1692,7121298999746992775313),(1693,468430992672219143),(1694,139101106339870),(1695,105561438289950),(1696,468430992873758767),(1702,869298644079050780),(1706,139104597057724),(1707,127558852673712),(1709,486445941273698372),(1714,2072751),(1715,139101174235289),(1716,106115490054320),(1720,262463237744553761983627837444),(1722,1892542),(1723,134702322122836),(1724,7121289988697568018516),(1726,127008761372873),(1727,126457260343401),(1729,3837283095438648746009),(1730,73751743860435318383739014),(1731,3837359656632179695633),(1732,1026940575633997924),(1733,3837377657284981891077),(1734,76170185763930494244798588),(1735,127558852591782),(1736,76468284715779237832204329),(1737,65893578449967793822720146),(1739,116561118240852),(1741,1556655),(1742,16913006689),(1743,1135044558003863582),(1745,1139530566183944256),(1746,9335047913926362136640),(1747,5111771402567281864138860839272596),(1748,2072783),(1751,16980492460),(1753,127558852821167),(1754,15503909065),(1755,118211795796118),(1756,50583642480708),(1760,3837377671030823256069),(1761,468430992873914404),(1762,463926291520200745),(1763,604183655912936430039030988932),(1765,16443564239),(1767,454892702778163205),(1768,887266306096152584),(1769,3837386660635610390535),(1773,9261364504478491115668),(1774,15503704239),(1775,118211593429015),(1776,40546078726349731936860903593536077972),(1777,959376134184804486),(1778,70125667467949770584162437),(1779,574473094970082798742581878982),(1780,73752444949314404689027219),(1781,118761685852295),(1782,1031430430090764457),(1784,16778772655),(1785,16980287693),(1786,121501739794452),(1788,604181540181999570305777287332),(1789,4612154448320548937801),(1791,1067478469435760772),(1792,215511728767022),(1793,127005942497455),(1794,127558852845766),(1796,722988418740655753939327975428),(1797,454914145603756037),(1798,855741110718054438),(1799,981886983952621719),(1800,104465952989207),(1801,1013428677307343008),(1803,15504023750),(1804,16980418780),(1806,3837377677628094857224),(1808,1044961021591658672),(1812,7969822200040766210183),(1813,1067410293070250052),(1814,118761685926041),(1815,65288783476248604302254213),(1816,7785431306752970793092),(1817,76473782561670207231377428),(1820,604183654732200676539210301572),(1821,9003002020299101733012),(1823,7859159753297432559764),(1825,9003056068993060610221),(1827,972895731307823254),(1829,57430765635211376213024841),(1833,37480722203628425615786021),(1834,8412679160296561352741),(1836,9003002018649834405957),(1837,941309501624598536),(1839,463918595274121235),(1840,1035925232349929606),(1841,1062977070509400240),(1842,8449437547608159789189),(1843,454914145604149268),(1844,8302025742749292298392),(1846,123709488177312),(1849,9224471042172816867506),(1850,9003002018649834406021),(1852,238708374383042582),(1853,1581231),(1854,8302025742199402438809),(1856,123709823836361),(1858,123709823385745),(1861,1044962122311262409),(1862,4949484888639168088682494141178004),(1863,2048231),(1864,591805464962424588981524570308),(1865,1695934),(1866,7859141737249454194841),(1868,382838957232504861),(1870,604186074354943536044875022504),(1872,70126147096801536703266948),(1876,65289115531152180200521876),(1877,65289410679062857111486612),(1879,1040455772629680294),(1882,8449581680390569533588),(1883,88859885128367218314510342),(1884,1013430876397641885),(1885,9335178535360133603501),(1888,68010047216058627024666772),(1890,9002984002601856114836),(1891,1040450275608510671),(1892,1076417492459208774),(1893,1013428677374107793),(1894,118761685926023),(1895,972895730904801415),(1896,328780366661992465),(1897,9298059812248247607377),(1898,8560262141533687939208),(1899,139105000005852),(1900,1013430876733251744),(1901,138003206561927),(1902,1013430876934512793),(1903,1013428677709660317),(1904,1013428677710028960),(1906,1949855),(1908,184665178586120209),(1909,8449599694788474871961),(1910,968373436022988947),(1911,9003002018649833898131),(1912,129757943226576),(1914,1071986467646464175),(1916,8449581680389965119635),(1919,120960977617050),(1920,14027448510),(1921,70126220906302428560302276),(1922,1013428677374386329),(1923,120411020517511),(1926,16980418748),(1927,62871706577752443885592712),(1929,1139544861311647922),(1930,123709823819977),(1932,1049465172316979241),(1933,8486475169637500305608),(1935,120411020517526),(1937,118761685434515),(1939,9003074085041039106244),(1940,711647912471830561),(1941,8560302678878136598664),(1944,7969898764533436194951),(1947,201218077605927),(1950,423386199231766547),(1951,9335065929974743187652),(1955,8560320698224448217257),(1956,981897982155882520),(1958,1139534415481462938),(1962,238707824627228694),(1966,123709488152729),(1968,14497276051),(1970,3579060203602160377881),(1973,972895731106496665),(1977,120410953269398),(1978,3837377684775725768740),(1981,70124486754712069675851909),(1984,8301827550826086908040),(1986,139104597156028),(1987,2072639),(1988,9002961468658854166676),(1990,123709554892945),(1991,1031442526463664276),(1992,16980435134),(1995,130618134431408136),(1999,65289927187903518518485139),(2001,137451705589927),(2002,72240106916522971331068040),(2003,454892702778335252),(2004,7822122094977765023765),(2005,954848886466486293),(2008,99517547618454),(2009,7969961801733610045575),(2010,8707908163811694452869),(2012,391848903789715476),(2013,8560329705974398263431),(2018,382841706011574301),(2021,534854177566896264415896928409),(2022,66498890031625530464845957),(2023,1008926177124515965),(2026,968375086901149849),(2027,65894464024312463240667261),(2028,139625333820366856),(2029,382835107062530056),(2030,8486358059002610696360),(2031,549493036447842323),(2033,1013427028106674333),(2034,3394583752918373408805),(2035,104465954152614),(2036,468429893160902701),(2037,134702926594214),(2038,70125630574459423940616337),(2039,2150190453584401461496005454520324),(2041,2048159),(2043,968378385838686361),(2044,3837251556495415607321),(2046,2109625644049131934415444317880324),(2048,382843355748802585),(2049,454896551270432809),(2050,1035941177416278159),(2051,454910297112125460),(2052,3837283095438648614929),(2055,15052993570294320373764),(2056,3726625148993857298457),(2057,14905203422929881440260),(2060,1892511),(2063,3837283095438514528281),(2064,15089828501747556081668),(2065,104465752727702),(2068,468430992672546863),(2070,2150158270771006118241827769647143),(2072,138553968263198),(2077,1012666085185398941849200246788),(2079,69521536464407450164109462),(2083,6567788573550717419548),(2087,441403896880578610),(2090,123709823377553),(2093,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968572 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x433088390c31 0x1f7c1f446618222 0x11439e80ca8ccf 0x1edc347869f0f32) (w 0x1ccc6bf85e51c32 0x16dc2c246758ef2 0x43048675089e 0x3a72227c6610cbe)) (q (w 0x161637884630672 0x1e67c88079161d 0x16de05983190881 0x197e4eb873513b1) (w 0x28fa330c3fb0499 0x441c86759586 0x2c233ccd270222 0x287433dc5e5166a))) (q (q (w 0x439987410e6a 0x19ec50d4685889e 0x1ccc3428a470e76 0x19e46938001089e) (w 0xd241738cb28cf3 0x19e43bc87e508c6 0x26c5974463889e 0x19cc5b489748d0b)) (q (w 0x195470c8abf030a 0x19e43bc87e50be2 0x195441c89d48cab 0x36a402246558222) (w 0x1a2670c868f0d3e 0x1f942f887fb1c65 0x15c2355c6790ef2 0x2afc502846107f6)))) (q (q (q (w 0x1cec35581211c32 0x439986270d12 0x113c33c87790fca 0x118632a86c708c6) (w 0x73c087879904a1 0x179420687b7070a 0x11844ec873b139e 0x19e43bc84630caa)) (q (w 0x44424f80010e66 0x1cd44ac410f889e 0x1b3c087411192ae 0x1d0439a8a1c821f) (w 0x286c39d8a46839f 0x5c4c341cf839e 0x5c00884d4881b 0x1f44411444f802a))) (q (q (w 0xec422044618fae 0xb2458783e70fbe 0xd6e145835a88c7 0x36c1e3829113ed) (w 0x19562848dd08ae3 0x13fc5e280350c39 0x1fec5ca86248cf3 0xe841f746898fce)) (q (w 0x1ade3a1846e8d57 0x28b2360c0c50439 0x2d0a361c68f0d3e 0x2f12362c6f10e96) (w 0x284a365c6f10546 0x140a366c4d509a2 0x1aa40dc46ef8b2e 0xdf417241b98fce))))) (q (q (q (q (w 0x1be61458ff885cb 0x13e400a8017099d 0x17bc316470589fe 0x1960ac80648e2b) (w 0x2c1a3a5c2431da1 0x13b4311474d830a 0x1a4c35280a08ebf 0x210c0ae8c2c8ec7)) (q (w 0xfec0b1802082bb 0x4ac09d891a8043 0x2fe05f80de8ecb 0x3cfa3b4c4830b29) (w 0x3c9c75a45038a06 0x1f9c3bc84f30eaa 0xf1c1d28cd08eeb 0x1a4c2fe861a8f0f))) (q (q (w 0x49c1b9478b8fce 0x45411d8188824f 0x41c38a8afc86e7 0x8bc271818912d2) (w 0x1f9c1078d548e2b 0x1dbc26b8d5a8f9b 0x1af40ab87148fe7 0x39d450786608e2b)) (q (w 0x1a4c2fe878b0d12 0x37144d947f58fce 0x1e2c3fa8a8509ae 0x25246d188070d26) (w 0x37cc08789830e2a 0x3a3c68981db13da 0x2cea38ac7fb1072 0x12ea3fac4030136)))) (q (q (q (w 0x16123fcc39b0806 0x39e22c2c7790e92 0x1f841f347ff82ae 0x18ae3e3862a900b) (w 0x18c424483f91c21 0x36941ac480d9816 0x201c52b87cb2006 0x108c4c186bd1be6)) (q (w 0x24143bb43599366 0x2c3c37f815d063e 0x1f241d284db09c2 0x27ac801828b139a) (w 0xd644f68f910b0a 0x1f9c0878807155e 0x108c4c186bd13be 0x53e1db89b3029e))) (q (q (w 0x400c354855513d5 0x29b44b485ef020e 0x8bc3ff862d0312 0x53c4a4865902ae) (w 0x1af436386271366 0x3c4a0a7c4231306 0x1a243798465082e 0x368c34985fd1c32)) (q (w 0x37cc1db87e7030a 0x36ba0a7c14f00f2 0x1e043498cef0f32 0x1f9c0a78abf1046) (w 0x34f20a7cdf30ff6 0x1c5441c814f03fa 0xff425d414f8f9a 0x1b3c4e4415d8736)))))) (q (q (q (q (q (w 0x53e41c814f0f9a 0xd661fe829907a1 0x3c4a26dcdf90e25 0xccc3dd45858762) (w 0x83c54047158f02 0x1a26344896a8eef 0x1a243498da91485 0x15120a7c14f1be6)) (q (w 0x138438047cd8a1e 0x3a4a146c745051a 0x1a9452144e1891e 0x123441847018d26) (w 0x204634d86888fff 0x1a6c3f38e750a05 0x53e408814e8a07 0x1c6638c87a30ffd))) (q (q (w 0x1b7a3ffc0f5028d 0x7e22edc64b0bb6 0x83c41041f99b26 0x1fec1458a030ede) (w 0x7544e848119376 0x43c0938a291022 0x1e3c5db4127829e 0x1e4c5db41d58a82)) (q (w 0x43c09381d51452 0x1e3c5a54127829e 0xfdc6b441d58a82 0x28a43a8838c9023) (w 0x20e44f2812703aa 0x2854512810f029e 0x49e087814f144e 0x207c1c6c3410161)))) (q (q (q (w 0x1b0c40bc7fb1046 0xdd441248219b52 0x1e3c3b783759b5e 0x28a43ae8541087a) (w 0x2b541458da90d86 0x26ec0938a151042 0x3a3c087814f144e 0x83c40841278ff6)) (q (w 0x754514443d8736 0x49c0a7810f00f2 0x43c0a78a27142a 0x20e420489e480f3) (w 0x2894087814f00f2 0x1b0a093c10f029e 0x1f9470c8abf0e32 0x43c03c81270ef2))) (q (q (w 0x202423b41d5829e 0x1eec38a841506be 0x1b0c2eb87991062 0x1fec70c8abf0d46) (w 0x53c40381d514f2 0x1e43f286f5021e 0x4541e34079824e 0x53c211818512e2)) (q (w 0x365a093c28b021e 0x53c0878a2503b6 0x14e454b86de83ab 0x36a436185e50d8e) (w 0x280c0938b1a86bf 0x1b0c03c835f12a2 0x208456a828b1b52 0x53c51389bb03aa))))) (q (q (q (q (w 0x1e4c1934127821e 0x49c514874f1f22 0x43c0ea80790bca 0x1e643614127829e) (w 0x38642f287550f6e 0x49c37a880714f2 0x75403c814f021e 0x1d6c33d81d4824f)) (q (w 0xeb203cc12700f2 0x1cc172412784ea 0x7561c5831c829f 0x86a172c3f90859) (w 0x25c2b040c5818a 0x193c30d40978c9e 0x193c75a432789e6 0xe2e09e862286bf))) (q (q (w 0xa2c80187871399 0x10b603590208813 0x2f2a1c9c06b0725 0x1644501406b80d6) (w 0x25e279809688ef 0x293a33dc64f1d55 0x380238ac7610a82 0x150463c88ab06aa)) (q (w 0x42c42647158e2a 0x13cc2ad47198232 0x1cd44f547618eb2 0x44269478793da) (w 0x276439d89ce9013 0x199c17483ee9043 0x5d426a48438fbe 0x212e2878ba0908b)))) (q (q (q (w 0x232a1b8c3711365 0xe4c0c684eb2042 0x4ec75043938472 0x21562fe8ba690a7) (w 0x215e2b080510aad 0x4242cc17507dd 0x370242dc5d50bba 0x145c318485d80da)) (q (w 0x17e479e415982b2 0x143c72f8ffc8a2f 0x18c62ff81048bf3 0x225442081131785) (w 0x88c0c64113911e 0x174299486382ae 0x2162432c7290e56 0xfcc7f3485985a6))) (q (q (w 0xfec23148698592 0xe0c5eb82f888c7 0x994053829f03b2 0x18d2132c401012a) (w 0xc6418e43838c8a 0x20044018db30e52 0x1e4c44c882d0fae 0x1d147ba486b8912)) (q (w 0x51463347458516 0x17ec31f8634828b 0x1e563ca8c9890db 0x12ea43bc7d30c69) (w 0x2d1c30842e785ce 0x1874429861a90fb 0x293446d8a2090a7 0x18aa43fca45145e))))))) (q (q (q (q (q (q (w 0x3a622d7c5b10b5e 0x78c0e2462b8876 0x221e10880fd0832 0x1512445c5e512d9) (w 0x3d34108863b0a12 0x24c45118071197e 0x25b450a8ed712a2 0x98403c85c90ffa)) (q (w 0x1a3c36f86e304ba 0x223634786df0bca 0x159a448c68f1511 0x25cc4a98a17022e) (w 0x224478f89330acf 0x95c12e80790422 0x1b8c130888d0442 0x17942b342118d1e))) (q (q (w 0x1e41088f4d1266 0x2234110825704ba 0x1a3c36f86e304c2 0x98676685348423) (w 0x12b63fe857d0959 0x10c466945679122 0x356c51a488d8242 0x1dbc76b8a331d1e)) (q (w 0x22344e987e9103e 0x25cc519874109ba 0x3b5c2b389e7142e 0x1b8c3fe8edd04d2) (w 0x159e448810f0d1e 0x1c4449c11d031d 0x24cc4a98a1713a6 0x226e6d9831c912b)))) (q (q (q (w 0x1ec431a8ecd0a6a 0x78c23088250f02 0x15f43008f4d0382 0x70634786df0dc6) (w 0x2be40e0810f1129 0x844371822104f2 0x17ac3fe85671122 0x14fa0e0c68f0dbe)) (q (w 0x1d0426e86350a12 0x253c4a989570c02 0x224408786df0b92 0x159c34787fd1dae) (w 0x12ec1f0872a8acf 0x11fc3da87b10f4e 0x221c0e28461104a 0x3d3478d8f1f01fa))) (q (q (w 0x84436f857d0c02 0x84634786e304de 0x285c038874119e1 0x159c10889331466) (w 0x1ff476b85eb0382 0x43c34786df0b92 0x1e451141c19122 0x1a3c36f888b0423)) (q (w 0x1b7c2f284ad0382 0x377c2a241c18d1e 0x28540388461831a 0x172436e85e51cd2) (w 0x24c4115868f0382 0x1e04011447f92a2 0x11fc37281e3104a 0x8e33787fd0d1e))))) (q (q (q (q (w 0x33840118f4d0421 0x842011c68f1316 0x289a011c02316ae 0x32fa23fc7351dae) (w 0x288c32284ad9dae 0x1a3c0e0802300f2 0x2fc2c040238ffa 0x26f427f893305e6)) (q (w 0x407c519806100e2 0x28d439d8d5b0a8e 0x188c2e484d70146 0x79c0f4876f0dca) (w 0x19c40dc841903c6 0x285c4a98823103e 0x1f9c32585fd0c7e 0x1ff40df802300f2))) (q (q (w 0x2c32011c1c10d1e 0x3b5c6ff40a387ee 0x3c07b80bf8c46 0x208c20c881f038a) (w 0x1b40b040f78fce 0x6240c783c3007e 0x1d40a9818a82c3 0x2c06189bd043a)) (q (w 0x122c0b082371266 0x119407b81fd04c6 0x108c20c8341063a 0x208c40f8a170ce2) (w 0x1f9c32585fd022a 0x27f44b9895313a6 0x70434787fd1446 0x208a005c0790046)))) (q (q (q (w 0x3de3fe868f094a 0x7140078131017d 0x192c2fe867101ee 0x207c22680791446) (w 0x201c0058d771046 0x8c0e0868f0ffa 0x12ac6a085708017 0x45473c818f007e)) (q (w 0x28a41b488b315aa 0x33547478a271696 0x27e45158f871dae 0x2b5441140bf895a) (w 0x2fe05f84230862 0x2fe05f8bfb13c9 0x8e44c58a9d13c9 0x25444b880bf0446))) (q (q (w 0x8c00586450c7e 0x2e0e0868f0ffa 0x2c32686470421 0x1bc7cb400b8382) (w 0x90c11689228047 0x3de02e83ee817f 0x5863c084591049 0x1eea0dcc4dd1ab5)) (q (w 0x1bc7ec41e38b82 0x28e40878a2c83cf 0x18d43ee873083d3 0x88e2df8b4a8423) (w 0xbce26884d30c69 0x1ab2226c6471e09 0x215222cc8010ff6 0xfc61f44658d2a)))))) (q (q (q (q (q (w 0xfe7058189031e 0x1aca072c27701c9 0x1fbc30e86210cd2 0x385c02e83488917) (w 0x1c1434c861a894b 0x104021871e895b 0x20b22b3c963031a 0xf8e3ed83e30e4a)) (q (w 0xc745bc84171849 0x33cc26084bd0666 0xec443a466f8912 0x1ff61ca84c08e4b) (w 0x5f2411ccd917cd 0x41c2e7485581ea 0x173e0c6818f02a6 0x1b32104c2630411))) (q (q (w 0xb2417f84b9011e 0x401a17fc02107f6 0x274a366c7450f8e 0x29a41c1474580f2) (w 0x16c4286853e910f 0x960128fee9117 0x18f2448c5f50c21 0x1f643cc88958a6a)) (q (w 0x14d244fc82f1062 0x1a6460d48a18b7a 0x22ae08e86cc9153 0x1872456c8cb09cd) (w 0x1a3437148af8d3a 0x14d42e0815e9163 0x22de58d86fc916b 0x18ea074c17901d1)))) (q (q (q (w 0x3c4a45cc64702d2 0x212245dc3ab0fd2 0x2e62086c10d0236 0xeac0a483e705ce) (w 0x1d47ed42e787fa 0x230e3f7861a9093 0x3152463c3ab0fc5 0x193445748c98662)) (q (w 0xe2e3f7838a915f 0x200440185b70e51 0x3a3c3c987510fae 0x18be3e1862e8b6f) (w 0x18823e1c7ef1c75 0x339c5e348cf8276 0x85a468c3ab07e2 0x5ac48a421782d6))) (q (q (w 0x4f471f48d982c6 0x40a46a084aa91bf 0x2a9c30748e18dda 0x1b403385f891c7) (w 0x1e5629487948bf3 0x3a82472ce8d0c41 0xc72473ceb509e6 0x18ea474cb870762)) (q (w 0x1a5400848eb8b82 0x1d40c748ed8d4e 0x23c63f78de891df 0x23ce07a80fd03e1) (w 0x23de08a843b078d 0x23c247cc66d0395 0x2042ad48f18bfe 0x20f2040c5e90a4e))))) (q (q (q (q (w 0x139c4608847074e 0x211e3a38ff8874f 0x2c7a275c58909d5 0x1f1c45b48c187f2) (w 0x22de80086130846 0x184c30884d701a1 0xff41cd82fa81a3 0x1b8629186e085f7)) (q (w 0x187a467c4f5119d 0x4dc45748fb8d2a 0x23f63e58c90915f 0x3e4268462b8c56) (w 0x1e0c16140f9806a 0x24160b286388587 0x241e2b9857d0d65 0x2296452851d0021))) (q (q (w 0x332485c68d0141 0x5944a640cd86d6 0x2ec398436b82da 0x24761b4831c8177) (w 0x282495c00d028d 0x2532497c5d70bbe 0x29fa49bc17b02e6 0xd0448e49398a12)) (q (w 0x247620a87bf0f7a 0x1b8c60f8ee11215 0x1e44774493b8c7e 0x9dc1378947124e) (w 0x12fa4adc22104ea 0xdc282495d888e 0x259678086e68a0b 0xb7a392c7250975)))) (q (q (q (w 0x174216fc2671992 0x174622384570f2e 0x21aa4b5c83513a9 0x439e89d90e66) (w 0x25ee4b589dc92db 0x3dca4cac2c31029 0x12041f449998a12 0x12061fc848902de)) (q (w 0x1d724cdc5b10da9 0x11e63df859d08f2 0x177c3728e6d097e 0x1e0c41a89d512b6) (w 0x1f5c40087990142 0x2fec09288310f9e 0x274c24f84890162 0x2052092c2d712da))) (q (q (w 0x804092895b872a 0x25b62ee8e20824b 0x24ee4ea8b111275 0x1b8421084ed0141) (w 0x242a276c5fb1d8e 0x1fac3d489ab1572 0x18fc2fd84ed0cbe 0x1fac25680a089db)) (q (w 0x3c7c07a861e895b 0x1b2c4a684ad0d1a 0x3b1c3f589b11f76 0x208466187470de2) (w 0x17ec31f84ed139e 0x3d431b44ad8e66 0x30cc07f87e289db 0x17ec276861f0cd6)))))))) (q (q (q (q (q (q (q (w 0x10aa07fc6f10fd6 0x28438284ed8ef6 0x1b2c4a680ff0f2a 0x1d1c37889b11f76) (w 0x1fac39989cf1042 0x26ac3b1810881ff 0x197a07fc0ff0f52 0x3fe07f8cc31a3a)) (q (w 0x25341278b9f0881 0x1fac4d88fbb0d96 0x208466187470de2 0x17ec07f8641139e) (w 0x12b44ea40ff8e66 0x3c1c29a40ff81fe 0x1714066424f97ea 0x11062f28820819b))) (q (q (w 0x12b64e9800113a1 0x272230fc6470c9a 0x284335883917f6 0x88c12889d50b32) (w 0xeee41c83ba8447 0x25ea365c6491c59 0x20dc4ee46e18446 0x3b423647a98446)) (q (w 0x130c7e584c1082a 0x27244d8839b10e6 0x2604243821888db 0x1c40c3815302ae) (w 0x11b44a38791046e 0x24bc348866d12ce 0x16644e78cc30e8e 0x249c36d86d70446)))) (q (q (q (w 0x27444e986e10bd6 0x1b842f287a91392 0x174c21080a0830f 0x1d1c2db89b0846f) (w 0x11040c38237139e 0x24ba0c3c5990dc2 0x61e0c382378d1a 0x1b82084c2230211)) (q (w 0x19ac7474187830e 0x88c4ee896b125e 0x42411b89d48843 0x27742f2896a8213) (w 0x3b3445042378446 0x1b5c4978bf50cd2 0x88c4ee883513aa 0x18d2111c2370842))) (q (q (w 0x4244e8423794d2 0x61c11189d30002 0x16fc2de82368213 0x88e3be842a830f) (w 0x38c2210c5e71d95 0x2b42d4442b8122 0x94436f444189e2 0x1d144ea85e50c8a)) (q (w 0xc421ddc3bb1b52 0x1a5c2b2882506ee 0xc463148b070142 0x1e521bbc39f1a71) (w 0x24bc36f446d8e92 0x159630f82510382 0x179e412820f1369 0x1e042f3461f8efe))))) (q (q (q (q (w 0x1f4c590841f063a 0x2d2c3cd8cd51166 0x187c05045e78ff6 0x1d042b289d50bce) (w 0x179e4eb83bb139e 0x24e431e81970c69 0x21cc6858acd0fa6 0x49410788151362)) (q (w 0xeec4e787411392 0x27643a28b4b0f1e 0x274441c87fb1d1e 0x15944ea85e70ec6) (w 0x275c1dd89cf0e82 0x3a612980e88bcf 0x42637381090dc5 0x94e08d84cb0c1d))) (q (q (w 0x132e04385210ec1 0x24ea30fc13b1935 0x1d8a334c837106a 0x27743f38e751b52) (w 0xdac32185fb0cd2 0xdae2fd86430c6e 0x24aa334c6990141 0x40244e746978026)) (q (w 0x249c2e48509128e 0x42436f82770bca 0x3fc1b5863f10da 0x42656d88d281ff) (w 0x15c21b5c68d0cd1 0x238408a8e7912c6 0x108c314895112e2 0x1b9441286470442)))) (q (q (q (w 0x2b542ef877f0dbe 0x11fc40b8a2d144e 0x1b0c1b4800b1c32 0x288c66a8da91696) (w 0x28bc51280790ff6 0x27e451588371072 0x35042b38d7088ff 0x168428046698dda)) (q (w 0x1f6c1f340338066 0x200c05945a19066 0x16ba059c7bd1056 0x58c48645ad8b5a) (w 0x2f6410a45af82d6 0x6ee1d881bb07de 0x1dec3f582970b51 0x254c08a8972842b))) (q (q (w 0x1c5c38a429793a6 0x7e00f84e68d87 0x40a273c5270e59 0x1bc41f78415161e) (w 0x1f6418b87ed0756 0x1b6e08086030bfe 0xeac20a83dd07a5 0x140426f8016882b)) (q (w 0xf24388870d0b3e 0x1fb4378810314b6 0x180c2ff87d9001e 0x1b6a081c6050202) (w 0x1fb407d8103082a 0x40c5bc87e28207 0xc6c3f686f10756 0x200400b4103862e)))))) (q (q (q (q (q (w 0x3ec0f287e31d16 0x167c1a083d70262 0xc7415387110e1a 0x1fb41d586f1059e) (w 0x20a43f142cf8206 0xeac07a80fb07de 0x1bc4167872b0fda 0x1c341a083d681f7)) (q (w 0xc72167c7ed054e 0x40c07d82cf092a 0x106a07dc3ab0de2 0x15f41eb831d0c0e) (w 0x1c3429981e50efa 0x1fb400682ab0752 0xf2641c891a8207 0x3034169810309a1))) (q (q (w 0xeac378872b0e52 0x133a081c79301f6 0x1c4401b81e509ce 0xeac37882a7059e) (w 0x390a01bc0fb0fda 0x2f1426741e58fda 0x134415582cf8e22 0x1bc4395872905a6)) (q (w 0x1e4c08180fb0fda 0x13443c987288207 0x1bc407d82cf0556 0x14bc39642cf8fda) (w 0x445a2889a882b 0x1344155871109fa 0x3ec3f683ab006e 0x14a43788415059e)))) (q (q (q (w 0x2d9a01bc1031c0a 0x13f438940fb8c02 0xda081c7ed0556 0x200c17540378e92) (w 0xbae1168960859f 0x1f0220ac16b18b5 0x1c2a20dc3ab1756 0x16a2273c7eb0e0a)) (q (w 0x14b475740b5816a 0x1a5434b42d385a6 0x14b62fe86210c36 0x4ae095813b0af5) (w 0x4ee34686990195 0x88e3f584f30445 0x26ca2cfc1151f2d 0x3cdc53f46058b6e))) (q (q (w 0x1fac73946079286 0x4342fa90068db7 0x1b44408889107a 0x94c30a46e180ce) (w 0x1c0634d870084a7 0x2b72386c16f11b1 0x121405147158fde 0xd6622883588147)) (q (w 0xc9a242c6990bb5 0x192c55c43278fd6 0x1cb64008bfa8bb7 0x2023a2c75512d9) (w 0x180c48240818e9e 0x1e563a08e1c8ec3 0x247239fc73f1095 0x5ac46047a98006))))) (q (q (q (q (w 0xb3e3eb82ce8f83 0x136a3f1c4dd11c5 0x1fac42944db8fda 0xe9e26383a69053) (w 0x222fcc0750bf1 0x1cd42b34009898e 0xe4e26383928acf 0x19a2263c11d116d)) (q (w 0x1cec52846698e6a 0x1cd4526484b9442 0x17946ab485394a2 0x257c08e89dc9103) (w 0x37b446a82fa9113 0xbee37881e50542 0x2d63bd80b50465 0x13b216dc39505b5))) (q (q (w 0x134470b44ed89de 0x226e00b80150022 0x137c44d877b1de1 0x1bc42f280010e66) (w 0x22de4008e8e9167 0x22ca2ddc6910b75 0x1cf452848b3916e 0x1a4475c48c1938e)) (q (w 0x25e42e68be891ab 0x27b439e89b28b9b 0x236441b88c091b3 0x2c3c3be8e630722) (w 0x43c3968801105e 0x230645980010e66 0x1c27780ed0161 0x202a46cc0b30f32)))) (q (q (q (w 0x179446c480b961e 0x1cf44e388c10e66 0x43c00088b314a2 0x2c416d89ec91b3) (w 0x17940008733106e 0x32a459c8d91166 0x1e641c883310466 0x17943be8b751cc6)) (q (w 0x230439e87330162 0x2e72459c0011166 0x22cc0008733021e 0x9bc12584be9183) (w 0x2764331815c8497 0x120c12589790c56 0x43c42987830f36 0x18341cd87bf065a))) (q (q (w 0x179400087331166 0x11446a85cc8497 0x214c2f888c10496 0x42f28127021e) (w 0x6c42940459166 0x22cc0938111021e 0x103c4bb401b8002 0x183402287350036)) (q (w 0x1e1a00dc8b30002 0x4429801b106e 0x271a00dc8b3021e 0x27aa022ca4d0e86) (w 0x355c44c89b30e86 0x4463998045106e 0xb743c98b2b0d71 0x92e2f287330222))))))) (q (q (q (q (q (q (w 0x252416ec8991aad 0x43c125895f106e 0x22cc2f280010e66 0x16dc088424b8036) (w 0x22cc2f28001021e 0xd74395401b8036 0x3622088c7d716f2 0x177c21f889b0e82)) (q (w 0x1e4c45b8b750bae 0xf74417432d8e66 0xbc40082fd0606 0x175c2ef85010022) (w 0x1df4076829d0f7e 0xcb46bf81cf0722 0x400d80b10e66 0x175c2e3432d8c12))) (q (q (w 0x28843a389c686bb 0x140618a8c6487bb 0x16de26884d31ed5 0x171e51e8dc5147d) (w 0x17362ef85d71b11 0x18ae00981731129 0x1ae61f8848307cd 0x1cae4f2832d13cd)) (q (w 0x246a44dc43b14e9 0x6ca459c16502da 0x4bc77748c18272 0x236608e856891ab) (w 0x2c34470c2870639 0xec447048e38cce 0xec447148e18fbe 0x1e44be48e387d2)))) (q (q (q (w 0x15142758542920b 0x200427680068a87 0xcb451d490b8f9e 0x1934323891d945e) (w 0x24e60c386e69257 0x24f2130c26110ed 0x177c003493b80e2 0x155c2ce8de6929b)) (q (w 0xeac1f98cba92d7 0x17f434689a092db 0x25e6122893c92ef 0x75c2c18f9f1239) (w 0x2476495809b0326 0xcb44bdc16f1475 0x152e049854a933b 0x11f468a83950369))) (q (q (w 0x82a4cfc6bd132e 0x35344cf8a5f02a6 0x47408b888912fa 0x82e0bf832d148a) (w 0xfdc55487d511c5 0x2944429873d138e 0x55c244899710d6 0x3674105818902a6)) (q (w 0x4399832d148a 0x97c23e84468417 0x27cc122893d091e 0x265c11d897d048e) (w 0xcb4522820b045e 0x4e409489128417 0x1334198824c848b 0x97e48980f10972))))) (q (q (q (q (w 0xcb452284031b39 0x212a23ec20b12be 0xbfe39982ff0d0a 0xa7412f802110a5) (w 0x8639982ff0536 0xcb417fcd9d1489 0xa8e15183028973 0x214c0eb825f0736)) (q (w 0x84330846302c6 0x423e84b90e66 0x3672010c20b12be 0x271c39e8a5110d6) (w 0x291400087330042 0x4d441f4021865a 0x2440e9420b820e 0x97e400882e83a7))) (q (q (w 0x846bb896d01e5 0x1064280831c81e7 0xebc42787151756 0x24ac17f44638bfe) (w 0x35dc23181d70352 0x84517840101e6 0x11f64958ec088c7 0x1004079846302a2)) (q (w 0xfb2079c021145e 0x22fc04f4151809e 0x51425781511226 0x35dc5178a0707a6) (w 0x69c13881a90042 0x21476986d4828b 0x187c54189130ce6 0x1af40a287e1075e)))) (q (q (q (w 0x884138825b132e 0x35dc51781a70352 0x51623e8a450042 0x19cc1c584d7065d) (w 0x8451787e10daa 0xdb20a8c9970d7a 0x1d24168872f00ae 0x12bc3e68a5100be)) (q (w 0xf4c71c8bff096e 0x35dc313891302a2 0x3b4c0d0822107ba 0x271c138893d00e6) (w 0x28bc0a2864f1442 0x11f4522825b0042 0x546152876880bf 0xf542578797192d))) (q (q (w 0x35dc0a881b303be 0x1c243df41518042 0x19b42f687c30e0e 0x71c25b857d0aee) (w 0x1c541ea8e390832 0x17c2ff83af109e 0x1cc3e68a5102a2 0x9c412d893d1da6)) (q (w 0x11f452289c71aee 0x51432783dd1442 0x29540798021145e 0x5160108d7880bf) (w 0x2a0c6d3866b105d 0x5460108a2f1aee 0x16c0d0c74f0a6d 0x15cc2cc85590ac2)))))) (q (q (q (q (q (w 0xf54641848b0c3a 0x114425781510fc2 0x65c0c98627028a 0x28bc6bb80f300be) (w 0x1b520a2c2750042 0x18b42f78a830ce6 0x265c35e81451da6 0x65c138825b148a)) (q (w 0x84517822104ea 0x51652a805f02a6 0x54630f87e11829 0x1f6044807d1225) (w 0x4c477c854f1c2d 0x1b140468913055a 0x11427980810446 0x271c39e8a5107ba))) (q (q (w 0x19ac1d786da8717 0xea46f187c31226 0xf562fe84f30de2 0xc842ca83db0db5) (w 0x54c0ab8997000a 0x25f411d81150312 0xd42aa86950cd6 0x17f41ea89dd055a)) (q (w 0x190428f8a3b000e 0xe2c2b0887f0ab6 0x13cc11184ed0102 0x1ccc30487eb0d8a) (w 0x29443a18747008a 0x271c1ee85e90e7a 0x2066be8a3a800b 0x257c0028a2f0042)))) (q (q (q (w 0x1cf452886f107ba 0x3fb2002c045138e 0x25c51743218a46 0x141908a3b0042) (w 0xf7402287330bd2 0x164e3873d14a2 0x244c2fe80351d69 0x15742ea8527000e)) (q (w 0x193c45f81d30ac2 0x1fac27684f30d8a 0x18842a68e16812f 0x17f427986c5006a) (w 0x1fac27685d5000e 0xab2190c021145e 0x88c3628321006e 0x1cf45288021145e))) (q (q (w 0x88e02283dd138e 0x242c5de8bc9132d 0x1bc3788e8b0f26 0x25c4af8005127a) (w 0x1cf45288021145e 0x1ccc02283dd138e 0x192c7818006800b 0x88c0028a4512ee)) (q (w 0x28bc3f584f309da 0xf7402287330042 0x2044e3873d14a2 0xf7439e8a510de2) (w 0x244a002c9c7008a 0x39f2022c16d02ca 0x1b7a040c5fd0d1a 0x193409e861d0b2e))))) (q (q (q (q (w 0x193466040978d32 0x29140408097000e 0x5ac5ef8c628447 0x11ac3f7841b0756) (w 0x2914111869d027a 0x21444b2432187ea 0x193409e832104ea 0x29140408097000e)) (q (w 0x74431a432187ea 0x28ec13a8501158a 0x24740d6438b81e6 0x3b3c6c2838b034e) (w 0x3cc51d8c4d0bf6 0x88c34e83f50642 0x19340408097000e 0x2063f7813d148a))) (q (q (w 0x20e44f98a630289 0x5440228a3b0756 0x1fbc09e81a7035a 0x20e44f940978102) (w 0x20404b80f387fe 0x19ec64281d2812f 0x36720e9c13d0352 0x2040e9822387fe)) (q (w 0x3ce079808083a7 0x31340178767013d 0x9c4133805f1476 0xbe09e81a9012e) (w 0xbc02fcd9d0101 0x6a2017c1d301e6 0x4f4200858303ae 0x20ba017c1d3005e)))) (q (q (q (w 0x361433581d3895e 0x31342fd816d1b4e 0x2cdc0a28a3b11ae 0x1b1c3f7813d00be) (w 0xbc0c981950102 0x20e4040402f812e 0x5141338a5480bf 0x28ec09e805f13e6)) (q (w 0xbe079802f0c86 0xeac09c812904f5 0x2063e78dda80bf 0x3e9204bc7d31f11) (w 0x29146ce8bff096e 0x75c0d481ad133a 0x10041e780811056 0x18da079c02f145e))) (q (q (w 0x28ec079814582ca 0x25c0178a2f0042 0x29546ce40f38802 0x37c2133c401032b) (w 0x99c6ce8bff095e 0x2040798647148a 0x10040108a3b079e 0x3672079c02f145e)) (q (w 0x3cc14c8267902a 0x291432386368643 0x11448986030642 0x8451d80f3053e) (w 0x2052079c02f145e 0x1ec0ef43218532 0x29146ce839b0642 0x5b404181a90c8e))))))))) (q (q (q (q (q (q (q (q (w 0x28bc0108a3b01e6 0xbe203dc401005e 0x36741cd83210e46 0x75c20080211476) (w 0x67c09c81291226 0x3ce0178a2f00f6 0x1c2ef8df50dbd 0x18ec78f85ef0a56)) (q (w 0x28ec02281071d9a 0x4e409489130042 0xbc517807b033e 0x262079c0f3148a) (w 0x291204cc5f30bea 0x3cc0d58647032a 0x4e4094804503ae 0x8451d840100f6))) (q (q (w 0x184203dc02f145e 0x291204cc6150132 0x4d4323897d0cfe 0x8451d81a30356) (w 0x244a079c02f145e 0x88c0ca41ab805a 0x5947914195948a 0xeb40ca41d78c8e)) (q (w 0x88e1ff887883bf 0xbc517802112f5 0x1f64475882a8643 0x65432383210c6e) (w 0xbc51780211476 0x1e540818a4c8717 0x3ecc030807d013e 0x28840eb807b034a)))) (q (q (q (w 0x142431b87dd03be 0xe2c0038c4f0c76 0x28ec32383211e3e 0x6540178a2f0042) (w 0x3cc1e5871280fb 0x18440288a4d09ae 0x41c12290070c26 0x18ec0ef8a2100fa)) (q (w 0x18dc3ee85ef0fa6 0x3c7c1c58007189e 0x8451d86470642 0x1f60ca802f145e) (w 0x1d9c30181ab012d 0x2674517409f8c6e 0x17c20d40f3805e 0x18dc31d87d318a2))) (q (q (w 0x3674522864701e6 0x28bc0108a3b02fe 0x27c0d4405f805e 0x17c0108a3b07fe) (w 0x18da04fc02f145e 0x8451d820b0bde 0x1f402f8275148a 0x5bc04f802f145e)) (q (w 0xbc51780211476 0x20543f08baa813f 0x329c28487ed0c7a 0x3b4c039832f0a8a) (w 0x19240cf81971442 0x271c0108a3b013e 0x24f41ff807b000a 0x29140178a2f04e2))))) (q (q (q (q (w 0x1603e805f04ea 0x2ce2017c239031d 0x10b40c7405f8592 0x169c3c6407b8312) (w 0x1d8c3bb407d8686 0x20d44ee8ad51b52 0x142c2e5409f8c12 0x40e27d861c81e7)) (q (w 0x7520cacc6b1fb9 0x1f3c415419f872e 0x6ae3e98260834b 0x1ab20eac0931bc9) (w 0x2d0a0efc5730afa 0x82e3ee8ea1005a 0x3b62122c7471b05 0x1f54470426184c6))) (q (q (w 0x1b843e38e0884e3 0xc860c7900700da 0x2d821c5c74910d5 0x27721d6c31d16f2) (w 0x12244e488371a4e 0x1d419043d59aea 0x27445c88117031e 0x1a2470c8967045a)) (q (w 0x9440ff8311128e 0x273c410879b0aca 0x27541dd8b4b1b52 0x20dc41c89dd130a) (w 0x34920ffc3d51396 0x9c41f4425182f2 0x24c15140a38146 0x27443258eb48547)))) (q (q (q (w 0x274c0be832d0202 0xf9c49b87ff00b2 0xa8c10481270146 0x120c25d8c9304e2) (w 0xfdc39988211e8e 0x27240ed840f0736 0x1cf44d8865f03fe 0xdaa051c3d513b2)) (q (w 0x26c409289d11d26 0x7fc4e484890aa6 0x26c43ad88b48203 0x49476d86350f7e) (w 0x2844e884ad0b46 0xe543cc87d906d6 0x1b64058883117f6 0x28c24483d50202))) (q (q (w 0x7fc4e4872d125e 0xacc4a589d68143 0x1f6c5bc8c35050e 0x2fec3c787cf0fae) (w 0x12241ea89d91062 0xe6c4088c9307ee 0x7fc4e481db04de 0x3fc5bd89d28147)) (q (w 0x26c4092806f13a2 0x251c4c089270146 0x88413a826304ee 0x1b9405081ff1392) (w 0x2724396892f0142 0x4944e840a183fe 0x277421e89b1013e 0x272405089d5106a)))))) (q (q (q (q (q (w 0x8e4190409f83fe 0x28e0388fd88143 0x3a4207fc5c32009 0xfe426087f70f5a) (w 0x384c0f441018912 0x1a6c76c41258382 0x8263cc8a3883ff 0x1794347869f0f6e)) (q (w 0x28cc50b8ed70ef2 0x1fec39987350e76 0x1a3c34f820884e3 0x1fec76b8755163a) (w 0x8e401f42098bca 0x19442d58953022e 0x1a7c4b981251472 0x28dc339868f0d46))) (q (q (w 0x28cc37281ff1446 0x36e201fc5e50412 0xef468b85f3209e 0x179c669888b051e) (w 0x108c26e81b91eea 0x209451186570fd2 0x1dfc6f986e9103e 0x27f451c85870bbe)) (q (w 0x1bb450b87fb100e 0x22344b941259466 0x1fa45a5809f0652 0x13740dc876f103e) (w 0x364092800b0dca 0x28cc01f8a170ff6 0x36a451c400b84e2 0x2e005868f0d3e)))) (q (q (q (w 0x20c401fc0030f75 0x1a7c51c87990bae 0x3b5c3bc8c3d0d1e 0xfc41241258ff6) (w 0x28e42ef869f0efe 0x3e4445b87930052 0x279c092800b146a 0x88c04f400b83b6)) (q (w 0xfe2ef86e48053 0xfc06c872d1471 0x2c51d883713ce 0x7fe3f18a9a807f) (w 0x57e51c879902bd 0x2e12104c6a10d22 0x19cc10489730242 0x1a64346815e8413))) (q (q (w 0x154c72a82091446 0x28ec41b89e7007e 0x1b4404f403f8016 0x20dc4f3803f02bf) (w 0xada01fc00b1476 0x8ac4c6420987f2 0x200c0378a9d031e 0x88e1cf88751266)) (q (w 0x1c7c22385b508e9 0x25cc34186770e3a 0xa2464886111fde 0x209c3e487cb050a) (w 0x12fc21183c3078e 0x8244a9811d0446 0x27c4de8a350e7a 0x1b4424485530716))))) (q (q (q (q (w 0x3832138c9fd146e 0x1f2414282891fde 0x27f451b83c3078e 0x177c10a42878e7a) (w 0x3643828a39135a 0x85608382970d3a 0x8541118b71050d 0x27c51a820912a6)) (q (w 0x26f4368838b0e5a 0x88e3468edc842b 0x288a143c663013d 0x12242a98271042a) (w 0x28ec41b89e7007e 0x343c499400b8016 0x12fc72a836f073e 0x254c107809f187a))) (q (q (w 0x1cf444e8d6707e2 0x3e4451a87fb137a 0x279c51d84670912 0x2c5188839106a) (w 0x17943a782dc8017 0x18e2f28062807f 0x63c0a98bc7052d 0x254c4de806f031a)) (q (w 0x217c1c68810842b 0x2c4c11082150736 0x9dc499826f093e 0x28ec41a8a310016) (w 0xa5c0c7427183b6 0x8541cd88110292 0x8841388a1700e2 0x127c589895304de)))) (q (q (q (w 0x20d451882771266 0x52600581db1476 0x856347869f1471 0x28ec138c6cf013d) (w 0xa3e0a489e7106e 0xa5e6d48215102d 0x1d6c66984dd142d 0x1b7452587a91caa)) (q (w 0x28ec00581251466 0x279c41c8a31106e 0xa3c09084230292 0x1b7c2ef8a388017) (w 0x18a44b9800b0382 0x2c466a8781104a 0x1f9c5118da9042a 0x28ec41c8a31052e))) (q (q (w 0x35940a489e7106e 0x5244f388371476 0x49622a809e8017 0x52603c8835145d) (w 0x244a10ac3671061 0xeac3f78ccd11a2 0xa3e1f886630e2a 0xeac1478315114d)) (q (w 0x4c46c6428f87e2 0x8ee11d88ee8263 0x28ba14bcb8f1279 0xfd420d42b78cfe) (w 0x1b6431b42dd8fa6 0x64c0a842198432 0x28ba0a8c7ef0332 0x17420ccca3b0042))))))) (q (q (q (q (q (q (w 0x9bc76f43118966 0xca634c8aca8643 0x1a21b5c5210aad 0x234404f40698136) (w 0xe361f8809e8717 0x17a1ddc3a51fbd 0x1e3202fc3f70ea6 0x398c15181d50a96)) (q (w 0x76c1fb839b0eb6 0x1c941a841d58bca 0x1d3c291876a8547 0x2bbc43686b486a3) (w 0x20c43ed8194877b 0xd440ea848917f6 0x421a8c5e50c8a 0x308460f86e90d42))) (q (q (w 0x14741de43d584de 0x3ea21dec5730afa 0x6241edc09f1702 0x10ec3c883c687bb) (w 0x27c1ee893f12a2 0x257c14b89c687bb 0x1e940a9828307ba 0xb0c24285a50c6e)) (q (w 0xe541108277096a 0x39b436f80110fb2 0x1cb45fd88310162 0xfe41ea83bd0912) (w 0x19140ea835107e2 0x30020eac5e503b6 0xe541614297865a 0x156c01f853686a3)))) (q (q (q (w 0x3401685730bca 0xa2c1e343bd89e2 0x25c44dd8a270876 0xf561db83db065a) (w 0xf543aa83bd0465 0x1d3c18843bd8016 0x280c0838a2903f6 0x26ec513828b08de)) (q (w 0x26f42378a328623 0x9bc188801b023a 0x6c01f860c8037 0x2b422080b50ede) (w 0x17941fb83bd0d42 0x76c0ea819909e2 0x17c0ad40ad876e 0x15cc006875b0126))) (q (q (w 0x14441de405f89e2 0x6642f2805f015a 0x254a02fc1db03aa 0x4ca056c9510496) (w 0x19440488f2b0342 0x4ce2788573001a 0x26ec4c581e71261 0x2f1a0adc32d052e)) (q (w 0x27c368826317de 0x75409980ad00be 0x3f34505853680bf 0x15cc02f864b0d32) (w 0x17e0ea800d0bca 0x12243968e930021 0x68608e8b848267 0x25c202fc05f0265))))) (q (q (q (q (w 0x28b2099c973065a 0x3a4c0eaca39065a 0x27a125c4890e5a 0x108413f898709c6) (w 0x9fe0bf809d04ee 0x9fc7a482750411 0x133c26880630ab2 0x5400b80b9007e)) (q (w 0x1794244872d1d26 0x13c02683ec80c7 0xc1c32580628413 0x18e02f800b0496) (w 0x2292125c64505e5 0x19140b98bf71e3e 0x3c1c538801484ff 0x92a188c64502f6))) (q (q (w 0x17c031831104fe 0x92e0bd8ca280c7 0x19141258f610ae9 0x9fe32583288497) (w 0xc4651a832d1451 0x3d43ff88d102f9 0x22a413f826104ea 0x98632583070d32)) (q (w 0x24ca194cd31013d 0x56c4c689bd03ce 0x3961cf80e482b7 0x3940ad83f71675) (w 0x164029804d015a 0x54c2f2816b02ea 0xef61ea800a80a7 0x7cc3688745013e)))) (q (q (q (w 0x6640ad8277073e 0xd4440a41f383b6 0x3d405681f30eb6 0x15d40b1817101fa) (w 0x14e130815300a6 0xfdc3ad83510499 0x1dbc03e801a83e7 0x12fc223879b0f76)) (q (w 0xef413786a10a22 0x17942448bc7013e 0x18343a281db0332 0xacc298401b8e8a) (w 0x8cc1f789bd1466 0x56c15683b1052e 0xdbc1cf839510ea 0x27c24483110036))) (q (q (w 0x282c02981f3178e 0x1674505810080fb 0x2b413a8651159e 0xb5203ec5e500fa) (w 0xfb42ba839504b2 0xfe479882e50982 0x98c24381f30ca2 0x8cc0dd83bc8203)) (q (w 0xe7c1ca8875055a 0x404056803f0036 0x121c13186d1013e 0x76c0cc81f300fa) (w 0x2eda00dc0530ae6 0xfbc2ed82d506ce 0xecc2ff81f31416 0x12245e381470d2e)))))) (q (q (q (q (q (w 0xc1c454827f04ea 0x92c029801b0c96 0x63200dc05f00c6 0xfe4a789b9169a) (w 0x1fbc1ac848305cd 0xfc271809f0756 0x9dc4a7896f02ae 0x1b94110827504de)) (q (w 0x262434c85df142e 0x14e13186e4807f 0x6c34c85df007e 0x1cb4749843e807f) (w 0x6c01f848900bf 0x18e396843e807f 0x3b1c03ec8b510d9 0x17ec31f8ecd00c6))) (q (q (w 0x177c34c86de80c7 0x6c01f863f00c6 0x1224176805e807f 0xf0a02fc01b04de) (w 0x76c510843b11fa 0x25bc2dc8329142a 0x6c01f8a1500be 0x309c79185b680bf)) (q (w 0xfe40b786470f82 0xcb450b805f04ea 0xfe00d803f142a 0x17e08788350041) (w 0x2bca031c66f10d5 0x2862056c3b302c6 0xa3c0cc4101906a 0x7ce002895e82b7)))) (q (q (q (w 0x25c2125c2a51181 0x3982126c67d0d02 0x57625d815d1132 0x7a12cc0791461) (w 0x7e5018dc30b22 0x8da130c4950759 0x278a11bc79f0a52 0x9fe4f589e51156)) (q (w 0x3402017c117005d 0xa3e5108997045e 0x252214bc8f903e1 0x1a44008427f84fe) (w 0x4841e342e78d42 0x7ea183c28b0876 0x2e9c4c143598896 0x44476810286cf))) (q (q (w 0x35482d86e28207 0x7e40fd43ad92d2 0xece2fe88fa83f3 0xef64dc84dd1375) (w 0x86e061849d0435 0x29a43ed88e507ad 0x5440443d59056 0x21dc0e881aa87b7)) (q (w 0x9a435a41d18f9e 0x15f42b986df0dce 0xfc611c866487bb 0x27a139c4f504e5) (w 0x307c065440f88a6 0xdc4210c8b11dc2 0x5a4754442d893e 0x1eec3be875c82d3))))) (q (q (q (q (w 0x11062de85290632 0x114e135839f1e1d 0x1156399886b1afd 0x118e41a81db138d) (w 0x1962233cccd013d 0x3452235cec50ebe 0x1f64310446f90ea 0x55c05144758f9e)) (q (w 0x1b942878e5a88fb 0x13846ba813b1386 0x11f44bf8371091e 0x26fc31f89bd093e) (w 0x2a2c4a28baf124a 0x3112245c60908c6 0x4ec37244958f9e 0x17ac13b84891d26))) (q (q (w 0x118c4df84550916 0xb644df413b9372 0x11f44de42d988c6 0x251416c8925085a) (w 0x26fc09d842104ea 0x28a22ac9b908c6 0x251422a8c3702a6 0xb64492842104ea)) (q (w 0x118c4df813b085a 0x224c04f413b9372 0x26e4038822b1a62 0x32a16cc13b1376) (w 0xcdc3e787d708f2 0x2fec7498d75097e 0x20541ca872d0912 0x26fc13b8e850bd6)))) (q (q (q (w 0xb6616c892508c6 0x18ac37281c90431 0x1f6406585df02f2 0x13841c38d7504be) (w 0x25fc1b8848f153a 0x205418b849f05b2 0x4ec4dd832d137a 0x2fd210cc463137e)) (q (w 0x32c45b8f071142 0x9d42268c1f0bbe 0x26f410c89450c8e 0x26fc09d89bb065a) (w 0x118c4df801b08c6 0x1f1c15a8bac8037 0x228209dc11d0f92 0x2a45e680df00a2))) (q (q (w 0x13cc41440ff81fe 0x1d3c44042198c9e 0x22f42c986de856b 0xb6678385250ece) (w 0x2c8a19bc143013d 0x7046d480cb0bbe 0x26ca065c837138e 0x32e065801b8036)) (q (w 0x270404f83bd098d 0x1fec4dd8e1903ba 0x77434f834c83bb 0xda46d487931afe) (w 0x25143228b4b19aa 0x32e065863f0c8e 0x26f20eec8370035 0x7744e380790196)))))))) (q (q (q (q (q (q (q (w 0x26fc41c801a8197 0x3bd4416401b8196 0x4d404f40cb8f36 0x7762be824e826b) (w 0xd62127c3af013d 0x1f3c62c41438286 0xd6624d825e869b 0x29b21b8c3ff013d)) (q (w 0xbb451643af82a6 0xbf41e58300877b 0xffe22e809e8797 0x27a152c2a5013d) (w 0xf4404f42998532 0xf661ec809e87a3 0x27a1e9c3d3013d 0x114404f4421888a))) (q (q (w 0x4f609e809e885b 0x27a1ebc3d7013d 0x29bc04f43cf879e 0x114652e809e888b) (w 0x5320a3c3b7028d 0x4fc04f414d876e 0x4b6096809e827f 0x27a094c129013d)) (q (w 0x1fa404f41398272 0x11763f7809e88ab 0x27a231c7ed013d 0x100404f43fd87fa) (w 0xa7e14f809e8803 0x27a1f9c3f3013d 0xeac04f43f587ea 0xa86150809e8757)))) (q (q (q (w 0x27a153c2a7013d 0xedc20242ab8556 0xab61db82ac880b 0x11a2158c3b70561) (w 0xf3404f4469876e 0x11e65d2809e879b 0x27a225c44b013d 0x30e404f447d978e)) (q (w 0x127663e809e8917 0x27a256cc47013d 0x2f7c04f44af989a 0x12d6393809e8967) (w 0x27a25bc79d013d 0xedc64944b998ce 0x133646e809e898f 0x27a27aca07013d))) (q (q (w 0x29cc04f44fb990a 0x14766a6809e8a17 0x27a28fc68b013d 0x214404f45219076) (w 0x14c6438809e8a47 0x27a2a5cccf013d 0x3bac04f454d9bc2 0x154e6c2809e8a9f)) (q (w 0x27a2acceed013d 0x3dec04f45659cca 0x15de74a809e8ae7 0x27a2c1c3b71d41) (w 0x38bc04f459391ae 0x165e6f1809e8b2b 0x27a0a5c3b70295 0x125c04f44c98992))))) (q (q (q (q (w 0x16967d8809e892f 0x27a251c4a3013d 0x21ec04f45a7a046 0x15e62bc809e8b73) (w 0x27a254c4a9013d 0xedc36445cb993a 0x176e52d809e8ba3 0x27a2f3c3b70f21)) (q (w 0x11c04f4305860a 0x6d60da809e808f 0x27a05bc0b7013d 0x3bc04f45158a2a) (w 0x7660ec809e81df 0x27a1bcc3b706f1 0x136c04f43a98752 0x17b6434809e89b7))) (q (q (w 0x27a101c203013d 0x173c04f426584ca 0x17d61db87fe8b9f 0x27a0d9c1b3013d) (w 0x230c04f460d91be 0x18b6463809e8c27 0x27a10bc217013d 0x22ec04f465191e2)) (q (w 0x197e1db88888caf 0x27a05ac3b70169 0x106c04f42fb85f6 0x7960f2809e8837) (w 0x1a5a296c3b70a59 0xdc04f4661876e 0x198e35c809e806f 0x27a002c005013d)))) (q (q (q (w 0xedc10540818102 0x25e04b809e8417 0x27a332c96d013d 0x56c04f41f383e6) (w 0xb7616e809e82b7 0x27a125c24b013d 0x4c404f415182a2 0x5760ae809e8263)) (q (w 0x27a337c3b711cd 0xf5404f406980d2 0x8661db821887ab 0x27a0a1c143013d) (w 0x2c946e7409f8796 0x191c0ee43b789ca 0x1396038859e8797 0x10322c7c1190b1d))) (q (q (w 0xf5a206c0150022 0x167e40d82830846 0x71a2f6c5150bd9 0x1904674467b8cda) (w 0x167c381467d8bf6 0x1a3433e80168b3f 0xe0a340cf150d32 0x19f400a801109a2)) (q (w 0x3c5434686990d02 0x11fc51446818bf6 0x95e12b82ec88ff 0x100609c8401079d) (w 0x29a21dec5bb0779 0x18ec31b85091d92 0x200441545bb8c8a 0x8608780208d0b)))))) (q (q (q (q (q (w 0x1b9c0cf82e704f1 0x1e0c2ef87bb0dbe 0x1cc4319852919de 0x20c41f283170fae) (w 0x1e4c45b80b11d1e 0x5cc0bd891102f2 0x1a643468cee8c67 0x38b40b782dc8d17)) (q (w 0x174e2e983dc8d2f 0x1c2a14bc29703f5 0x1ae6277877b0eaa 0x12ea23ec70d08f9) (w 0x216c2b046c98712 0xc3dc46cf8eaa 0x1fe415146d19782 0x4dc1af42a387f2))) (q (q (w 0x1c4c1a1803a826f 0x1e4005403b8552 0x278434e8a4486bf 0x193c4ff44338866) (w 0x1aca36ac8bf0856 0x17541ed46dd8b32 0x1b5445f85fd0b32 0x1ba43aa82188dd3)) (q (w 0x166c2de83da8433 0x1fac3ac8ab10aba 0x17f43ee864f09e6 0x86436a88bf0856) (w 0xf6c2df882a8433 0x1b5410c854f0b32 0x86645f87d90bfa 0x15842ab808509a1)))) (q (q (q (w 0x153e4378d9c8857 0x21fc41b886f13d1 0x1a4c02d805d0a9e 0x1bd404280150aba) (w 0xc9c2cc86090a72 0x1d5421585d50bca 0x86445f87eb119e 0xde2042c4f30c9e)) (q (w 0x13542ae86b30136 0x179404284d10b02 0x233c3aa842b0b32 0x8642568137064e) (w 0x13cc3f588bf0c9e 0x113c3bc84e6810b 0x20dc1a941378d66 0x3b41334219948a))) (q (q (w 0xac04e821909e6 0x17f4349866b1d6a 0x17942f485d5026e 0x13cc2ae85570b32) (w 0x1b6a10cc755010a 0x17f43358eb501f2 0x14dc36284ed0d66 0x189c03c8267920e)) (q (w 0xc9e36382190fd6 0x13cc675878b026d 0xab21a9c9ab0eaa 0x1d141a880350736) (w 0x3ed21a8c7550466 0x3c7c40a85f50efa 0xd4c6ce83510d66 0x1d5404284f31f1e))))) (q (q (q (q (w 0xc9e193800b0d8e 0x99a1a8c69b04b1 0xc9c1a882190fd6 0xb400b84d084cf) (w 0xc9e37886c509be 0x1ef2059c5e50165 0x2cc04e86e701ba 0x1d542f28e91010a)) (q (w 0x25dc34c832709e6 0x2ce10c826711b6 0x24c015820b1d69 0x236c05980dd89e6) (w 0x2a62059c75504ce 0x3e3c3aa80dd0bea 0x2a6210cc0b3010a 0x1a12133cf8f01ea))) (q (q (w 0x160401a870f0f4e 0x8642b086dd04ce 0x2cc7c7868106a6 0x1aca059c75509e6) (w 0x1f7404386b911b6 0x14b475a87750cde 0x1fac059800d0cc2 0x2ce3aa808509e6)) (q (w 0x1f742ff8679028d 0x1fac059861b0c3a 0x2ce3aa808509e6 0x1ae40438ed50029) (w 0x1f742fe858309a6 0x1fac30d8bd111aa 0x866059875509e6 0x160c26985d50995)))) (q (q (q (w 0x1d5427985ff07b6 0x542ea836a84cf 0xbd42618d9c864f 0x1c2c2f487b5013a) (w 0x246c2ae85571686 0x7bc0f684d109aa 0x1fac1338eb5025e 0xc9c354869d010a)) (q (w 0x2cc10c86a70d2a 0x1b3a04ec4f30eaa 0x86434a809d01ba 0x2763aa84f30166) (w 0xf6c19383a90af5 0x2cfc75a83b30fba 0x19443aa87eb066e 0x4da059c4f3013a))) (q (q (w 0x134c2ab86130bca 0x1d5426885750af6 0x2cc279809d0ca2 0xc9c2ee88568167) (w 0xea43ee850a81bb 0x13cc06e80b2825f 0x2ce3aa809d025e 0x20546ce87851489)) (q (w 0x20ac3d3870f054e 0x184c335878b12ee 0x2cc2c088570bfa 0x1d5404e8651025e) (w 0x8c4df409d89e6 0x1a011c975126a 0x175441a8d9d0e5a 0x274320835f0bba))))))) (q (q (q (q (w 0x33bc1b389688167 0x4be2418ade81bb 0xf6a09bc97912bd 0x25d20f6c5ff0bfa) (w 0x41c08a85550d2a 0x27a20f7c08512aa 0x13cc0768837102a 0x3b63208259148a)) (q (w 0x86604e864b0166 0x1194193c22b131d 0x26fc0378023031e 0x7bc1944023926a) (w 0x290c41b89e90046 0x17a43208259148a 0x17540f680b312aa 0x21404e864b0bba))) (q (q (w 0x1fdc4f440238432 0x2ce3cc8837061a 0x3b604e864b01d9 0x7be2ad85c111a5) (w 0x82c35c83db0076 0x17fc2fe86170b06 0x13cc3f587d90fba 0x27407680230eaa)) (q (w 0x82e3be80b08077 0x13cc01684070ab5 0xe543df42198eaa 0x1d541058219055a) (w 0x3b441b89e90046 0x192c3208259148a 0x23dc4ba420b813a 0x8c27980b50d4e)))) (q (q (q (w 0x3b43208259148a 0x21404e864b12aa 0x50416d82ac8433 0x23dc4ba86950aaa) (w 0x20dc4f480230eaa 0xec042895501da 0x290c3208259148a 0x27432582830432)) (q (w 0x2c3c12f403b8416 0x1d54279870f0efa 0x1341f740ed8076 0x234a026c55b009e) (w 0x1df40768a430f32 0x8cc5a1870f0fae 0x192c3aa84f30076 0x16c07b403b813a))) (q (w 0x2914194878481db 0x274325864104b2 0xa9c387403b8076 0x13cc1bf40f78efa) (w 0x82e3cc8c488283 0x2efa10cc5fd04cd 0x19b440a810908d2 0x99e58788010d2a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,12819341489),(2,138548733771828),(3,1135026966690889852),(4,16617074122983131224814913216523157510),(5,1753174),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1376296),(15,802216581328720587424027410441),(16,8322211925),(17,125908377280713),(18,17614360203194986091019809019274780693),(20,106113610752052),(23,382841704400756744),(25,116561655931021),(27,15504023604),(29,125908377215072),(31,15101075528),(34,9298127371192272715900),(35,127004935634996),(38,574467049787519346392629133447),(41,1013430876397641887),(42,1035923583082487951),(47,6510272597),(49,127006546526368),(50,391835709717291015),(52,8449514115398290841652),(53,238713322386694149),(59,1044961020786090148),(60,2072663),(61,123615875086324776118198292),(62,69521536631065378140201094),(64,1130504672546816052),(66,125908377215129),(75,950360687451996212),(76,32039928803546089866297350),(78,125908578640073),(79,70124191552762044386181172),(80,1159776238524356701994689292209312920198389780),(81,328779816906178577),(82,1008893737839919200),(86,12953264275),(88,172),(89,8560298170330706321504),(90,567043036587551853609265463349),(91,544749234256599736110021771316),(92,981897982155915292),(93,130857387475110),(95,711647910324084761),(98,7637807818416556556433),(99,5608368697541545656344),(101,137454792868015),(102,131402243891334),(103,391830211957825556),(104,9335083872346448502804),(105,15089819494548301324294),(106,1013398437112578076),(107,1008859096579031064),(108,123709823770784),(109,454899300049461268),(110,544757093492074487237017059356),(112,4612176961917619044372),(114,8301971688004395319432),(116,968368488556241041),(118,109414159106183),(119,702645657999228956),(120,9297848146915528573052),(121,3837359664329499680776),(123,1044961020786090036),(124,896314743211597958),(125,9335151503865624060082),(127,569512871704852527901645709457),(128,123158725107784),(129,65894427121817113412665477),(132,16778739884),(134,14942245541958624911366),(135,16979255381),(136,9261337509272361509036),(137,730406688509696678035254820870),(143,57128534180344007165771912),(146,139101174472756),(147,123708548587673),(148,84122639949876),(149,959380530352267398),(150,86321663205428),(151,869298094524956841),(152,9298118361792853803060),(153,1013427578130890780),(154,86321931657268),(155,9297843639466133823521),(156,84122639835188),(157,454917993894682649),(158,117108257234996),(159,86321663090740),(160,139103590588617),(161,66498779175494311507755060),(162,972895731106128019),(163,5756068780064155664437),(164,116554742816852),(165,954848893111279669),(166,7822104116319625445429),(167,3837251565841264443409),(168,64382088985431893978685492),(170,106114214764697),(172,463922444504342535),(173,1135024766794563636),(174,58337681405931763532873780),(175,12953321524),(176,139102986444973),(180,65289927228437564365152404),(192,1139534412461113501),(193,869278299288141848),(194,16980091037),(195,118761685917903),(202,8818579599613415014568),(204,138552828133500),(207,12483698833),(208,414377898519330841),(210,2007278),(213,9039940542793661399240),(215,1044962122311000230),(217,7121289979352054923316),(218,783720903834050612),(219,1130534363924660398),(220,3984965150914137202761),(221,510088727061811315073701036176),(222,8080529676185585819798),(223,1126020867819806867),(224,139103322202328),(231,126459139653737),(232,1103508367040241864),(233,137451907031201),(234,8302016735550037934284),(235,123709487784083),(236,6789185535630768283700),(237,2072769),(238,1035948325315731656),(239,1135030266232471759),(240,837758051981418645),(241,1062963875161890992),(242,1044961022799355956),(243,184664628830322705),(244,9335034403677772824780),(245,106115624312989),(246,117112150016204),(247,619040145015005676241807573128),(249,138546787024920),(252,4462669912998103529001676059066508),(255,4401661725080231793040068067368996),(256,1892545),(257,139102986289204),(258,1013431426018943123),(259,869283249036984348),(260,104465953792135),(261,15235408062),(262,1409183),(263,16980123837),(264,8781690629361354981542),(266,12752117927),(267,92919001309236),(268,69218862436284605572087861),(269,788217906391629969),(273,8302021240249243934873),(281,125907840344228),(283,127008090284239),(285,3578997135614385790996),(287,711654512695975969),(290,360328107062009881),(293,7121289984299857125428),(294,954848891298914397),(295,12013690932),(296,118211795820703),(297,262471096758649569837196713990),(298,9335047910077265846336),(299,123708816744605),(300,139103255052384),(303,1794238),(304,73753035326200004061315244),(306,6235706646177697013812),(307,9298154429078081732661),(312,2072628),(313,4706088545755149238312969694134405),(317,896317492863058052),(318,2535563671855448907461402672087084),(319,564564738362135384879714967593),(320,106114818818201),(323,106115557081140),(326,454917443333464069),(327,623982231920542016982971785238),(329,10773132750418941878276),(330,10773348923201055662084),(331,465521675725584822268471689356),(332,95119098552372),(335,92919806599220),(336,125905424130100),(337,1035934029919518873),(338,95118829854772),(339,125905692565556),(341,125905155432500),(342,774711505958502453),(344,1026915284114505781),(346,127008694149296),(347,9298113844446847803421),(348,463926292795170823),(349,32038674249289998237229062),(350,7969898772232433639560),(351,1040429382202810518),(353,1044947826982125741),(359,1130530513351966886),(361,127008761307271),(364,68917073725762762758594695),(366,950343644082241588),(367,869295894964707481),(370,106114617434265),(371,1013431426018943109),(373,5829873724570430832665),(374,123708816752797),(376,722987208486467894123423760388),(377,972895726811005060),(379,1139534415213011140),(381,8560329707622189310004),(383,138553499058300),(386,5608481308422950846488),(387,4612140928722553610269),(388,2028451434957481429006789376000004),(389,127006881947814),(390,127557242003632),(391,139103522553920),(392,1035951623716372582),(393,1126004367360303142),(396,8781695134059420057773),(398,12483674284),(400,1013428677709930653),(401,1139542113203749021),(402,4575283464424686755886),(403,8264852966541776592913),(404,1581108),(406,15100207189),(407,3837359656632179826705),(411,117108525670452),(420,15504023718),(421,436871705521192977),(422,1130533264211607716),(427,454914145738465353),(428,1794207),(429,76472675126447617643716628),(430,1071980420265459854),(440,106115288473652),(441,436878302859436054),(442,1139541563448033500),(443,869299194304897169),(447,139103590490308),(449,1013428127752855750),(451,12953313437),(453,12953116724),(454,12953526324),(457,16617114724943864843084474491370414088),(467,17613974854745491238302311272268480516),(469,1466420),(470,68010047274609820226289692),(471,83019436843059),(475,454910295165534213),(477,549493036447866899),(478,557137098421634063208878940244),(479,16980123820),(484,1008886589873487937),(485,8486515704233505390745),(486,103914923008052),(487,846777896022474804),(488,9002857885867223318580),(489,9002857885867223187508),(490,4949497273177606369822657660223540),(491,9002857882567748780084),(492,828757449729155124),(494,76170628643448889009627289),(497,128108608250023),(504,702640711069343769),(505,12416524340),(506,12416393268),(510,106115288604724),(511,103915459944500),(512,6936736970222039244852),(514,864792844556238901),(516,2109620688057955812204622354128902),(517,139101643276318),(518,981897982155931678),(519,106115556941876),(520,12752134319),(522,1040432680938971271),(525,1098979474215698484),(527,1532059),(528,106115557187636),(531,106115221553312),(534,106115557072948),(535,1026943871617933408),(537,76170481055921719178928181),(538,869283245211238428),(542,16980123817),(543,981897982156275784),(544,4827753292513626643861474412699816),(545,1837536825003573292),(546,56825417196149820548546612),(547,106115557081245),(548,8264843959344669401113),(549,103915527053364),(550,1013428127618572441),(551,124809201172684),(552,6936804526965497307188),(553,7674768878700193783944),(554,16980549684),(556,1130526666605101260),(557,6161680951611394547785),(558,16443416628),(559,17614380569785721819540063253036343300),(560,532377689335526381674393968648),(561,16443547700),(562,120410818732189),(563,9002857885867223064628),(565,4949462606927423678456619527766164),(566,127008962699471),(567,869298094659068061),(569,103907405889556),(570,1130522268021588116),(571,463926292124311588),(572,7084401000295847854108),(573,88859885128367218314510359),(574,869278849581105204),(575,126458064961601),(576,14429986969),(577,12953575596),(578,123709353992393),(581,846777894210412596),(586,1130524467044843668),(587,117109330845748),(590,10671562804),(592,14430150809),(593,125904350126132),(594,15504023687),(596,8301904131261742612532),(599,968391031027605556),(601,5111771392894879038907413972549684),(602,139100905914420),(603,101166613708852),(604,8449437545956878884916),(610,80273342496835),(611,1135011021691519029),(612,7859218305039585189940),(614,1139503624390484020),(615,108311694327940),(616,109411205955716),(617,116008275722372),(618,124804368744580),(621,4787215711312250152694669764755508),(624,13893116063),(625,391842306719981593),(626,328791911802544145),(627,71335183677961896652873934),(628,30225949719762040749342724),(629,11953940565911451246596),(634,604183654732187160241427783732),(637,65289853477490067149840436),(640,1135012671898640540),(641,626466576952128180762808254664),(642,1026937276696404117),(643,1026937276964839556),(645,7969952822025367101492),(648,123708011643037),(650,860280448097615924),(651,51682885181459),(652,12027664488512367419398),(653,864771401797632125),(654,869298640253255708),(655,8412152194057900466201),(656,7859141735599918260276),(657,7121303501146523074612),(664,139101174431796),(665,963883583378350214),(666,1035941177416278150),(667,1035945575865442438),(669,238715522013962260),(672,495452590638293065),(673,802216581217963555740656402436),(677,4624934140076169104380334099824692),(678,40546078726348824873525280700976234548),(681,73751743860435316169031732),(682,8449599694789079015572),(684,968358592548855860),(690,8449437545957482864692),(691,3800484196624749502471),(692,328798508603834385),(693,1139540462862049430),(694,105563317837848),(695,138001461330070),(696,2150185501824687082370019671310342),(697,70124486700667223738982452),(698,112709740839044),(699,7859141735599247138868),(700,94568268873780),(701,113809252466820),(703,9335151505515361149124),(704,120406322233476),(706,1139544861311647931),(709,292749920375586836),(710,468429892288651341),(711,238718270792998917),(713,990910129816936500),(714,65288783381669163299807284),(715,959376132037197876),(719,332145168439848297944916744256970683875380),(720,130854635896998),(722,96217536315444),(723,104464947265588),(726,468430991934496847),(727,954847243776589908),(728,468430992672694351),(729,702645111263600673),(731,7969961797884849471620),(732,139098758258740),(733,68010010358580581638135906),(739,69521647351997886754103337),(741,91269733990452),(742,1026944424730042468),(743,73751264114412434973990920),(744,8264825944947502260245),(745,76170628643448888942469273),(749,104465953898548),(755,702645110458195989),(758,1040424433192435764),(762,5756068781163868618805),(764,257522661627167865631523676169),(770,127006478434344),(771,13503485092948265779270),(774,7859159753297231028276),(780,1035951070872674400),(782,990910679573102740),(783,73752444949314401802985605),(786,139104060408021),(788,139100905914525),(789,8486470663288825381011),(790,1126034062429536308),(791,67625804152854),(792,7859114700806403817619),(793,69823768085957487340216384),(810,896324634721984520),(811,139103389237300),(814,8560302678878136615108),(815,9297843628468399939605),(817,869292596161462324),(818,1098971227744149556),(819,124807321944214),(820,144296839433610434885571216589253932892164),(826,1035953273654026336),(829,995397782834741403),(830,118211795869897),(832,123709488275657),(834,1949915),(836,16980345045),(837,8302030245798761463872),(843,972895727280881716),(853,104464745938995),(856,1135030266232471708),(859,486444288650321940),(860,1099004218328064201),(861,869295894964732061),(864,7637807818416556523665),(865,255046176790539395337235800130),(868,869299194305118383),(869,118211594494105),(870,3726625148993387438100),(872,1139541563448033469),(880,88557542911920581306949641),(887,1026935627428962436),(889,15436906723),(891,105015844151461),(892,31435797881075160949530649),(896,1139532216055480416),(898,1031444175731146949),(902,84122774044758),(903,1062977070777794724),(908,15089733919008555704326),(917,1013427578131185728),(918,1794241),(927,3800421132488487018521),(930,125907840344240),(933,328798508603850769),(934,16980222109),(944,972895730300821651),(946,8265100695865148883040),(947,118761685328007),(950,11678351519),(962,123158188236896),(963,1035953271506542656),(966,1135037413527748780),(970,454910296508121096),(980,127557309030589),(1009,3837377681477190885412),(1017,1067461420562309221),(1018,905329639316308121),(1019,15973490865),(1022,869299194036592800),(1026,116011228922022),(1029,102816686637222),(1030,477891100414143735453085933638),(1034,1581228),(1035,16980541660),(1038,1130533811484336284),(1041,9223840467846710214678),(1042,139104060407996),(1043,382838957635182617),(1054,1751936540138848260),(1056,1769950938648330244),(1057,1022421580360491158),(1058,1022404536722145412),(1059,328789163828871193),(1060,3136275284443231625238),(1061,1135033563357347945),(1062,1842008532686258180),(1065,1135033565236396137),(1066,7895918115861831000198),(1068,1040435979473903751),(1070,3837377671030823395333),(1072,68723436593188),(1073,391830211957825544),(1074,71939646596776410226475208),(1075,9335128984766095556636),(1077,15571148993),(1078,123709488275654),(1079,106114013405334),(1081,833250047998459944),(1082,12953534641),(1086,414377898989232148),(1089,3219749),(1090,10810269458237556883522),(1091,1071980420802355398),(1093,3837386691974577856580),(1094,382843356084346909),(1096,50583239294995),(1097,382835107532316680),(1098,69521167673662057521266822),(1099,3350823),(1100,15503728817),(1101,562979093835128857),(1103,8486470657790193090694),(1105,1842030525603495980),(1106,981902929958609095),(1109,3726625148993387438105),(1110,15052921508301967499268),(1111,1013427027301343385),(1113,8265109703064537825376),(1115,1892571),(1116,1013428126947205273),(1122,9298203975272059240620),(1124,9003042556542897758381),(1127,73752444949314405024342149),(1129,16779165868),(1132,3136275291041106698257),(1137,9003042536750883086486),(1138,604185167070210948325499510932),(1140,869295894830612630),(1143,328785314934104084),(1145,6936696433976968110220),(1146,80273342496875),(1147,562979092895604761),(1148,995397782834733202),(1151,1026900988382969956),(1152,900800198816596040),(1154,85770229178396),(1158,954843394345042004),(1160,864771401797632064),(1161,1134987379439861884),(1162,963850593599782998),(1163,1035908187637710950),(1164,684627416702812184),(1165,1008886589873487968),(1174,657604719426961424),(1180,1013428677844263072),(1181,9297807599670575439881),(1185,56631627399206),(1189,60480052568102),(1190,9298172442926567243900),(1197,1581233),(1198,7121298993149788815517),(1201,56631627014151),(1205,574473095154568256077478568134),(1219,711649014467035166),(1226,1044947826982265008),(1228,120410952876103),(1229,257522661627212913174414745632),(1234,1031448023216103557),(1238,1022438075987951764),(1243,3984965149812410720297),(1254,3837377668281373466665),(1264,1134992872366907445),(1277,2150098844208105591415721020260358),(1281,59380540940324),(1285,127007351972033),(1286,97867676246166),(1287,108312164229252),(1313,1008926177124515936),(1317,292763115253374996),(1328,6383316631413488566420),(1332,1949907),(1336,1013428127551529110),(1343,495453140528439366),(1351,3726535066004918345748),(1355,977365238222061640),(1356,118761685950614),(1357,977365238222078024),(1358,16778797215),(1359,16779108542),(1360,391848903789715464),(1364,101167016435862),(1374,8006598580850152505374),(1375,139104597409980),(1376,118210990121095),(1379,689132662241525788),(1392,968384434159108228),(1397,869295894964723865),(1401,106114818711702),(1403,1071984270032773325),(1415,1564844),(1418,8560158546095726952584),(1419,725165861937872960),(1427,1013428677374107801),(1430,139104060407987),(1441,8560320698775009566884),(1444,711652310518341665),(1445,2072814),(1448,2150190453584585897409895756611588),(1454,3984965149814021595204),(1461,436895898602479645),(1463,8412616123095850721344),(1466,130857454665901),(1468,16845750444),(1469,391830761847857160),(1474,414377898519330836),(1481,83015275585556),(1486,1135034664748851407),(1497,864776896871931929),(1504,16980492478),(1510,62870636653085369849487502),(1511,104465953898547),(1515,53199193175658590463164552),(1517,3726625152843020312601),(1520,130857454641328),(1521,113260906135695),(1522,3837251556495415623705),(1523,4058752127208035762198),(1524,562996688168656916),(1533,2048193),(1541,3837386689776091471910),(1543,752161617890566242),(1544,995397782700515474),(1545,7969822193993922060423),(1553,69520245219349387025907865),(1557,8781442908838572581009),(1562,106115221569702),(1563,123709488275606),(1565,126457259827241),(1567,262473817100029646078455365636),(1568,68010010282024888819695752),(1569,463918595878494230),(1583,4058752127208035786790),(1588,16778772591),(1596,463926292795432998),(1600,130854635815084),(1604,6494006103054195196039),(1608,562996688168853533),(1611,15973466291),(1619,9298185943824139460677),(1620,125355601207437),(1628,70125667436395982534803588),(1632,123709823844559),(1634,1135032463845720169),(1635,15503999145),(1640,25390246441303524251942918),(1641,382843355748802580),(1642,2072766),(1643,563007134804648013),(1645,139102986404013),(1648,123709823361169),(1655,981897982156210240),(1664,328785314934104086),(1665,968379483134885918),(1673,2072735),(1679,1639378441399271473),(1683,2072807),(1684,1139536613296603300),(1689,468430990793400358),(1690,1135025313731870844),(1693,468430992672219143),(1695,105561438289950),(1696,468430992873758767),(1707,127558852673712),(1709,486445941273698372),(1722,1892542),(1726,127008761372873),(1727,126457260343401),(1729,3837283095438648746009),(1731,3837359656632179695633),(1732,1026940575633997924),(1733,3837377657284981891077),(1735,127558852591782),(1736,76468284715779237832204329),(1741,1556655),(1742,16913006689),(1743,1135044558003863582),(1747,5111771402567281864138860839272596),(1748,2072783),(1754,15503909065),(1755,118211795796118),(1756,50583642480708),(1761,468430992873914404),(1762,463926291520200745),(1763,604183655912936430039030988932),(1765,16443564239),(1768,887266306096152584),(1769,3837386660635610390535),(1774,15503704239),(1781,118761685852295),(1784,16778772655),(1785,16980287693),(1789,4612154448320548937801),(1793,127005942497455),(1797,454914145603756037),(1799,981886983952621719),(1803,15504023750),(1804,16980418780),(1812,7969822200040766210183),(1813,1067410293070250052),(1827,972895731307823254),(1829,57430765635211376213024841),(1833,37480722203628425615786021),(1836,9003002018649834405957),(1839,463918595274121235),(1840,1035925232349929606),(1843,454914145604149268),(1846,123709488177312),(1852,238708374383042582),(1853,1581231),(1856,123709823836361),(1858,123709823385745),(1863,2048231),(1865,1695934),(1883,88859885128367218314510342),(1885,9335178535360133603501),(1894,118761685926023),(1895,972895730904801415),(1897,9298059812248247607377),(1904,1013428677710028960),(1906,1949855),(1919,120960977617050),(1926,16980418748),(1930,123709823819977),(1932,1049465172316979241),(1933,8486475169637500305608),(1935,120411020517526),(1940,711647912471830561),(1941,8560302678878136598664),(1956,981897982155882520),(1958,1139534415481462938),(1962,238707824627228694),(1966,123709488152729),(1968,14497276051),(1970,3579060203602160377881),(1977,120410953269398),(1978,3837377684775725768740),(1984,8301827550826086908040),(1986,139104597156028),(1990,123709554892945),(1992,16980435134),(1995,130618134431408136),(2001,137451705589927),(2003,454892702778335252),(2005,954848886466486293),(2012,391848903789715476),(2018,382841706011574301),(2023,1008926177124515965),(2026,968375086901149849),(2027,65894464024312463240667261),(2029,382835107062530056),(2030,8486358059002610696360),(2033,1013427028106674333),(2034,3394583752918373408805),(2036,468429893160902701),(2037,134702926594214),(2039,2150190453584401461496005454520324),(2041,2048159),(2043,968378385838686361),(2044,3837251556495415607321),(2048,382843355748802585),(2049,454896551270432809),(2055,15052993570294320373764),(2056,3726625148993857298457),(2057,14905203422929881440260),(2060,1892511),(2063,3837283095438514528281),(2070,2150158270771006118241827769647143),(2072,138553968263198),(2077,1012666085185398941849200246788),(2079,69521536464407450164109462),(2083,6567788573550717419548),(2090,123709823377553),(2093,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1968572 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113a16dc1411b39 0x2c3c133882d0f32 0x2d0c387877d0fae 0x1d5427982331a52) (w 0xd4619887be84cf 0x8c3aa80b10efa 0xca46ce426784ce 0x99e0a082670076)) (q (w 0x1a1a9c8350075 0x5041a98e9304be 0x70c08441418936 0x2112084c8010ce2) (w 0x8cc05a884301ea 0x13cc3f581410d72 0x2d624d82670046 0x8cc5a1820b0021))) (q (q (w 0x1d5408480b5006a 0x126c04e861704ce 0x1df41a8870e816b 0x426011875509e6) (w 0x3b402640b5816a 0xdb402b855a809b 0x1e6c1c282c1010e 0xec45a1831d055a)) (q (w 0x1d54279804d0fbe 0x1360848b0f0046 0xba42ad80f907dd 0x1fac15688e305ea) (w 0x2c3c011875509e6 0x2d402688550212 0x21e042809d0c82 0xb5207cc20b0a6d)))) (q (q (q (w 0x3e42ad82ef1be2 0x1f5c3ef866707de 0x13442a80871686 0x19043aa808509e6) (w 0x2c3c05a8023013a 0x3e42ad404d8212 0x3401a802b1686 0x19043aa84f3009a)) (q (w 0x4245878023013a 0xd43788260806b 0x185c3aa87eb0212 0xb40f74035813a) (w 0x1f640f682190efa 0x15545a1870b0d72 0x13cc3f58035135a 0x8e13380230eaa))) (q (q (w 0xec011832905b5 0x1ec03287188047 0x2aa42028336806b 0x1f3c3ec87db08d6) (w 0xa941eb403b8d4e 0x29c09f81fa809b 0x47407081a080f7 0x276090887c810f)) (q (w 0x4847e287cb01a1 0x34615380b0816b 0xa542f984d91109 0x6843088615004e) (w 0xc8c5a54027823a 0x48c1db40e18d46 0x4267f287e281f3 0x258c08d810d2025))))) (q (q (q (q (w 0x1852086c74b0ad2 0x45c050411b9032 0x48e201801a8143 0x5061fe829f079d) (w 0x1e520e1c1171f2d 0x22b2025c0410096 0x12242b641ef909a 0x82e39b81b883f7)) (q (w 0x25f210cc4031629 0x391a119c24d056e 0x1a0426788b30a4a 0xdc426484fb0a16) (w 0x9362fd8643095e 0x6b40e9c08103a5 0x3430f80390aa6 0x4f422e83711b8e))) (q (q (w 0x93425785fb0c86 0x19ec2ac40398016 0x154c267840f0842 0x5a4257859308ba) (w 0x5a609e83710c86 0xdc40b687670351 0xe2126c643027a 0x12bc126816909fe)) (q (w 0xa9440a40398016 0x5a40e983ce82d3 0x5a609c8371035a 0x18e20e9c3030035) (w 0xd8429a84c10326 0x120c41687a30f42 0x25c040842d050e 0x5a4016848b0122)))) (q (q (q (w 0x28f2048c13906e2 0x20425c82830fc6 0x1d1c3cd882d0fb6 0xa1c09c83710036) (w 0x25d4343842d0906 0x3e8a04bc005081e 0x23c1c082f90102 0xa1c2418097053e)) (q (w 0x25e09c8371085a 0x92c24183710979 0x81c34387e282d3 0xaac51e842f02d2) (w 0x25c0d981410506 0xdc42988139000a 0x2c51280911536 0x148c41740918072))) (q (q (w 0x191c0d6802d0102 0xdc409c809104ea 0xbec47f402d8016 0x1d1c3a089170036) (w 0xa2040c7330e76 0x4941e9409184ea 0x10b440a409788aa 0xdc409782ae824b)) (q (w 0x7fc78f41418366 0xc5c14c81c7085e 0xa0c2318a3d0282 0x1a1c09281b307a6) (w 0xa458b825b040e 0x156451288b3093e 0x4a41278097000a 0x2c01c80911236)))))) (q (q (q (q (q (w 0x11f2014c371005a 0xa641a8029001a 0xdc401485310009 0xb641a80048053) (w 0xe63e787db07a5 0x42178299025d 0xa41b8802d144a 0x18340d984a9005b)) (q (w 0xdc41e98463012e 0x24d204bc1250756 0x8fc4c78975044a 0xa439e80008283) (w 0x52451241698036 0x4f401481690293 0xa20b4c091012e 0x25c048813d0292))) (q (q (w 0x524087802c8293 0xa43ad8219079a 0x26c0488097027a 0x862016c16900d2) (w 0x73c6bf80830542 0xa448080010e66 0x1c5c04b81290272 0x439d8149005a)) (q (w 0x291a016c0290292 0x86404f82a10596 0x20c01680970736 0x1d043a380810036) (w 0x1ccc04b81290272 0xb441a8a3e80d3 0xb6014832d0042 0x10ba040c2cb0fe9)))) (q (q (q (w 0x149c040805f1c2e 0xb60168029065a 0x40202fc0830035 0xcb40348021005a) (w 0x20d448d402d8052 0x4e4196802d00d3 0xa401080970252 0xa60a480290002)) (q (w 0x52016c77d0f75 0x18da040c6a50d26 0x134415e408382da 0x16643dd4091899e) (w 0x27e2cc87b6812f 0x2732080c3f91fed 0x1374366860b0212 0x42600d87431b22))) (q (q (w 0x15e2087c6cd0035 0x1dfc521414982de 0x6ce3c08eba82d3 0x1bcc0f685850639) (w 0x1f9c7c8877f0f36 0x12d4160811e83ff 0x115426684670056 0xae14f83f30756)) (q (w 0x81e4be858b13e5 0xeac1f382c10895 0x12744c9421987e6 0x2f416a422592b2) (w 0x126c074821d062a 0xec7d18142817b 0x1964081403b8d4e 0x30ac06f87a3011a))))) (q (q (q (q (w 0x2360618465014e 0x40e689883703e5 0x50e05483971911 0x31a125c69d19c1) (w 0x2504113824d906e 0xa5a081c8390206 0xc5c1ff80a911e6 0x9860b78c40849f)) (q (w 0x25c44ba800112e6 0x9844c6426787ea 0x89c4c7898b0002 0x15dc0ec873304ce) (w 0xc541c782990606 0x2541fa82210756 0x262c343835684c3 0x125c0f98991157a))) (q (q (w 0x261c01584a30b2a 0x85c1108227131a 0x98425b81630292 0x40c1fa8839093a) (w 0x99409989748057 0xe745f18f8084cb 0x99e04a891b0af6 0xac133849704c9)) (q (w 0x52425b83e702c6 0x20e41d58261161e 0x40c10b83f5093a 0x86409981408057) (w 0x68c08f816f07ca 0xa7c24b808f0802 0x127411083ab0272 0x8c44c3411f87ea)))) (q (q (q (w 0x4cc3294149925a 0x69c04d851508ba 0x169c1fa81a30836 0x984323814084c3) (w 0x169c09481a70a2a 0x88408f814902c6 0x47e10b83f5093a 0x47c11e82271245)) (q (w 0xae081849d0056 0x263408fc32d1315 0x1746098f5d0c9a 0x12742d285cb05aa) (w 0x44c5414187ea 0x16544c8864d0e72 0x58c4c689870946 0x248c0a0816f02d6))) (q (q (w 0x8f4113898f044a 0xfd424e88390442 0x526015801b0206 0x2af462185f11315) (w 0xb8a10bc98f0c9a 0x6b4491806106fa 0xf9c15982170b2a 0xf644c88b0f0e72)) (q (w 0x58c4c689870946 0x4d40a9816f02d6 0x263c11289610282 0x6c1fa849d0756) (w 0x283c45785ae8283 0x85e0b1816b0032 0x85c2ca81511261 0x5461fa8ac7035a))))))) (q (q (q (q (q (q (w 0xcb449985951229 0x5ac0b783f502a2 0x5bc005415182c6 0x2c3c72541ad8206) (w 0x85c25183d9144e 0xeac188832d152e 0x5bc326813307ea 0x5041188151035a)) (q (w 0x88441c802b0292 0x2f5c7ee41ad8206 0x2245878c2307ce 0x246c09a80a7049e) (w 0x58c0d68975126a 0xfd424e83ab02d6 0xac0a481410462 0x22611088390206))) (q (q (w 0x4f44ba8f5d0265 0x13c02e81a3026a 0x2242d285cb05aa 0x40c1fa802b0292) (w 0x152015c2211072 0x126c10e85a70186 0xeac1f88961208e 0xac11c822d0442)) (q (w 0xb5424c8214809f 0x2261cb80e280ab 0x29a431e40e38152 0x263407185c50b86) (w 0x10344c585d9065a 0x338434886a10d3a 0x88402a83ef161e 0xeac027903f017e)))) (q (q (q (w 0x22202ac02b045a 0x1a8400a85d90182 0x2c3c67080a90d22 0x50c5bc882e8113) (w 0x15404483ef059a 0x8841d5903f017e 0x261a02ac04f0056 0x145416383d9025a)) (q (w 0x169c55483eb096e 0xeac027805507e6 0x2892027c02b045a 0x186405580010076) (w 0x169c05e8a431462 0x126c50681bd0d82 0x13c4ba8935131e 0x5fc110849f0756))) (q (q (w 0x8e411682470486 0x1f3c469403b8056 0x65406180df09ea 0x398416a856507b2) (w 0x5d424d83ab07c2 0x13e05280a7027e 0x126c09f84110119 0x6d4225804c80ab)) (q (w 0x4512845d00aa 0x4fc1d5804f0c32 0x1360bc8a31014a 0x1341f9821908a1) (w 0x24d44c780a50936 0xcb41de404d92ea 0x3a4c82a85eb0d3a 0x13e24d892d122a))))) (q (q (q (q (w 0x3a4c12b825f0021 0x5e40ba8171009e 0x8b411c803b009a 0xac0bf8243048e) (w 0x47a027c49b0442 0xb9a02ac98d0496 0x93c5878ce11d26 0x5cc0bd8987027e)) (q (w 0x13402780bf00aa 0x91c11682390076 0x884015817f0486 0x2e40e480c4809f) (w 0xc5c09986990d1a 0xc6c608821a80ab 0x22402a876c8113 0x5e40b890550936))) (q (q (w 0x13402783f112c2 0x91c11682390076 0x884015817f0486 0x234a01dd0190057) (w 0x7c401c8e0f062e 0x380c0ec844b1952 0xdc1d583f5026a 0x16402d80ba809b)) (q (w 0x1e4c45b804d02fa 0x13601d802b0442 0x1f4413d85730cc9 0xeac663830b0ea2) (w 0xac02682c907e6 0x112c53083ce809b 0x13e1ef8499161e 0x1f3c102879f1065)))) (q (q (q (w 0x112a02ac54d03ea 0x13c02a805b9bba 0x13407a80fd0bda 0xac01b82210756) (w 0x8e41138940809b 0x13c175893e809f 0x4cc326815080ab 0x15411082270462)) (q (w 0x1652044c03b009a 0xcb4491898b0c9a 0x3bc4c68987047a 0x224046c0550442) (w 0x1541fa841502c6 0xec01583ab009a 0x1e7c4018832809b 0x1ec0f882e711f2))) (q (q (w 0x7ec02dc05b014e 0x24640638305123e 0xac110822d0462 0x13c0bd81730d8e) (w 0xec026816f00aa 0x93c587805a809f 0x25044c380bf027e 0x5cc0bd8055009e)) (q (w 0x88401d804d02de 0x8b44aa403b8056 0x5e4026cb49131e 0x20dc522404f82de) (w 0xec027824704b2 0x13c41c80d6809f 0x13e01d804d03fa 0x7c454f849311f1)))))) (q (q (q (q (q (w 0x76401c854b1952 0x4d470185ed0896 0x13c24e83f502c6 0xac01b82210756) (w 0x90411a8960806f 0x35c11389748073 0x5fc24e80398072 0x2552027c0370076)) (q (w 0xdc02785b30892 0x406402a40378076 0x1104206403b8056 0x29a417683970c7a) (w 0x22dc3c980b11b6a 0xcb47f1898a809f 0x2fc2f5804f131a 0xdc80c8047045a))) (q (q (w 0x932027c2210056 0xec02786c7039a 0xf5c3e78a9e809f 0x111448c8055854a) (w 0xc14124891f0152 0x6d411081cd12aa 0x15202dc44b009a 0x2a4222891b027e)) (q (w 0x16c1218247126a 0x216415f81b50896 0xec027804d0936 0xac01b82210756) (w 0x24d411880d68077 0x1ab42cc8bcd1e52 0x29840ef866d17c6 0x14840ec80b70dee)))) (q (q (q (w 0xeac01c85b9026a 0x12740bf80470442 0xfd42ed85cb0b4a 0xdc01d8579062e) (w 0x372c10240398056 0x106c53086910396 0x11c09a81d9016e 0xc5c2d283f5093a)) (q (w 0x89c04640478af2 0x41422e86470266 0x127416e841b034e 0x11c1fa83ab082a) (w 0xac01b803b0072 0x89c4c3404d8442 0x13e09c81290032 0x13c02688b7038d))) (q (q (w 0x15e418b8039008e 0xec24e83f5082a 0x8841d5802b006e 0x26c32480908057) (w 0x19240848900806f 0x16dc47f8079122a 0x16da01cc079122a 0xe4486803b8c86)) (q (w 0x9c401cc079122a 0x1363f2857e808f 0x2f0478681ff157d 0x1fec0d98483041e) (w 0x13e48987e70af6 0xf2201dc03b1229 0x244448984cf05ee 0x1e448a404f809e))))) (q (q (q (q (w 0x11a027c913009e 0x160402781e9006e 0x244c026857b0aea 0x6a01bc4d5099e) (w 0x10f400d40478eb6 0x68441c828b1222 0x134426983831236 0x2464267804d11fe)) (q (w 0x7a421f84d5006e 0x244c2bd85750b02 0x244202ac04f121a 0x6c4898839087a) (w 0x1cd402a867306b6 0x35f41c189171236 0x23fc01b8919023a 0x133c26a843f009a))) (q (q (w 0x16040f484d309a2 0x24342bd85751226 0x43c47f4037809e 0x24441078f0d087a) (w 0x243408e89131072 0x58201bc037009e 0x100c0aa812f0d5e 0x24441078f0d0072)) (q (w 0x1b1c01b8f491072 0x15d44898581009e 0x60400c40378af6 0x4740c482210472) (w 0x54c3cd86471232 0x134431e8b4b05e6 0x15d42c081e909a6 0x2444027890d0af6)))) (q (q (q (w 0x244c01b891b03b6 0xe60148182806f 0x114a026c5eb01c9 0x193c467404f8bc6) (w 0x16e24686c880ab 0x198a03dc48d1be1 0x180c31540898756 0x24624881ba811b)) (q (w 0xb62052c7350c0d 0x1bb42b340a78c8a 0x2de1c7801a8157 0x6a05cc3910035) (w 0xa6400d40bb8536 0x2fe1cc801a817b 0x6a060c39b0035 0x1d4400d40c38eae))) (q (q (w 0x31e1fb801a818b 0x6a06bc3fd0035 0xe1400d40df873a 0x25604a801a81c7) (w 0x6a04dc09b0035 0x22c00d408f811e 0x1fe03f801a8117 0x6a072c3fb0035)) (q (w 0xb1400d40ef8582 0x3f6165801a81eb 0x6a081c29d0035 0xb1c00d40938126) (w 0x43e17c801a8213 0x6a08fc3010035 0xb5c16a401b85fa 0x4b616b82ac8253)))))))) (q (q (q (q (q (q (q (w 0x195a097c45d07a9 0x244c269803709aa 0x290c09ac835006f 0x8840af8910827f) (w 0x1d4424818d0056 0x24340a9870d1232 0x134c268863d1202 0x5063aa80c30c4e)) (q (w 0xbca0a1c837006d 0x50409a891b0c7e 0x526322865c8283 0x245a0a8c9011f9e) (w 0xacc04441559c2e 0x1c4414181e505c2 0x50426784d508c6 0x2444014891900ea))) (q (q (w 0xcf409641718286 0x19dc286902c82e7 0x3fe417081a10d06 0xa0c4868d8310c2) (w 0x1efc38784e70b92 0x23d418f83950efa 0x1d42bd8581098a 0x2c401b84d5099e)) (q (w 0xbca0b8c14102e2 0x16042ba80371fae 0x5c60b889190af6 0x5ce38881730e15) (w 0x55401b81710a35 0x30408f415589a2 0x2c4081807682e3 0x55203bc141099e)))) (q (q (q (w 0x133c0a880770e8e 0x16042ba84d1006e 0x146a03bc1410af6 0x52409f41418052) (w 0x11c2ba857b0b02 0x4fe26784d11202 0x74a0a4c1091221 0x24420a8c19b033a)) (q (w 0x203c1dd41558286 0x31e47f78b510782 0x21843b984a1122a 0x1314145828d1406) (w 0x1bb4480803711ea 0x60624482a282fb 0x60e2448c970501 0x246a0cac12305bd))) (q (q (w 0x30428d419b826a 0x9d4213419d806e 0x6740a189110246 0x24020cec1351236) (w 0x1d0c3a388ff0046 0x14ec144845e8347 0x10ec08383c70786 0x22bc32680190c42)) (q (w 0x134c28781351236 0x24040b98749122e 0x23d426280230fd6 0x68c01b84d5099e) (w 0x18a01dc03b033a 0x14e40be891707f2 0x9d401d88ff033a 0x49c480403b82aa))))) (q (q (q (q (w 0xdc03481550076 0xeac1fa860c8077 0xdc01d814080c7 0x75432382f28077) (w 0x16042bd81351236 0x280a01dc03b0aea 0x246401b828b010e 0x1dc47f41278076)) (q (w 0x2402093c1270283 0x245c26a88ab1afa 0x50401d8919024e 0x23fc3a0813e824f) (w 0x82c08d90108283 0x40020bec11d09ba 0x47404386fb0236 0x1bf426e813e810f))) (q (q (w 0xdc0a0813b010e 0x23fc093803b1232 0x17d423a407780ee 0x133c31b8e8f0642) (w 0x243431f85fb0076 0x246c0a1891100ee 0x1a0403e4087826a 0x246c0a18911010e)) (q (w 0x1de03b890d026a 0xc840a3847517f5 0x1f60aa803b099e 0x304043c0c70981) (w 0x46e1e3828b090e 0x12fc1b786f90181 0x24643a0811b0846 0x1c4a08dc4870076)))) (q (q (q (w 0xe540b9812d0f66 0x1ec402941278182 0xf1c14187110e26 0x1fac09384bf0846) (w 0x133c243811b11fe 0x50c488826309aa 0x14e03e864b1202 0x1ef43dd80c30f19)) (q (w 0x13407380cd0152 0x24b402780c10bd6 0x884115806100ea 0x138c0c4818b0032) (w 0x2444029898702ae 0x245401b88070286 0x1f4325890100ee 0x24b2026c03b1232))) (q (q (w 0x24640ab80a319c2 0x13e03b89150076 0x24040278a9d130d 0x642678107092a) (w 0xec48c804d022a 0xdc28d807d0c96 0x23fc3b7834c809b 0xa0c08d8bfb1036)) (q (w 0x226c47b89870f8a 0x10ec41b891109c6 0x1b6434e8019022a 0x192c480804d0ce6) (w 0xec48c84cf00fa 0x66c03b8915006e 0xdc19680688033 0x644868077122a)))))) (q (q (q (q (q (w 0x123c6ba889e8033 0x20dc19489108077 0x243a01bc019006e 0x1b0c05285f72076) (w 0x57a026ce5f0a1e 0x13e1c685cf0442 0x55c5178c371475 0x23bc0c6811702a6)) (q (w 0x11c0e9405380ea 0x29340ad828b0182 0x1a614181990046 0x1a4063828b0719) (w 0x21344658d9d003e 0x18400e81590a2e 0x8bc35e818d0312 0x29340ab80211422))) (q (q (w 0x2884011871710a6 0xc2200ec6270332 0x1047ed401f8f96 0x3947ea404192c6) (w 0xaec212857080d3 0x250c53f83550082 0x14f4446404181b6 0x884136818f12fa)) (q (w 0x236449e817f0cbe 0x244c301863c80ef 0x1f603f808b1a6a 0x1fe2ec8f73000d) (w 0xe94033811308f5 0x8e47e2818f0f92 0x197c50889f3040e 0x1aea045c1cd02fe)))) (q (q (q (w 0x28e13580c7017e 0x1f1c308867319c1 0xbc205fc17f0cbe 0x3364418841074a) (w 0x223c75b80bf05fd 0x28c4f98041019a 0x1b40388067127a 0x197c5298a11031e)) (q (w 0x178403f404182fe 0x2a407f807d01ce 0x29140bc80e9016e 0x8841168247132e) (w 0x664045897d0082 0x24f429c87170c12 0xf5a020c9f311b2 0xffc1eb406d88ba))) (q (q (w 0x1fe06b84ba80fb 0x22e05c80e30639 0x28e006864f04e5 0x2a604d80470abd) (w 0x1dec06080c30f7d 0xc409640b78bbe 0x1dec38985a90676 0x1e44af40318bbe)) (q (w 0x4240bd83ec817f 0x211c6c581ee819b 0xe941e240e58e86 0x1240c540e78216) (w 0x122404340438086 0x12641b89e90182 0x21e41b820113d1 0x2912074c7af0d09))))) (q (q (q (q (w 0xc4a07fc259010e 0x21bc57982b30fb6 0x6446d3410b8912 0x1f643ed880115e6) (w 0x4a41f341138f9e 0x18c71484b30a02 0x4f401483f50756 0x424437406388ba)) (q (w 0x17ec041411b82d6 0x3fe31380fe824f 0x317c51e80851431 0x4b60008a251296) (w 0x6a402380a31971 0x1d94091809b0c9e 0x31a409640a38236 0x2bcc43787db0566))) (q (q (w 0x3fc51f873d0912 0x44a09ac1530237 0x130416f8113832e 0x4b43c787f7105a) (w 0xfe439e8001144a 0x189c12c811b0912 0x1682096c0ff147e 0x28642878be70f1e)) (q (w 0x20147f580550277 0x58c48d812d0566 0xfe4244811b02d6 0x1cf40008a25026a) (w 0x4ea02ac0ff147e 0x122443780a302a6 0x48c07f8a3f0c4e 0xacc0008a2500aa)))) (q (q (q (w 0x286404d81708237 0xacc08d87330e76 0x15409180ff147e 0x17c464889748237) (w 0x2140608a2505be 0x189c12c8a450cea 0x15409180ff0052 0x40518a24810b)) (q (w 0x3fc3138a19010a 0x34cc1e0408580aa 0x143c08d81d30506 0x3fc51f80850e76) (w 0x48c16f89750876 0x964522802900aa 0x31e451e40298c4e 0x28fc042811b0186))) (q (q (w 0xda042c05501fe 0xa402f808f015a 0x1540608055010a 0x189c12c8a450f0a) (w 0x15638088168053 0x17e0438d271489 0x2162a485510c69 0x180466a837f0f52)) (q (w 0x28e7868da91486 0x28e05184ef06fd 0x1df438780850f7d 0x290c30088150206) (w 0x2cc4f480c10e8a 0x1ccc0518a45106e 0x1cec50c873d0cea 0x290a042c05f147e))))))) (q (q (q (q (q (q (w 0x30418687450e5a 0x1e452280870cea 0x21400540878e66 0x962043c9e9010e) (w 0x21c41b8a45010a 0x17e02f8a3e810b 0x17a042c0850e7a 0x17e0428a190e76)) (q (w 0x78a042c1530d55 0x16d413e40878b7a 0xa1438f871d068e 0x25d406382b3088e) (w 0x1f2434383e907de 0xf0c43e83c70742 0x2904500811d104e 0x2f92051c4890846))) (q (q (w 0x8c4fd8a19069e 0x1c7c38e8a3d0086 0x31c159828b050a 0xe843e483e907de) (w 0x290450083c3078e 0x10e2448201147e 0x454056c1eb12e9 0x28fc0518a250086)) (q (w 0x28e24484230402 0x5e44c78f550159 0x12044aa80a302a6 0x111a051c3290912) (w 0x28c52240ad9cf6 0xe2c0ae83e68147 0x2ce244838d0756 0x202c47480590251)))) (q (q (q (w 0x16c0608875072a 0x24d202cc4890976 0x366c09440ff86ee 0x21444d41038402) (w 0x15bc5fd40859cf2 0x79a096c4890237 0x24d4096898f02a6 0x2144ba838706ee)) (q (w 0x164063810312aa 0x122410081810166 0x24d41068326810b 0x88425f839f072a) (w 0x4b60bd812c8207 0x2894096805d1b6d 0x5ec037818f0ba2 0x16406384890206))) (q (q (w 0x8040c089550166 0xa2c00f8a2480bb 0x226c47b88ef0086 0x7e035843b022a) (w 0x25d41bb805d1269 0x21401e817b003e 0x2cc02c80c70206 0x28c244818112aa)) (q (w 0x11ba02ec201148a 0x263c21a84e10122 0x24d4037818d02ae 0x122400f897506ee) (w 0x31c01489550166 0x40a00fc20100b2 0x1bc07f40858912 0x54c73c818d12ea))))) (q (q (q (q (w 0x31c0428065003e 0x80424480b300b2 0x22200fc02912aa 0x196216828701de) (w 0x45473c81530085 0x19440a845712ea 0x451280490442 0x7c211802912aa)) (q (w 0x17c522805d1462 0x1d1450c404983b6 0x54c6218a3d1486 0x1f2c14584e106b2) (w 0x226c47b898f0086 0x115c4ba84e3022a 0x108c0008a25072a 0x25541008a3f003e))) (q (q (w 0xca451888150052 0x76c522805d0092 0x9c4522400180be 0x12d42cc80ca803f) (w 0x1fec3bf8f85103e 0x94547402988aa 0x28f42e390031296 0x10c451f8a411402)) (q (w 0x2d43498a24804b 0x219c18f80251c32 0x3354747878f0162 0x28f2012c7fb0d0a) (w 0x484525828b016a 0x945218df3144a 0x1d344ba40439b52 0x7c0128a430086)))) (q (q (q (w 0x7e5228da913d2 0x290c342886719a9 0x29144ba8da90e9a 0x36a43f38054804b) (w 0x3ec0b4881e8087 0x255433484aa8093 0x3354365822708e2 0x1243e98d13131e)) (q (w 0x36c43e8a190ce6 0x13741d083a50746 0x3e44468fc50242 0x28f437980250862) (w 0x36a43fd8a411402 0x349c51f8043144a 0x964f48a4504b2 0x1b444ba879b0c51))) (q (q (w 0x1de478680b50186 0x289400f89e9004a 0x29141388a450086 0x600089e9106e) (w 0x12d4677879b0d09 0x7e1078da90052 0x2792012c4d70c29 0x19cc3498043813a)) (q (w 0x386412a89690846 0x3c3400f820f1b52 0x33bc6f980428093 0x25a421186730092) (w 0x83c6d48e1904aa 0x141a021cf0d003e 0x1262ce8cef0d26 0x14d432d81651ee5)))))) (q (q (q (q (q (w 0x142438d405583ba 0x2ecc08b8b931ee6 0x2524324814480bb 0x1564f2805500ba) (w 0x180c34286930f1e 0x17638b825512d2 0x1d8429a809b0ac1 0x17c324889480bf)) (q (w 0xfba02fc60302ca 0x2e4c082841d181e 0x8fc02f89490296 0x37c3c7820d076a) (w 0x1efc3db80b90116 0x1bb439a87170c06 0x27944b4812113d6 0x11c73389e280bf))) (q (q (w 0x16644f2812100be 0x33bc6f9877f0052 0x27ac39a86ed00ba 0x9544b486730086) (w 0x1dfc04f406f9b52 0x1e4c062868519de 0x36a4024806f13da 0xdd2024c0370086)) (q (w 0x3143428cef0efe 0x17a037cda90f26 0x19fc0908037004a 0x18f202fc9e512d2) (w 0x2dbc800894902ca 0x17c2ee80858a6a 0x36a4368879b0c52 0x1dfc4f680370c06)))) (q (q (q (w 0x108c6f989e50052 0x17c023808480bf 0xa44f288250846 0x180c6d48df30efe) (w 0x25a202fc06f006e 0x6fc344878f00aa 0x1bb402f8cef0d0a 0x12403789ed0e6a)) (q (w 0xdc3018da90ff6 0x2e12024c04313d6 0x15614581210cfe 0x1a24101896913ca) (w 0x27b4376805d037e 0x1fec3428e8f0f36 0x10c4f587431b52 0x1543a6896880bb))) (q (q (w 0x33bc6f9802913ca 0x36a44f5804900ba 0x162024c0370086 0x2fec024405d818e) (w 0x222c72940498ff6 0x17e376820b1b86 0x6240a9899914fd 0x3dca037c22f023a)) (q (w 0x1804365816f0a6a 0x27943498688810b 0x260c042894900de 0xc3c3c789ed0f0e) (w 0x1fec342835917f6 0x108c43e406f9b52 0x2bc05d80b9068a 0x19fc090877f0162))))) (q (q (q (q (w 0x27943a6896900aa 0x1bc00889eb1be6 0x12402181db1b52 0x441c80790016) (w 0x441d580fa80df 0x1bcc03784550052 0x2c02480431b52 0x349c000883900f2)) (q (w 0x30fc35f899a8053 0x8a43768b850522 0x1be04086248093 0x1544b482550ad5) (w 0x280c3b7806f13ca 0x21f2037c28b02f6 0x1a44b485e70cfe 0x340098149030a))) (q (q (w 0x1bc4128b2d0846 0x36a44f58d2713da 0x1be3c080b080d3 0x12469f406980d2) (w 0x19cc12a89690242 0x1e1c4f7803d00d2 0x10c4f58d2713da 0x20440b40439b52)) (q (w 0x2afa024cda90fce 0x10c22a801f00de 0xa40ed804913ca 0x20d441c80790016) (w 0x2f4241401f8002 0x24f424483768053 0x257a021c11d0696 0x12602e80430302)))) (q (q (q (w 0x1164034c5a3012d 0x1be1c4879b00f6 0x226434280690029 0x1bc22380490f26) (w 0x182435881df0716 0x257c021805c80d3 0x20d40248d9c8087 0x1eec3c9806f8716)) (q (w 0x1bc6ce40819b3a 0x329c19780c480df 0x1e4c25287b9198a 0x178c510893d00de) (w 0x20641a80810bba 0x29a431e816d0cb5 0x542de81870baa 0x52044c6850f76))) (q (q (w 0x20404487990e5a 0x7c30481991b3a 0x3202040c001106a 0x1a1400a87830906) (w 0x2266ce806f0f26 0x7dc0a684b107a1 0xd0c0e581f902da 0x1f6c401863d067a)) (q (w 0x20c453488150f9e 0x15f43cc852b1056 0x2461c3800d0026 0x1ec168852f059d) (w 0x244044806f062a 0x1a430481990102 0x441a801f1b3a 0x2264024838a80d3))))))))) (q (q (q (q (q (q (q (q (w 0x441a8d9d00d2 0x7c6ce80ad003e 0x31c06640498002 0x18240cc80698912) (w 0x15428f81f280df 0x8ea02ac021149a 0x108c0c04081822e 0xe44af812110fa)) (q (w 0x1bc02a84a50102 0x25f430482331442 0x1c7c2b1851880df 0x1f1c5a884e9119a) (w 0x2dac30a88911082 0x10dc2148b850512 0xe2c39e812110fa 0x15437a84a514a2))) (q (q (w 0x8401e8a531422 0x25f403780690a72 0x18240cc80490466 0x400f8d9d106a) (w 0x424104811e8043 0x367406080c70912 0x72402b821e8093 0x97c0bb88031b6e)) (q (w 0x265c6cf848f070e 0x31c6ce40578026 0x257c321812680df 0x43c19c82b08113) (w 0x122402e81090412 0x304006806902b6 0x124061806f0e2e 0x6a024c8351b3a)))) (q (q (q (w 0x1ee46c7833d00a2 0x129406280fd118a 0x3040248a510f26 0x163a00dcd9d106a) (w 0x240c192883d0746 0x39c0728d1f1a82 0x280c2c3810b12be 0x5d41458dc5002a)) (q (w 0xf4508838b06b2 0x1ac80740498e7a 0x360c39f86d3006a 0x1ff447440518a1e) (w 0x2fc12d82e507f2 0x5d400a858700a2 0x1cf441a838b06b2 0x8c510848f09c2))) (q (q (w 0x13840058049149a 0x28446ce899700ae 0x12600d8835145e 0x2fc078845b10dd) (w 0x2c7b286bd0e7a 0x150c2848db680af 0x4640a9884d1196 0x2844477818d01d6)) (q (w 0xe2c03a8a2f007a 0x1be510873d045e 0x1bc4af86430105 0x8c51080570bf6) (w 0x28bc0068013149a 0x347a037c20114a2 0x39c42680e51212 0xa2c501859100d6))))) (q (q (q (q (w 0x22428f822f1b8a 0x28bc01e8a110c4e 0x3c4085403d8dea 0x2c02b801d017e) (w 0x2944024806f007a 0x34010801b0402 0x7c6ce88350026 0xebc801400d8002)) (q (w 0x143c40640138216 0x4c52680231442 0x1c5c35e81810846 0x4a443740138e7a) (w 0x4c4cb816705ca 0x22dc00340138e2e 0x44c1f4401b9416 0x20b41f184c105be))) (q (q (w 0x122443583f90306 0x4c52887931132 0x4e51780bf0072 0x1bb414680f30099) (w 0x1d43a38a11149a 0x1d4028804e8043 0x161c01086f50fd6 0x1224270825f000e)) (q (w 0x8045288f65132e 0x4c5178a110e8e 0x7c6ce800d0016 0x3e9a010c001106a) (w 0x33446a083250746 0x161c50180e701ca 0xca4003828b1b8a 0xae44cb84e106b2)))) (q (q (q (w 0x29343a18a11003a 0x765178a210046 0xf6528874f10d5 0x4c0108a21003a) (w 0x7c0068d9d0016 0xe9a009c001106a 0x1ac7f48fa71a82 0x8bc2048cd101ca)) (q (w 0x9444cb8dd301ce 0xa2c6e28a030b22 0x28bc5298a110a3e 0x1bb43a18a210c4e) (w 0x5bc085401d949a 0x6c528801d12be 0x2884011867d149a 0x12844af401d945e))) (q (q (w 0xee01d89968043 0x12241478153113d 0x7f40bc803a8093 0x80429c80210092) (w 0x20d40098a2f003a 0x34000801f1b3a 0x20b43c981288027 0x5bc57987db00f6)) (q (w 0x6644af84890202 0x1df440a401d8c12 0x24f41cf85e90f7e 0x10a010c7550696) (w 0x25f401e871708e6 0x8452680550516 0x860bf8329023a 0x8bc4be8387132d)))))) (q (q (q (q (q (w 0x1d408e818f0102 0x2cc040851c8077 0x740108a210076 0x7c6ce88350026) (w 0x61a009c00d0002 0x2f84003830d0cb6 0x1e4c0628d570d0a 0x1ef200ec1990182)) (q (w 0x2932010c799030e 0x28843b7877b0372 0xf6143805c8077 0x24f409b80711126) (w 0x1e6c01d87bf0bc6 0x774010800717c2 0x304510884b0cb6 0x182400e8a510332))) (q (q (w 0x3044ca402182fe 0x304186872d000e 0x2f41e840218042 0x20540e887db085a) (w 0x10e06b87991056 0x178c3dd879b0079 0x1c01d8d87127a 0x288452880c10086)) (q (w 0xee304819903ba 0xec800842300b9 0x30c0238ca70cb6 0x182400e80210e66) (w 0x2f3c1e1401d82fe 0x861b9811502a6 0xee3cd80ef0b41 0x111c211802112f9)))) (q (q (q (w 0x31c010c03b00ba 0x367441a80c50912 0x214c011884a807b 0x31c43580208087) (w 0x3674009803d0912 0x860008835003e 0x35c03f8029079d 0x28bc0108131024a)) (q (w 0x3040068835003a 0x400f8d9d0026 0x86263805a803b 0x48c25d84891b39) (w 0x4c060801d12be 0x7c00088351b3a 0x190c0228a988053 0x3b4c2a2850f0016))) (q (q (w 0x2944030808f012a 0x302a01ec8351442 0xacc250800b0d7a 0x2944510803d021e) (w 0x265c39980c5008e 0x20d4060812315d6 0x10c01e40459b3a 0x74c3dc809b0f26)) (q (w 0x30441a8341008a 0xda01ecd9d0246 0x54404781930c62 0x106420b804503a6) (w 0xf4241831d0982 0x3040ca81230042 0xce440a40219b3a 0x7401c895f0042))))) (q (q (q (q (w 0x3674014800d0026 0x860008835003e 0x6c1618085000d 0x6e0608047061a) (w 0x6c244816f113d 0x6c062886a8037 0x257c0108199102a 0x36740068013003a)) (q (w 0x60008835003e 0x3606280f5035d 0x4400a8017006d 0x6e34f868f0027) (w 0x13746c485cd0b51 0xcfc7a68cd309ae 0x20942f381c50846 0x124c046878101c2))) (q (q (w 0x386466a80b11a26 0x191c5a5879b0406 0x1fec74788170356 0x46d4801b1d02) (w 0x102a00ec0790016 0x18f40a98189045a 0x253c08e8a7f0a12 0x2d2c3c78a1b143a)) (q (w 0x191c23f801d039e 0x205c10187d30356 0x1e6c00d8e811c32 0x1fec5a58da91d1e) (w 0x7603c800b0002 0x38c3758e2b0f71 0x360628797001a 0x22e410883650191)))) (q (q (q (w 0xd743238f8d1d9e 0x1f1c69d401f8a52 0xa60ed89e48043 0x40042118cdb0161) (w 0xe670c894916de 0x191c01c8161077d 0x3a0440b82030356 0xda46d48e8f0036)) (q (w 0x2c66a87fb1696 0x400e802900f2 0x762ef8cee8037 0x1edc3dd8f190115) (w 0x184401080988053 0x8639d80750316 0x33043828df30a05 0xbdc340869b0bf6))) (q (q (w 0x2c00d863f0382 0x253200dc00100f2 0x191c1e586df1982 0x265c02980408073) (w 0x41544be822100ee 0x15a449e8ce11d0a 0x6c4af80010cbe 0x2e43df403d906e)) (q (w 0x2c4020c0c30efa 0x1c41218460808b 0x17ac003893d0c02 0x1f2024c5c90bbe) (w 0x53c14180b10756 0x45c4be8ce1127a 0x118c02288ef020e 0x6c3728221106e))))))) (q (q (q (q (q (q (w 0x338449e404f8002 0x4050810d12fa 0xcac00d88371422 0x1463768f750416) (w 0x2f6c069858d0885 0x2ac195805111de 0x329c376820b1eea 0x1b94110804f149a)) (q (w 0x20dc5108a110002 0x175c024404f8036 0x257c01e804f0093 0x2944510884b0072) (w 0x6c000883708fe 0x1b7c660801c8073 0x11200ec6470796 0x4372822111de))) (q (q (w 0x33bc30080dc807b 0x13940c7822b0bae 0x177c2f5892900e2 0x4740be89eb007a) (w 0x13e00d89f30002 0xeac028c0d100f9 0x41c08b89690162 0x94a01ec463007a)) (q (w 0x2ac6ad888b1026 0x2dbc4f586ed19ae 0x43728221007a 0x1cec00d89f313de) (w 0xf64f18949009e 0xcc1a281c308f1 0x1c44f282a701ee 0x2dbc2a3403393c6)))) (q (q (q (w 0x1e9c20f831d0066 0x1c477f879b0f56 0x24a4300868501d2 0x175c2ef85eb19de) (w 0x2524027803d0b92 0x278c4f6873b003a 0x76000803913ca 0xce4be89e10139)) (q (w 0x9a43508939000d 0x191c00283cb0066 0x6c41b86730002 0x23bc03380088073) (w 0x129c1dc84dd031e 0x21f40d086151122 0x20dc00d895f0cbe 0xf5c225897c8013))) (q (q (w 0xc540c78107022e 0x2c401583ab01a2 0x20dc231804500ea 0x1b84149403d8036) (w 0x17c2c6901f0a8e 0x2d747058db90656 0x28445268ca70fc6 0x12401e404f9442)) (q (w 0xe44af8009009e 0x11fc5288a211096 0x19cc00d8001106e 0x10ec04e4009803a) (w 0x191c00d89f3075a 0x175c1ee40398002 0x2dbc0688712807b 0x3c6c2f787dd0c1e))))) (q (q (q (q (w 0x33bc01c859d0b46 0x191c1e581d1007a 0x6c00e86730002 0x9a01cc00913ca) (w 0x25a482d85ab0042 0x21f421d843902fa 0x27bc4ef8673023a 0x1f6c02880b0804f)) (q (w 0x1e64010882b020e 0x27bc339905b0b56 0x27cc4a4802708c6 0x360a013c0010036) (w 0x843e385b10a1a 0x9c4b4811717d2 0x27cc4f78673008a 0x864a4873b0036))) (q (q (w 0x94c02585131285 0x27ac3768cd71116 0x278c39d89ef16de 0x77482d86b4804f) (w 0x8436b85d70bbe 0x27b401c8949004e 0x244f289e313e6 0x6c000801d0ce6)) (q (w 0x7601980048013 0x864d28ac1006d 0x3cac27880850d69 0x2a404d852515c2) (w 0x75c2f28645008e 0x7423f402784d2 0x3a041348673106e 0x400d80091cda)))) (q (q (q (w 0x8418389ea803b 0x29c01b403383ae 0x35401986970272 0x9c00e89e513e6) (w 0x19140eb85d30042 0x6c0048e811cda 0x229431d401d8002 0x27840a986a10d22)) (q (w 0x884322887d0312 0x6c74086731cda 0x20dc4af865f0002 0x13dc01b40218036) (w 0x2c46f58f6101ee 0x9e00086450eaa 0x1c4528799110d 0xce74086a10d22))) (q (q (w 0x29340a986ed0b75 0x39b411080270312 0x4019897d022e 0x214a019c01b12be) (w 0x84019873d008a 0x179441b847f14a2 0x74000801b0012 0x25a4538905a8043)) (q (w 0x21f40c4843b02a6 0x39b4110811d0ce6 0x6c4f980011d02 0x24c0128f2a8067) (w 0x25a408b8f61006e 0x2e744b5905b0a4a 0x19cc2f28645008e 0x279400d80011d02)))))) (q (q (q (q (q (w 0x24a41368968804b 0x340c0c481e7022e 0x1bb401285bb02a6 0x39b4110802713d6) (w 0x964f289490002 0x9439e80450f0d 0x27944f689490066 0x242f2801d0042)) (q (w 0x20dc39540098002 0x6c00080090332 0x239440e806c8013 0x39e43de80870b2e) (w 0x128413c895f033e 0x54c0e88ecd12fa 0x3a4c10982210b7a 0x330434e8939186e))) (q (q (w 0x170441588030fb6 0x18fc2fd8f1b10da 0x6c00080090d02 0x165c40e812e803b) (w 0x67c73c87bd010e 0x25a425082791292 0x1a74401801d106e 0x3304110882b0426)) (q (w 0x54c2de85c11d26 0x21b47668f1b1272 0x17ec31f8681186e 0x396200ec0090002) (w 0x17242ef853f03da 0x2c2010ccc10dbe 0x11c4255836f005a 0x175c7498799047a)))) (q (q (q (w 0x1a742198007120a 0x24f4010868d0d32 0x432686c71f1a 0x140058a510a1e) (w 0x1fac00d801d106e 0x18bc20940258012 0x228c23d83a30362 0x243c4cb837b112e)) (q (w 0x2945938f190956 0x16ac2eb8b9d047a 0x1a742198007120a 0x694010868d0d32) (w 0x3e34418893d08e2 0x24000864d0d8e 0xd54376850f14a6 0x29342a0878f18f2))) (q (q (w 0x2c002884b004a 0x20dc5288a21003a 0x8400040258036 0x3c377861c8043) (w 0x1fac20f81c503c2 0x7b440086710042 0x9a412e85df19de 0x193466086e30dbe)) (q (w 0x2322007c9e30002 0xb43eb80731ba2 0x694058882b0082 0x1cec00e800b0a1e) (w 0x19347c6892913da 0x206a010c0090002 0x20ac01487f10ede 0x12ca013c43b0926))))) (q (q (q (q (w 0x9c09e88730756 0x6940108b9d1e32 0x175c749879912d2 0x3c339868b0d3a) (w 0x6c4f980090002 0x1cec00e800b0a1e 0x3e01289e313da 0xd403588cb09d5)) (q (w 0x10411082450e7e 0x1bd428780010dca 0x17ac49d85448043 0xe4c48240258b92) (w 0x91439f869d0b12 0x94020802100ea 0x2430480010162 0x74005850f1422))) (q (q (w 0x1bd400d883714a2 0xd347498704804b 0x9e1ac849b1fe6 0x1c402085eb1279) (w 0xac4cb8b7b00ea 0x2c4153877d004e 0x7400580090002 0x96012801b106e)) (q (w 0x2a843c78ee5132d 0x293437685f90a82 0x284400e800b004a 0x2fc41b801b14a2) (w 0x6c41b8a211096 0x9600e800b001e 0x17ac2a280711251 0x405880210b92)))) (q (q (q (w 0x25244ef80090c12 0x74005850f001e 0x944f189ed0e76 0x1041108d008043) (w 0x208a014c0010dca 0x175c2ef8cef1002 0x9c4c181570052 0x240008021054e)) (q (w 0x2c43be873b0a1e 0x3c4f189ed1292 0x86012801d0016 0x1f5c3ed84e309b5) (w 0x20ac4c186f70666 0x1e644b4849b005a 0x1a2c34e85d71d26 0x24000877d0042))) (q (q (w 0x3c4a480b1062e 0x86012801d0016 0x21742a285ad0099 0x1cec28785f91bf6) (w 0x844f580278dda 0x27b44a489f313be 0x2c007802513c6 0x1022007c01b003a)) (q (w 0x10cc1458dc508ee 0x4304801b0d8e 0x18843f987ba8043 0x3ee413c8107072e) (w 0xae401081f3000a 0x2c058849b132e 0x10c5288539003a 0x192c2f286e7149a)))))))) (q (q (q (q (w 0x6945348e930d3a 0x1c5ce80470f32 0x121441b8f150d1a 0x6c00780090046) (w 0x1dc450140058002 0x8621d828b0812 0x11c34e864b00c5 0x96011868b173a)) (q (w 0x18843b784d70b3d 0x33c1cb81070f76 0x18b44c182790fe2 0x2524058849b0756) (w 0x182415c8021004a 0x1bcc29c801d0016 0x27ac376878713e6 0x192c2f286e713da))) (q (q (w 0x1a744b48e930ce6 0x11c3cc81a514d2 0x1478a868b173a 0x6c00780090046) (w 0x2bdc00340058002 0x2de2004c74908da 0x3404587290632 0x200c3eb8793018a)) (q (w 0x1c13482ec801b 0x484323803d12fa 0x1b340cc8a2f0cbe 0x14141eb400f945e) (w 0x7619a83330b52 0x2c43c187bb0dee 0x200c3ed81a51062 0x329c662800d001e)))) (q (q (q (w 0x1e4c0048a4d1d1e 0x22dc5108a2f0332 0x42ef8837000a 0xbc4be40218036) (w 0x7cc03a80210d42 0x2934662800d001e 0x3a3c3c98009194e 0x20dc5108a2f0332)) (q (w 0x6c0028001116e 0x1cc41f2863c801b 0x1f5c00680070a52 0x6647478a691062) (w 0x6c0028793116e 0xd8c0db400d906e 0xd2400485330b7a 0x22dc3a484a51c2e))) (w 0x263c988311d1e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,224),(1,12819341489),(2,1884352),(3,1135026966690889852),(4,9298199470572719112316),(5,1753174),(6,116561655889985),(8,119860593524869),(9,14631420108),(10,119860593524871),(11,119860593524883),(12,80273342496821),(13,253),(14,22290531767603772818302739774106587916797390127156),(15,8781690634309157380249),(19,37782732347147741896917017),(24,4949474988141611121573381898936361),(29,104465954103336),(31,15101075528),(44,126456790745272),(50,106115556081704),(52,118210453102632),(70,1035946125621264531),(88,172),(89,12953550900),(91,1031448023484866600),(98,15638257704),(99,12953526312),(108,123709823770784),(118,109414159106183),(136,9261337509272361509036),(141,106115624124566),(149,959380530352267398),(153,1013427578130890780),(167,3837251565841264443409),(204,138552828133500),(207,12483698833),(210,2007278),(231,126459139653737),(249,138546787024920),(273,8302021240249243934873),(283,127008090284239),(319,564564738362135384879714967593),(323,106115557081140),(346,127008694149296),(361,127008761307271),(387,4612140928722553610269),(392,1035951623716372582),(406,15100207189),(422,1130533264211607716),(430,1071980420265459854),(491,9002857882567748780084),(528,106115557187636),(537,76170481055921719178928181),(550,1013428127618572441),(611,1135011021691519029),(625,391842306719981593),(648,123708011643037),(770,127006478434344),(793,69823768085957487340216384),(810,896324634721984520),(837,8302030245798761463872),(859,486444288650321940),(891,105015844151461),(917,1013427578131185728),(918,1794241),(1034,1581228),(1041,9223840467846710214678),(1073,391830211957825544),(1074,71939646596776410226475208),(1078,123709488275654),(1082,12953534641),(1103,8486470657790193090694),(1115,1892571),(1140,869295894830612630),(1189,60480052568102),(1197,1581233),(1198,7121298993149788815517),(1243,3984965149812410720297),(1332,1949907),(1360,391848903789715464),(1403,1071984270032773325),(1427,1013428677374107801),(1463,8412616123095850721344),(1466,130857454665901),(1486,1135034664748851407),(1520,130857454641328),(1523,4058752127208035762198),(1533,2048193),(1562,106115221569702),(1565,126457259827241),(1583,4058752127208035786790),(1632,123709823844559),(1634,1135032463845720169),(1655,981897982156210240),(1722,1892542),(1852,238708374383042582),(1863,2048231),(1865,1695934),(1904,1013428677710028960),(1932,1049465172316979241),(1933,8486475169637500305608),(1990,123709554892945),(2005,954848886466486293),(2049,454896551270432809),(2060,1892511),(2072,138553968263198),(2093,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1968572 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1d40c681572061 0x257c0058865018a 0x1b94326863f0442 0x1c34c85df0dbe) (w 0x345108793116e 0x1441b8e8f0fae 0x8da003c01b0002 0x10cc801400f8c7e)) (q (w 0x135c08387c90c46 0x1dbc4db86b70dfe 0x53c49e819f0f76 0x69453486c70516) (w 0x293474788030f26 0x245ce80c50bae 0x4002800d000e 0x8641b801b1442))) (q (q (w 0x7cc03a8aa12061 0x314007800b0042 0x345108007173a 0x400288370012) (w 0x40048cc50036 0x1e41b80050036 0xad45ba81111055 0x1c004c5e50e9e)) (q (w 0x1e00287930002 0x72006c74915ed 0x2c43c187bb0662 0x181436f864704fe) (w 0x1cac74787db034a 0x1e4c00685df000e 0x185200ec001000a 0xc37b83d7020e)))) (q (q (q (w 0x168c4b487bb060e 0x27ac00e867320b6 0x33bc2ef800d16de 0x20c44f289f3116e) (w 0x1f6c3028793034a 0x40038e8f1006 0x18f2001c01b000a 0xc294801f0c66)) (q (w 0x1e4c000872b14d2 0x260a001c007000a 0x6340ab800da032 0x2524005801d80ea) (w 0x1b94326863f0442 0x1a2c67785df0dbe 0x143028003116e 0x7e00389e30002))) (q (q (w 0x1934110801d1291 0xd7200eccc101b2 0x4ac06486210caa 0x24a403982d30932) (w 0x29a43268b271f1a 0x1f5c3c981a51062 0x18143a385d71d1e 0x40028003003e)) (q (w 0x32010c00713c6 0x844a4807510c6 0x2c00e869d12d2 0x4302801f001e) (w 0xc00389e3000a 0x400287930012 0xaa427e834c8007 0x170478d40058f12))))) (q (q (q (q (w 0x17ec31f886d1062 0x5c00a8018800f 0x9bc4ae40098022 0x3b841118008801b) (w 0x208a004c64d04ea 0x143c40188e902a6 0x131c43a83950e76 0x1444260800b0622)) (q (w 0xfe413a844d00b2 0x4c2ef803f0036 0xc39684891d26 0x252c4ab400f8002) (w 0x3eac0c4401192b2 0xf9c0a982b30022 0x20c43ed889f0f1e 0x31c0078bfb00d2))) (q (q (w 0x12247498013016e 0x88400180010e5a 0x262c27189508023 0x440058133065a) (w 0xec260800d04c6 0xc0008489018e 0x3b431e400d801e 0x3c64002801902f6)) (q (w 0x1f6c05887830f7e 0x177c5fd808d0fb2 0x1cb42448e930026 0x54c159811a800b) (w 0x1eec3c78be70e42 0x25440138a270ef6 0xc44196850f13f2 0x30ec002800b0332)))) (q (q (q (w 0x177c01f801b001a 0x1cb42448e930026 0x256c00780010006 0x1dec78c40058006) (w 0x21d43cd8be10f76 0x2cc2108065050e 0x3e62f8958801b 0x39e40c680711241)) (q (w 0x30d40a982b3001e 0x20c43ed878f07d2 0x1444005803f17f6 0xc13b82210912) (w 0x3a4c00480c70002 0x73c00080030912 0x1c06380b70982 0x4c2ef800d000a))) (q (q (w 0xc244872d1d26 0x13e401840078002 0x263eb87cf0d32 0x243c18f190f7d) (w 0x177c0068bfb102a 0x1cb42448e930026 0x177c0068005000e 0x12243968e930026)) (w 0xc4ad80010006 0x1600184891aea 0x429c803f0005 0xa)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h81 h91 h111 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1968572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u121 Z3143 121) 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z731,Z4085,Z731,Z731⟩,Z1434,(R u121 Z2102 121)⟩,⟨⟨Z174,Z3488,Z174,Z174⟩,(R u21 (R u1 Z849 1) 21),Z1582,Z2345⟩,⟨⟨(R u65 Z447 65),Z3774,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1040,Z1760,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z566,Z3964,Z566,Z566⟩,Z1213,(R u101 Z1898 101),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3206 u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z777,Z4112,Z777,Z777⟩,Z1496,Z2167⟩,⟨⟨Z261,Z3524,Z261,Z261⟩,Z924,Z1609,Z2370⟩,⟨⟨Z478,Z3896,Z478,Z478⟩,(R u21 Z1077 21),Z1798,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z609,Z3993,Z609,Z609⟩,Z1235,(R u101 Z1938 101),(R u127 Z2850 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z793,Z4135,Z793,Z793⟩,Z1524,Z2251⟩,⟨⟨Z333,Z3632,Z333,Z333⟩,(R u91 Z967 91),(R Z1657 u128 128),Z2395⟩,⟨⟨Z503,Z3919,Z503,Z503⟩,(R u85 Z1111 85),(R (R Z1840 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨⟨Z654,Z4026,Z654,Z654⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z1996 101),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,Z812,Z1545,(R u37 Z2284 37)⟩,⟨⟨Z401,Z3690,Z401,Z401⟩,(R (R Z1013 u28 28) u148 148),Z1728,(R Z2483 u111 111)⟩,⟨⟨(R Z538 u27 27),Z3940,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u85 Z1159 85),Z1870,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z698,Z4066,Z698,Z698⟩,(R u91 Z1375 91),Z2052,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3161 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z742,Z4089,Z742,Z742⟩,(R u21 Z1456 21),Z2117⟩,⟨⟨Z178,Z3495,Z178,Z178⟩,Z897,(R u127 (R u91 Z1586 91) 127),Z2353⟩,⟨⟨Z460,Z3817,Z460,Z460⟩,(R u21 Z1046 21),Z1765,Z2586⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z3969,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u120 Z1217 120),(R u37 Z1906 37),Z2798⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3252 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z781,Z4117,Z781,Z781⟩,Z1506,Z2188⟩,⟨⟨Z287,Z3553,Z287,Z287⟩,Z928,(R u64 Z1626 64),Z2374⟩,⟨⟨Z488,Z3903,Z488,Z488⟩,(R u21 Z1082 21),Z1808,(R Z2641 u123 123)⟩,⟨⟨Z615,Z4001,Z615,Z615⟩,(R Z1256 u27 27),Z1957,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3325,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z797,Z4142,Z797,Z797⟩,Z1530,Z2258⟩,⟨⟨(R Z347 u69 69),Z3639,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z971 91),(R u37 (R u1 Z1672 1) 37),Z2437⟩,⟨⟨Z507,Z3925,Z507,Z507⟩,(R u21 Z1130 21),Z1845,(R u120 Z2674 120)⟩,⟨⟨(R Z669 u69 69),Z4035,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1325,Z2011,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z151,Z3417,Z151,Z151⟩,Z816,Z1549,(R u101 Z2307 101)⟩,⟨⟨Z406,Z3746,Z406,Z406⟩,Z1017,Z1735,(R Z2487 u128 128)⟩,⟨⟨Z545,Z3946,Z545,Z545⟩,(R u85 Z1170 85),(R u37 Z1878 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z705,Z4070,Z705,Z705⟩,(R (R u91 Z1390 91) u123 123),(R u120 Z2056 120),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3168,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z751,Z4099,Z751,Z751⟩,(R u21 Z1467 21),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨Z182,Z3501,Z182,Z182⟩,Z903,(R u91 Z1591 91),Z2359⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,(R u21 Z1057 21),Z1774,Z2591⟩,⟨⟨Z592,Z3973,Z592,Z592⟩,(R u120 Z1221 120),(R u37 Z1911 37),(R (R Z2830 u56 56) u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z785,Z4124,Z785,Z785⟩,Z1512,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R Z296 u69 69),Z3601,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z934 u81 81),Z1638,Z2378⟩,⟨⟨Z495,Z3907,Z495,Z495⟩,(R u85 Z1103 85),Z1812,(R Z2646 u123 123)⟩,⟨⟨Z621,Z4017,Z621,Z621⟩,(R u121 (R u91 Z1274 91) 121),(R u37 Z1961 37),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z804,Z4152,Z804,Z804⟩,Z1537,Z2267⟩,⟨⟨Z372,Z3647,Z372,Z372⟩,Z981,(R u101 (R u65 Z1698 65) 101),(R u64 Z2451 64)⟩,⟨⟨Z511,Z3929,Z511,Z511⟩,(R u21 Z1140 21),Z1855,(R u120 Z2680 120)⟩,⟨⟨Z678,Z4039,Z678,Z678⟩,Z1336,(R Z2035 u56 56),(R u121 Z2932 121)⟩⟩,⟨⟨⟨Z159,Z3427,Z159,Z159⟩,Z820,Z1553,(R Z2325 u111 111)⟩,⟨⟨(R u1 Z420 1),Z3752,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1024,Z1751,(R u121 Z2516 121)⟩,⟨⟨(R u91 Z550 91),Z3950,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1187,(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z718,Z4074,Z718,Z718⟩,(R u91 Z1421 91),(R u57 Z2067 57),Z3105⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3178,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z773 u111 111),Z4105,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u85 Z1481 85),Z2161⟩,⟨⟨Z186,Z3517,Z186,Z186⟩,Z920,(R u127 (R u91 Z1597 91) 127),Z2366⟩,⟨⟨Z473,Z3871,Z473,Z473⟩,(R u85 Z1064 85),Z1787,Z2610⟩,⟨⟨Z600,Z3981,Z600,Z600⟩,Z1225,(R u101 Z1933 101),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3283 60) 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z789,Z4128,Z789,Z789⟩,Z1518,(R Z2220 u123 123)⟩,⟨⟨(R Z323 u5 5),Z3608,(R Z323 u5 5),(R Z323 u5 5)⟩,Z946,Z1653,Z2383⟩,⟨⟨Z499,Z3911,Z499,Z499⟩,(R u85 Z1107 85),Z1818,Z2651⟩,⟨⟨Z645,Z4022,Z645,Z645⟩,Z1293,(R u37 Z1972 37),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,(R u65 Z128 65),(R u65 Z128 65)⟩,Z808,Z1541,(R Z2274 u124 124)⟩,⟨⟨(R Z378 u136 136),Z3665,(R Z378 u136 136),(R Z378 u136 136)⟩,Z990,Z1723,Z2474⟩,⟨⟨Z521,Z3933,Z521,Z521⟩,(R u21 Z1145 21),Z1866,Z2689⟩,⟨⟨Z687,Z4043,Z687,Z687⟩,Z1340,Z2046,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z164,Z3449,Z164,Z164⟩,Z824,(R (R Z1576 u27 27) u63 63),Z2336⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1036,Z1755,Z2551⟩,⟨⟨(R u91 Z557 91),Z3954,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1194,(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨Z722,Z4081,Z722,Z722⟩,(R u91 Z1426 91),(R u57 Z2080 57),(R Z3129 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u121 Z3144 121) 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z735,Z4086,Z735,Z735⟩,Z1437,(R u121 Z2106 121)⟩,⟨⟨Z175,Z3489,Z175,Z175⟩,Z883,(R u127 Z1583 127),Z2346⟩,⟨⟨(R u65 Z450 65),Z3810,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1041,Z1761,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z567,Z3966,Z567,Z567⟩,Z1214,(R u101 Z1901 101),(R u120 Z2795 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3207 u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z778,Z4114,Z778,Z778⟩,Z1500,Z2168⟩,⟨⟨(R Z270 u5 5),Z3525,(R Z270 u5 5),(R Z270 u5 5)⟩,Z925,Z1620,Z2371⟩,⟨⟨Z479,Z3897,Z479,Z479⟩,(R u21 Z1078 21),Z1799,Z2626⟩,⟨⟨Z612,Z3995,Z612,Z612⟩,(R u57 Z1242 57),(R u101 Z1939 101),(R u127 Z2852 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3321,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z794,Z4136,Z794,Z794⟩,Z1525,Z2253⟩,⟨⟨Z334,Z3633,Z334,Z334⟩,Z968,(R Z1658 u128 128),Z2400⟩,⟨⟨Z504,Z3920,Z504,Z504⟩,(R u85 Z1112 85),(R (R Z1842 u44 44) u164 164),(R u60 Z2662 60)⟩,⟨⟨Z660,Z4027,Z660,Z660⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z1997 101),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z146,Z3390,Z146,Z146⟩,Z813,Z1546,(R u37 Z2287 37)⟩,⟨⟨Z403,Z3696,Z403,Z403⟩,(R (R Z1014 u28 28) u148 148),Z1729,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u91 Z541 91),Z3941,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1166 85),(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z700,Z4067,Z700,Z700⟩,(R u91 Z1378 91),(R u120 Z2053 120),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3162 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z743,Z4090,Z743,Z743⟩,(R u21 Z1458 21),Z2124⟩,⟨⟨Z179,Z3496,Z179,Z179⟩,Z898,Z1587,Z2354⟩,⟨⟨Z462,Z3820,Z462,Z462⟩,(R u21 Z1048 21),Z1770,Z2588⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z3970,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u120 Z1218 120),(R u37 Z1907 37),Z2799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z782,Z4118,Z782,Z782⟩,Z1507,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z288,Z3559,Z288,Z288⟩,Z929,(R (R Z1627 u28 28) u160 160),Z2375⟩,⟨⟨Z489,Z3904,Z489,Z489⟩,(R u21 Z1083 21),Z1809,(R Z2642 u123 123)⟩,⟨⟨Z616,Z4003,Z616,Z616⟩,(R u121 (R u91 Z1265 91) 121),Z1958,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z800,Z4143,Z800,Z800⟩,Z1532,Z2260⟩,⟨⟨(R Z349 u69 69),Z3641,(R Z349 u69 69),(R Z349 u69 69)⟩,Z972,(R u37 (R u1 Z1677 1) 37),(R u64 Z2438 64)⟩,⟨⟨Z508,Z3926,Z508,Z508⟩,(R u21 Z1131 21),Z1848,Z2676⟩,⟨⟨(R Z670 u69 69),Z4036,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1328,Z2016,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z155,Z3418,Z155,Z155⟩,Z817,Z1550,(R u101 Z2310 101)⟩,⟨⟨(R u1 Z408 1),Z3747,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1018,Z1737,Z2488⟩,⟨⟨(R u91 Z546 91),Z3947,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1171 85),(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z707,Z4071,Z707,Z707⟩,(R (R u91 Z1391 91) u123 123),(R u120 Z2057 120),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3172 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z756,Z4100,Z756,Z756⟩,(R Z1470 u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨Z183,Z3503,Z183,Z183⟩,Z904,(R u127 (R u91 Z1592 91) 127),Z2361⟩,⟨⟨Z470,Z3866,Z470,Z470⟩,(R u21 (R Z1059 u5 5) 21),Z1775,Z2592⟩,⟨⟨Z596,Z3974,Z596,Z596⟩,Z1222,(R u37 Z1912 37),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z786,Z4125,Z786,Z786⟩,Z1513,Z2205⟩,⟨⟨Z305,Z3602,Z305,Z305⟩,Z936,Z1643,Z2379⟩,⟨⟨Z496,Z3908,Z496,Z496⟩,(R u85 Z1104 85),Z1813,Z2647⟩,⟨⟨Z622,Z4019,Z622,Z622⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z1969 37),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3352,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z805,Z4158,Z805,Z805⟩,Z1538,(R Z2270 u124 124)⟩,⟨⟨(R Z375 u136 136),Z3651,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u91 Z982 91),(R u101 (R u65 Z1703 65) 101),(R u64 Z2455 64)⟩,⟨⟨Z512,Z3930,Z512,Z512⟩,(R u21 Z1141 21),Z1857,Z2683⟩,⟨⟨Z681,Z4040,Z681,Z681⟩,Z1337,Z2042,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z160,Z3428,Z160,Z160⟩,Z821,Z1556,Z2329⟩,⟨⟨(R Z429 u137 137),Z3754,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1027,Z1752,(R Z2537 u81 81)⟩,⟨⟨(R u91 Z554 91),Z3951,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1188,(R u101 Z1889 101),Z2771⟩,⟨⟨Z719,Z4077,Z719,Z719⟩,(R u91 Z1422 91),(R u57 Z2070 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3183 u58 58) u190 190),Z35,Z35⟩,⟨(R Z774 u111 111),Z4106,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u85 Z1482 85),Z2164⟩,⟨⟨Z187,Z3519,Z187,Z187⟩,Z921,(R u127 (R u91 Z1598 91) 127),Z2367⟩,⟨⟨Z474,Z3872,Z474,Z474⟩,(R u85 Z1066 85),Z1788,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z602,Z3983,Z602,Z602⟩,(R u120 Z1226 120),(R u101 Z1934 101),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨⟨Z87,(R u64 (R (R Z3288 u56 56) u63 63) 64),Z87,Z87⟩,⟨Z790,Z4131,Z790,Z790⟩,Z1519,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R Z326 u5 5),Z3609,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z957 u27 27),(R Z1654 u128 128),Z2387⟩,⟨⟨Z500,Z3912,Z500,Z500⟩,(R u85 Z1108 85),Z1819,(R u60 Z2655 60)⟩,⟨⟨Z647,Z4023,Z647,Z647⟩,Z1294,(R u37 Z1973 37),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,(R u65 Z129 65),(R u65 Z129 65)⟩,Z809,Z1542,(R Z2275 u124 124)⟩,⟨⟨Z385,Z3666,Z385,Z385⟩,Z992,Z1724,Z2476⟩,⟨⟨Z525,Z3934,Z525,Z525⟩,(R Z1154 u151 151),Z1867,(R u120 Z2692 120)⟩,⟨⟨Z689,Z4044,Z689,Z689⟩,(R u91 Z1369 91),Z2048,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z165,Z3470,Z165,Z165⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1578 u27 27) u63 63),Z2340⟩,⟨⟨(R u65 Z441 65),Z3767,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1037,Z1756,Z2560⟩,⟨⟨(R u91 Z558 91),Z3955,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1196,(R u101 Z1894 101),(R u120 Z2791 120)⟩,⟨⟨Z723,Z4082,Z723,Z723⟩,(R u91 Z1428 91),(R u121 Z2093 121),(R u127 (R u121 Z3132 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3150 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z736,Z4087,Z736,Z736⟩,(R Z1446 u124 124),(R u121 Z2109 121)⟩,⟨⟨Z176,Z3491,Z176,Z176⟩,Z894,(R u91 Z1584 91),Z2347⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,(R u21 Z1044 21),Z1762,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z576,Z3967,Z576,Z576⟩,(R u120 Z1215 120),(R u101 (R Z1904 u69 69) 101),Z2796⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3208 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z779,Z4115,Z779,Z779⟩,Z1501,Z2169⟩,⟨⟨(R Z272 u5 5),Z3546,(R Z272 u5 5),(R Z272 u5 5)⟩,Z926,(R u64 Z1621 64),Z2372⟩,⟨⟨Z480,Z3900,Z480,Z480⟩,(R u21 Z1080 21),Z1800,Z2627⟩,⟨⟨Z613,Z3997,Z613,Z613⟩,(R u57 Z1245 57),(R u101 Z1940 101),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3322,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z795,Z4139,Z795,Z795⟩,Z1527,Z2254⟩,⟨⟨Z335,Z3635,Z335,Z335⟩,Z969,Z1659,(R Z2406 u63 63)⟩,⟨⟨Z505,Z3922,Z505,Z505⟩,Z1128,(R (R Z1843 u44 44) u164 164),Z2663⟩,⟨⟨(R Z665 u69 69),Z4028,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2000 101),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z149,Z3412,Z149,Z149⟩,Z814,Z1547,(R u37 Z2290 37)⟩,⟨⟨Z404,Z3742,Z404,Z404⟩,(R (R Z1015 u28 28) u148 148),Z1732,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z542,Z3943,Z542,Z542⟩,(R u85 Z1167 85),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z702,Z4068,Z702,Z702⟩,(R u91 Z1384 91),(R u120 Z2054 120),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3166,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z745 u143 143),Z4092,(R Z745 u143 143),(R Z745 u143 143)⟩,(R u21 Z1462 21),Z2135⟩,⟨⟨Z180,Z3498,Z180,Z180⟩,Z899,(R u127 Z1588 127),Z2356⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,(R u21 Z1049 21),Z1771,Z2589⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z3971,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1219,(R u37 Z1908 37),Z2804⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z783,Z4119,Z783,Z783⟩,Z1510,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z291,Z3560,Z291,Z291⟩,(R Z930 u81 81),Z1634,Z2376⟩,⟨⟨Z491,Z3905,Z491,Z491⟩,(R u21 Z1085 21),Z1810,(R Z2644 u123 123)⟩,⟨⟨Z617,Z4006,Z617,Z617⟩,(R u121 Z1268 121),(R u37 Z1959 37),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z801,Z4146,Z801,Z801⟩,Z1533,Z2262⟩,⟨⟨(R Z352 u69 69),Z3644,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z979 91),(R u37 (R u1 Z1678 1) 37),Z2439⟩,⟨⟨Z509,Z3927,Z509,Z509⟩,(R u21 Z1132 21),Z1849,Z2677⟩,⟨⟨Z671,Z4037,Z671,Z671⟩,Z1331,Z2029,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩,⟨⟨⟨Z156,Z3424,Z156,Z156⟩,Z818,Z1551,(R u101 Z2311 101)⟩,⟨⟨(R u1 Z411 1),Z3749,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1019,Z1749,(R u57 Z2490 57)⟩,⟨⟨Z547,Z3948,Z547,Z547⟩,Z1180,(R u37 Z1882 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z710,Z4072,Z710,Z710⟩,(R (R u91 Z1392 91) u123 123),Z2059,(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3173 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z771,Z4103,Z771,Z771⟩,(R u85 Z1475 85),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨Z184,Z3505,Z184,Z184⟩,Z906,(R u127 Z1595 127),Z2362⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,(R u85 Z1060 85),Z1782,Z2593⟩,⟨⟨Z597,Z3975,Z597,Z597⟩,(R u120 Z1223 120),(R u37 Z1913 37),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u60 Z3276 60) 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z787,Z4126,Z787,Z787⟩,Z1514,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨Z308,Z3603,Z308,Z308⟩,Z942,Z1644,Z2380⟩,⟨⟨Z497,Z3909,Z497,Z497⟩,(R u85 Z1105 85),Z1814,(R u60 Z2649 60)⟩,⟨⟨(R Z643 u5 5),Z4020,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u121 Z1280 121),(R u37 Z1970 37),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3353,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z806,Z4159,Z806,Z806⟩,Z1539,(R Z2272 u124 124)⟩,⟨⟨(R Z376 u136 136),Z3661,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z985 u81 81),(R u101 (R u65 Z1704 65) 101),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z516,Z3931,Z516,Z516⟩,(R u21 Z1142 21),Z1859,(R u120 Z2685 120)⟩,⟨⟨Z683,Z4041,Z683,Z683⟩,Z1338,(R u120 Z2043 120),(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z161,Z3430,Z161,Z161⟩,Z822,Z1561,Z2330⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1029,Z1753,Z2541⟩,⟨⟨(R u91 Z555 91),Z3952,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1190,(R u101 Z1890 101),(R Z2776 u56 56)⟩,⟨⟨Z720,Z4079,Z720,Z720⟩,(R u91 Z1423 91),(R u57 Z2074 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3193,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z775 u111 111),Z4107,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u85 Z1487 85),Z2165⟩,⟨⟨Z188,Z3521,Z188,Z188⟩,Z922,(R u127 Z1599 127),Z2368⟩,⟨⟨Z475,Z3892,Z475,Z475⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1796,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z603,Z3987,Z603,Z603⟩,(R u120 Z1227 120),(R u101 Z1936 101),(R u120 Z2842 120)⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨Z791,Z4133,Z791,Z791⟩,Z1520,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z331,Z3612,Z331,Z331⟩,(R Z960 u27 27),(R Z1655 u128 128),Z2389⟩,⟨⟨Z501,Z3916,Z501,Z501⟩,(R u85 Z1109 85),Z1822,(R u60 Z2656 60)⟩,⟨⟨Z648,Z4024,Z648,Z648⟩,Z1296,(R u101 Z1985 101),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3376,(R u65 Z130 65),(R u65 Z130 65)⟩,Z810,Z1543,Z2276⟩,⟨⟨Z396,Z3668,Z396,Z396⟩,Z1001,Z1726,Z2479⟩,⟨⟨Z530,Z3935,Z530,Z530⟩,(R u85 Z1156 85),Z1868,(R Z2697 u124 124)⟩,⟨⟨(R Z692 u142 142),Z4048,(R Z692 u142 142),(R Z692 u142 142)⟩,(R u91 Z1372 91),(R u120 Z2049 120),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z172,Z3471,Z172,Z172⟩,(R u21 (R u1 Z842 1) 21),(R (R Z1579 u27 27) u63 63),Z2341⟩,⟨⟨(R u65 Z443 65),Z3769,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1038,Z1757,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z560,Z3959,Z560,Z560⟩,Z1199,(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨Z724,Z4083,Z724,Z724⟩,Z1431,(R u121 Z2096 121),(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z741,Z4088,Z741,Z741⟩,(R u21 Z1452 21),Z2112⟩,⟨⟨Z177,Z3493,Z177,Z177⟩,Z896,(R u91 Z1585 91),Z2348⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,(R u21 Z1045 21),Z1763,Z2583⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z3968,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,Z1216,Z1905,Z2797⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3210 u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z780,Z4116,Z780,Z780⟩,Z1503,Z2170⟩,⟨⟨Z284,Z3547,Z284,Z284⟩,Z927,(R u64 Z1622 64),Z2373⟩,⟨⟨Z486,Z3901,Z486,Z486⟩,(R u21 Z1081 21),Z1801,Z2639⟩,⟨⟨Z614,Z3999,Z614,Z614⟩,(R u57 Z1254 57),(R u101 Z1941 101),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3323,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z796,Z4141,Z796,Z796⟩,Z1529,Z2256⟩,⟨⟨Z336,Z3637,Z336,Z336⟩,(R u91 Z970 91),(R u37 (R u1 Z1666 1) 37),Z2435⟩,⟨⟨Z506,Z3923,Z506,Z506⟩,Z1129,(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60)⟩,⟨⟨(R Z668 u69 69),Z4032,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2009 u111 111),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z150,Z3415,Z150,Z150⟩,Z815,Z1548,(R Z2299 u173 173)⟩,⟨⟨Z405,Z3743,Z405,Z405⟩,Z1016,Z1734,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u91 Z544 91),Z3944,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u85 Z1168 85),(R u37 Z1876 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z703,Z4069,Z703,Z703⟩,(R (R u91 Z1389 91) u123 123),Z2055,(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3167,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z748 u143 143),Z4093,(R Z748 u143 143),(R Z748 u143 143)⟩,(R u21 Z1464 21),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨Z181,Z3500,Z181,Z181⟩,Z901,(R u127 Z1589 127),Z2358⟩,⟨⟨Z466,Z3825,Z466,Z466⟩,(R u21 Z1050 21),Z1773,Z2590⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z3972,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1220,(R u37 Z1910 37),Z2806⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z784,Z4122,Z784,Z784⟩,Z1511,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z292,Z3598,Z292,Z292⟩,(R Z932 u81 81),Z1635,Z2377⟩,⟨⟨Z492,Z3906,Z492,Z492⟩,(R Z1102 u150 150),Z1811,(R Z2645 u123 123)⟩,⟨⟨Z619,Z4013,Z619,Z619⟩,(R u121 Z1271 121),(R u37 Z1960 37),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z803,Z4148,Z803,Z803⟩,Z1536,Z2264⟩,⟨⟨Z353,Z3645,Z353,Z353⟩,(R u91 Z980 91),(R u101 (R u65 Z1692 65) 101),(R u64 Z2445 64)⟩,⟨⟨Z510,Z3928,Z510,Z510⟩,(R u21 Z1133 21),Z1853,(R u120 Z2679 120)⟩,⟨⟨Z677,Z4038,Z677,Z677⟩,Z1335,(R Z2034 u56 56),(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z158,Z3425,Z158,Z158⟩,Z819,Z1552,(R u101 Z2320 101)⟩,⟨⟨(R u1 Z414 1),Z3750,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1023,Z1750,Z2511⟩,⟨⟨(R u91 Z548 91),Z3949,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1182,(R u37 Z1885 37),Z2753⟩,⟨⟨Z716,Z4073,Z716,Z716⟩,(R (R u91 Z1393 91) u123 123),Z2064,(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3174 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z772 u111 111),Z4104,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u85 Z1478 85),Z2147⟩,⟨⟨Z185,Z3506,Z185,Z185⟩,Z908,(R u91 Z1596 91),Z2365⟩,⟨⟨Z472,Z3869,Z472,Z472⟩,(R u85 Z1062 85),Z1785,Z2594⟩,⟨⟨Z598,Z3979,Z598,Z598⟩,(R u120 Z1224 120),(R u101 Z1932 101),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3277 60) 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z788,Z4127,Z788,Z788⟩,Z1517,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨Z317,Z3604,Z317,Z317⟩,Z943,Z1646,Z2381⟩,⟨⟨Z498,Z3910,Z498,Z498⟩,(R u85 Z1106 85),Z1817,Z2650⟩,⟨⟨(R Z644 u5 5),Z4021,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1288,(R u37 Z1971 37),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R u65 Z127 65),(R u65 Z127 65)⟩,Z807,Z1540,(R Z2273 u124 124)⟩,⟨⟨(R Z377 u136 136),Z3663,(R Z377 u136 136),(R Z377 u136 136)⟩,Z989,Z1712,Z2472⟩,⟨⟨Z519,Z3932,Z519,Z519⟩,(R u21 Z1144 21),Z1865,(R u120 Z2686 120)⟩,⟨⟨Z684,Z4042,Z684,Z684⟩,Z1339,(R u120 Z2045 120),(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z163,Z3445,Z163,Z163⟩,Z823,(R (R Z1575 u27 27) u63 63),Z2335⟩,⟨⟨(R u65 Z437 65),Z3757,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1031,Z1754,Z2547⟩,⟨⟨Z556,Z3953,Z556,Z556⟩,Z1193,(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨Z721,Z4080,Z721,Z721⟩,(R u91 Z1425 91),(R u57 Z2076 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3205 u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z776 u111 111),Z4108,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u85 Z1493 85),Z2166⟩,⟨⟨Z190,Z3522,Z190,Z190⟩,Z923,Z1606,Z2369⟩,⟨⟨Z477,Z3895,Z477,Z477⟩,Z1076,Z1797,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z604,Z3990,Z604,Z604⟩,(R u120 Z1228 120),(R u101 Z1937 101),(R u127 Z2849 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3318,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z792,Z4134,Z792,Z792⟩,Z1521,Z2250⟩,⟨⟨Z332,Z3613,Z332,Z332⟩,(R Z962 u27 27),(R Z1656 u128 128),Z2391⟩,⟨⟨Z502,Z3918,Z502,Z502⟩,(R u85 Z1110 85),(R (R Z1839 u44 44) u164 164),Z2657⟩,⟨⟨Z651,Z4025,Z651,Z651⟩,Z1305,(R u101 Z1987 101),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨Z139,Z3384,Z139,Z139⟩,Z811,Z1544,(R u37 Z2278 37)⟩,⟨⟨Z400,Z3670,Z400,Z400⟩,(R (R Z1011 u28 28) u148 148),Z1727,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R Z533 u27 27),Z3938,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1157 85),Z1869,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z695 u142 142),Z4065,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u91 Z1373 91),(R u120 Z2051 120),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z173,Z3475,Z173,Z173⟩,(R u21 (R u1 Z847 1) 21),(R u91 Z1580 91),Z2342⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1039,Z1758,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z565,Z3963,Z565,Z565⟩,(R Z1206 u56 56),(R u101 Z1896 101),(R u120 Z2793 120)⟩,⟨⟨Z728,Z4084,Z728,Z728⟩,Z1432,(R u121 Z2100 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
