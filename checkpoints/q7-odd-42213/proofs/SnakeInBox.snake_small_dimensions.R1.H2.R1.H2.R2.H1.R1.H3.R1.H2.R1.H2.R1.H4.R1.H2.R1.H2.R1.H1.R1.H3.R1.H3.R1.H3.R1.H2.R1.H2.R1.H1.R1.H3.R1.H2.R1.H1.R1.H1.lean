import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 138550679928886) (lf 123708011454623) (lf 123708011454623)) (lf 7084410014100092207262) (lf 12986944728738600452128)) (node (node (lf 42333143965709) (lf 3490135) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433773) (lf 136354743648356) (lf 1433773) (lf 1433773)) (lf 8486466157489704943750) (lf 15638241449)) (node (node (lf 47830433718291) (lf 3342721) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 6375989263) (lf 2007267)) (node (node (lf 10478020867438799962124) (lf 116558836432926) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12819341499) (lf 972895731106496662) (lf 139104597409980))) (node (node (node (lf 9463472261) (lf 3522869) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (lf 680003) (lf 59930162274341)) (node (node (lf 113809185431687) (lf 3342691) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 119311039013001) (lf 2056427)) (node (node (lf 118207768879251) (lf 9664552976) (lf 118207768879251) (lf 118207768879251)) (lf 169328817643570) (lf 14027448521) (lf 16712114357)) (node (node (lf 1302559) (lf 14362001443) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 123709622493337) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682631049348) (lf 117661166649416) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 125907840344261) (lf 56631493189671)) (node (node (lf 7674638247921714299016) (lf 3342701) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 1679555) (lf 1957999)) (node (node (lf 1261025489527685128) (lf 123155503644696) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819292311) (lf 6107603027) (lf 16577650871)) (node (node (lf 720663361889681550) (lf 15302197348) (lf 720663361889681550) (lf 720663361889681550)) (lf 139101174472877) (lf 6376087635) (lf 3178765))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1035927981531652230) (lf 123159664394326) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56629748359175) (lf 66527500755045)) (node (node (lf 117108525670547) (lf 3506553) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 7315496973) (lf 15906709713)) (node (node (lf 120407194837147) (lf 116558702215196) (lf 120407194837147) (lf 120407194837147)) (lf 16711688373) (lf 186923151433796) (lf 16846119099)) (node (node (lf 53328528777241) (lf 12080472116) (lf 53328528777241) (lf 53328528777241)) (lf 34638307647519) (lf 68725718556749) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 116561118134336) (lf 123705863938193) (lf 123705863938193)) (lf 4362592289) (lf 15101264032)) (node (node (lf 95118293082253) (lf 3277149) (lf 95118293082253) (lf 95118293082253)) (node (lf 1925295) (lf 136354877866086) (lf 1925295) (lf 1925295)) (lf 57729259986953) (lf 16712016073)) (node (node (lf 30238247673863) (lf 9663963152) (lf 30238247673863) (lf 30238247673863)) (lf 3959873587) (lf 16040714439) (lf 2023651)) (node (node (lf 88521223397525) (lf 126454441230366) (lf 88521223397525) (lf 88521223397525)) (lf 12819325083) (lf 1108003719927611542) (lf 16779165886))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 15033983072) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1728707) (lf 130307497681093)) (node (node (lf 927837190414786694) (lf 3506533) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 8560262138234951729288) (lf 13429720636300764741676)) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (lf 12685058213) (lf 123709085556937) (lf 16443547861)) (node (node (lf 34636696870935) (lf 1925155) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810909) (lf 136904298930377) (lf 3260675))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 10846928735012479320070) (lf 13422649416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 125907571875973) (lf 13208364209916567142438)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 1794255) (lf 16040911023)) (node (node (lf 153933775577096) (lf 15771828248) (lf 153933775577096) (lf 153933775577096)) (lf 12953510069) (lf 14430150867) (lf 16712114409)) (node (node (lf 855771350710796430) (lf 16644374648) (lf 855771350710796430) (lf 855771350710796430)) (lf 139100905971869) (lf 16846119067) (lf 3358995))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289447) (lf 15772336214) (lf 128104984289447) (lf 128104984289447)) (lf 118211393167559) (lf 1621361843598311496)) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 15906480325) (lf 1071986469257216176)) (node (node (lf 120407194820755) (lf 126454307012636) (lf 120407194820755) (lf 120407194820755)) (lf 12953395353) (lf 1098997070630109332) (lf 8389615677)) (node (node (lf 53328528744465) (lf 105565330604086) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372703) (lf 53332690034775) (lf 3490077)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 126456722931776) (lf 123708011454609) (lf 123708011454609)) (lf 12953575585) (lf 1859683)) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094042157) (lf 16912449643) (lf 4094042157) (lf 4094042157)) (lf 12101532526851584983048) (lf 9150634525732254580904)) (node (node (lf 47830836371475) (lf 105562780467216) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 1712209) (lf 2056403)) (node (node (lf 103914386186381) (lf 138549069316126) (lf 103914386186381) (lf 103914386186381)) (lf 1548349) (lf 119311441764505) (lf 8389599297))) (node (node (node (lf 13221798021) (lf 3162431) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 15436636262) (lf 125905692598437) (lf 125905692598437)) (lf 55530505183301) (lf 9003074085041039229092)) (node (node (lf 26939175837705) (lf 3424615) (lf 26939175837705) (lf 26939175837705)) (lf 8707709976289488437388) (lf 630851) (lf 15906676909)) (node (node (lf 118208171532423) (lf 98966247473176) (lf 118208171532423) (lf 118208171532423)) (lf 34638307581975) (lf 14027432081) (lf 16712130791)) (node (node (lf 86440483642843358226989070) (lf 12215189558) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139101174472891) (lf 8265118743802991411352) (lf 3416479))) (node (node (node (lf 13355901063) (lf 3457353) (lf 13355901063) (lf 13355901063)) (node (lf 127005338443943) (lf 117661971955796) (lf 127005338443943) (lf 127005338443943)) (lf 7822338331541218279556) (lf 128108608413863)) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 14563877013) (lf 10469269532) (lf 14563877013) (lf 14563877013)) (lf 12953510057) (lf 14430134419) (lf 2056315)) (node (node (lf 53328528793629) (lf 12080144436) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808193998979228) (lf 68725718605909) (lf 3277079))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 126458870415456) (lf 97318121808009) (lf 97318121808009)) (lf 118210990497927) (lf 16712016103)) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (lf 11879686313) (lf 1695823) (lf 1007699)) (node (node (lf 981871590655615122) (lf 10603487262) (lf 981871590655615122) (lf 981871590655615122)) (lf 864791196094234776) (lf 1761367) (lf 8389369917)) (node (node (lf 88521357631641) (lf 116560447045686) (lf 88521357631641) (lf 88521357631641)) (lf 12953575583) (lf 52232641437727) (lf 3522847)))) (node (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 138551351017536) (lf 303139) (lf 303139)) (lf 869299194305052832) (lf 1053968771944571074)) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (lf 7315234853) (lf 119310502125765) (lf 1007723)) (node (node (lf 47832446984199) (lf 116557896908816) (lf 47832446984199) (lf 47832446984199)) (lf 837769598330101906) (lf 12396644407632502292552) (lf 9224480056518695862450)) (node (node (lf 846764701413228692) (lf 12885426211) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570860085) (lf 136903762043081) (lf 211114555015232))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 16644595832) (lf 125906229502117) (lf 125906229502117)) (lf 55531042086981) (lf 9003074085041038983332)) (node (node (lf 82209907429036952849072136) (lf 3211625) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243495) (lf 745539) (lf 139104127590605)) (node (node (lf 7895918115861830975622) (lf 13087473688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036613654) (lf 15101206673) (lf 2023639)) (node (node (lf 105014166282395) (lf 13423149128) (lf 105014166282395) (lf 105014166282395)) (lf 106115557138605) (lf 1794139) (lf 3178761))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005338427527) (lf 14227955796) (lf 127005338427527) (lf 127005338427527)) (lf 47834058006599) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 6241755205) (lf 16040960209)) (node (node (lf 10404369013426501156891) (lf 105563585773596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711606441) (lf 1531274456545771588) (lf 16980599003)) (node (node (lf 53328528793617) (lf 117659824472116) (lf 53328528793617) (lf 53328528793617)) (lf 35738356211759) (lf 53332555767837) (lf 3490073))) (node (node (node (lf 110512261177481) (lf 3539285) (lf 110512261177481) (lf 110512261177481)) (node (lf 15637815465) (lf 138553498501216) (lf 15637815465) (lf 15637815465)) (lf 127008023044231) (lf 136904835915945)) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751733905) (lf 6375989319) (lf 679987)) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 1540278906820018198) (lf 139105000128748)) (node (node (lf 106113677910169) (lf 126456051843126) (lf 106113677910169) (lf 106113677910169)) (lf 105015642808479) (lf 6510338141) (lf 3326245))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 106113677893785) (lf 12885450816) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 123709622460577)) (node (node (lf 9887797121270329483268) (lf 3539287) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1532077) (lf 138553766936676) (lf 1532077) (lf 1532077)) (lf 1646665) (lf 136904835899593)) (node (node (lf 17044108140551) (lf 83572547584016) (lf 17044108140551) (lf 17044108140551)) (lf 3691421747) (lf 14027448519) (lf 2007251)) (node (node (lf 10478164998020239958042) (lf 117658348077086) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 12685107355) (lf 1108004270019068054) (lf 16779231470))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 14362001475) (lf 55528894341157) (lf 55528894341157)) (lf 811075) (lf 13134568226422340206660)) (node (node (lf 96217938927759) (lf 3375461) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 87421443301511) (lf 15771762704) (lf 87421443301511) (lf 87421443301511)) (lf 169328347856932) (lf 15101206735) (lf 16980549861)) (node (node (lf 18144022454295) (lf 15033172003) (lf 18144022454295) (lf 18144022454295)) (lf 68723839311901) (lf 136903762026697) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (lf 112713432342661) (lf 13208364209916567371846)) (node (node (lf 7674638256168252850316) (lf 3162479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91277957943850287122137102) (lf 1794253) (lf 1648378493627121710)) (node (node (lf 153933775577110) (lf 125354526933016) (lf 153933775577110) (lf 153933775577110)) (lf 12282290327) (lf 5704933395) (lf 2039929)) (node (node (lf 855771900802187414) (lf 15436415078) (lf 855771900802187414) (lf 855771900802187414)) (lf 139101174472861) (lf 6376087579) (lf 3244301))) (node (node (node (lf 92918464454791) (lf 3457357) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824421) (lf 125358687682646) (lf 97318121824421) (lf 97318121824421)) (lf 56630687948871) (lf 57731273498697)) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (lf 97318524493969) (lf 100344827939109294114897932) (lf 15906513073)) (node (node (lf 120407060603027) (lf 117658213859356) (lf 120407060603027) (lf 120407060603027)) (lf 12148088985) (lf 119311307530389) (lf 2072701)) (node (node (lf 53328528777233) (lf 15772057652) (lf 53328528777233) (lf 53328528777233)) (lf 11732417495893935505438) (lf 51132995575837) (lf 3326235)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 117660629778496) (lf 123708011454621) (lf 123708011454621)) (lf 35738221944865) (lf 15101198496)) (node (node (lf 112710479126669) (lf 3342685) (lf 112710479126669) (lf 112710479126669)) (node (lf 128655344124076) (lf 138553901154406) (lf 128655344124076) (lf 128655344124076)) (lf 57729259970569) (lf 16712016041)) (node (node (lf 47830433718279) (lf 11275468816) (lf 47830433718279) (lf 47830433718279)) (lf 3691405331) (lf 13893165199) (lf 2023635)) (node (node (lf 103914654638235) (lf 10604077086) (lf 103914654638235) (lf 103914654638235)) (lf 12550824091) (lf 123709622509781) (lf 16510730430))) (node (node (node (lf 13221601413) (lf 3178813) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 15301640259) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1859779) (lf 130307766132933)) (node (node (lf 927837191354310790) (lf 3539301) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992653) (lf 8560262142083443769480) (lf 13429788191944845393964)) (node (node (lf 118208171532435) (lf 86871619387416) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 14027432137) (lf 16443547829)) (node (node (lf 52228882915351) (lf 16643981347) (lf 52228882915351) (lf 52228882915351)) (lf 95509714830349899919622172) (lf 123709622395033) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 15772221512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377247941) (lf 13208364209366475784230)) (node (node (lf 10109185075051814371347) (lf 3342703) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 11745419407) (lf 1925327) (lf 1958095)) (node (node (lf 10805780631) (lf 136349643374616) (lf 10805780631) (lf 10805780631)) (lf 12282405033) (lf 14698586323) (lf 16712114393)) (node (node (lf 1318945) (lf 16912810108) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 137453652033690) (lf 3391763))) (node (node (node (lf 110512261111943) (lf 3260753) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342766217) (lf 136353804124246) (lf 11342766217) (lf 11342766217)) (lf 127007486189767) (lf 15638257893)) (node (node (lf 99516339626117) (lf 3277179) (lf 99516339626117) (lf 99516339626117)) (lf 11879702673) (lf 13758931085) (lf 130857723101360)) (node (node (lf 120409073901723) (lf 10469859356) (lf 120409073901723) (lf 120409073901723)) (lf 16711688361) (lf 9002984002601856041108) (lf 68727731888189)) (node (node (lf 53330676293657) (lf 12214362166) (lf 53330676293657) (lf 53330676293657)) (lf 12953575607) (lf 53332690001999) (lf 3522845)))) (node (node (node (node (lf 106662426886276) (lf 3211569) (lf 106662426886276) (lf 106662426886276)) (node (lf 7084274890716363292816) (lf 12885778496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559217) (lf 6913040483)) (node (node (lf 112711552966797) (lf 3342687) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702989) (lf 16913358972) (lf 3288702989) (lf 3288702989)) (lf 12101532530700077023240) (lf 893035)) (node (node (lf 47832446984211) (lf 9664225296) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 53331750412361) (lf 2056371)) (node (node (lf 103914654638229) (lf 1376291) (lf 103914654638229) (lf 103914654638229)) (lf 35738222026805) (lf 123709622509769) (lf 8389402689))) (node (node (node (lf 1105927) (lf 3277119) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 876611) (lf 125906229469349) (lf 125906229469349)) (lf 55531042054213) (lf 8707908163813707907236)) (node (node (lf 44531361882121) (lf 3457383) (lf 44531361882121) (lf 44531361882121)) (lf 1433647) (lf 745549) (lf 16980484301)) (node (node (lf 118209782210711) (lf 100065759117336) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036711974) (lf 15101206729) (lf 16712130775)) (node (node (lf 86441664369572614550798358) (lf 12886278208) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 9150593986187843240088) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 123159530176596) (lf 127005875314855) (lf 127005875314855)) (lf 8412634141899923931268) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (lf 16040452239) (lf 1679437) (lf 16040911023)) (node (node (lf 1269787) (lf 11275567132) (lf 1269787) (lf 1269787)) (lf 12953510041) (lf 14698569875) (lf 8389615675)) (node (node (lf 18144022437905) (lf 13087703092) (lf 18144022437905) (lf 18144022437905)) (lf 1564735) (lf 51133398294557) (lf 3375385))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 11342749833) (lf 15033262176) (lf 11342749833) (lf 11342749833)) (lf 127007083520135) (lf 15638257865)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766673) (lf 5436465223) (lf 1007667)) (node (node (lf 981886983952629915) (lf 11275583518) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116998272919437464) (lf 52232641372183) (lf 68726792364093)) (node (node (lf 88521357631633) (lf 117659958689846) (lf 88521357631633) (lf 88521357631633)) (lf 105015911309471) (lf 12913153249393756454942) (lf 3326241)))) (node (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 13422362691) (lf 319523) (lf 319523)) (lf 1597507) (lf 1876069)) (node (node (lf 43432789811215) (lf 3539297) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 119311039013063) (lf 1941739)) (node (node (lf 84022336846697872777953286) (lf 117657408552976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 12396644407632502292496) (lf 16980582645)) (node (node (lf 846764701413228684) (lf 1597475) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738221977645) (lf 119311441666201) (lf 211114554818624))) (node (node (node (lf 4764852231) (lf 3408193) (lf 4764852231) (lf 4764852231)) (node (lf 125906229436549) (lf 16912449603) (lf 125906229436549) (lf 125906229436549)) (lf 55531042021381) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 3178861) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154436111) (lf 876635) (lf 139104127590573)) (node (node (lf 7896026205551489900690) (lf 109961363914776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11437260579116744491030) (lf 8265082710607389065360) (lf 2023607)) (node (node (lf 105014166282391) (lf 14228455508) (lf 105014166282391) (lf 105014166282391)) (lf 106115557138589) (lf 6376104027) (lf 3211529))) (node (node (node (lf 40133852209157) (lf 3244363) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875298439) (lf 15772319828) (lf 127005875298439) (lf 127005875298439)) (lf 56630151028807) (lf 9076870068535266164902)) (node (node (lf 86321931657363) (lf 3424633) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 7315497029) (lf 16040960177)) (node (node (lf 10404369013426501148690) (lf 10469531676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711606425) (lf 186923151433810) (lf 16980598971)) (node (node (lf 53330676293663) (lf 123157382692916) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 68725987057741) (lf 3522841))) (node (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 126459138850916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 1237015) (lf 3178881) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 7449731143) (lf 1666398938913718322)) (node (node (lf 51129505521691) (lf 10603749406) (lf 51129505521691) (lf 51129505521691)) (lf 4094124083) (lf 1540282755446259734) (lf 1139548161054703804)) (node (node (lf 123705863954585) (lf 12214689846) (lf 123705863954585) (lf 123705863954585)) (lf 12819292335) (lf 53332690051105) (lf 3162407))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938201) (lf 13087801408) (lf 123705863938201) (lf 123705863938201)) (lf 35738356260897) (lf 15101264080)) (node (node (lf 9887797121271134789636) (lf 3178845) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1925293) (lf 15435915366) (lf 1925293) (lf 1925293)) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 30238650343447) (lf 85771570872336) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 16040730831) (lf 2007219)) (node (node (lf 10478164998020038606860) (lf 123155906297886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16845873339) (lf 9076770979996205891734) (lf 137455464202430))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 55528357404677) (lf 14362894422) (lf 55528357404677) (lf 55528357404677)) (lf 1614019) (lf 13134568226422340206628)) (node (node (lf 113810124972175) (lf 3391845) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 7969930299079227113608) (lf 68726792429645)) (node (node (lf 118208171548823) (lf 136349106503696) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136125476) (lf 123709085573265) (lf 16980549845)) (node (node (lf 34636831121435) (lf 15301640227) (lf 34636831121435) (lf 34636831121435)) (lf 33538661785629) (lf 119311307448473) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 56628540203047) (lf 125357748158536) (lf 56628540203047) (lf 56628540203047)) (lf 125908377215173) (lf 13208364209916567371814)) (node (node (lf 7674638256168252850312) (lf 3211631) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 1925325) (lf 1958119)) (node (node (lf 153933305790472) (lf 126454038577176) (lf 153933305790472) (lf 153933305790472)) (lf 16577388711) (lf 6107619411) (lf 25233924200)) (node (node (lf 855771900802187406) (lf 1376363) (lf 855771900802187406) (lf 855771900802187406)) (lf 103915996946589) (lf 6107586587) (lf 3457297))) (node (node (node (lf 110510650499207) (lf 3539277) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342766245) (lf 126458199326806) (lf 11342766245) (lf 11342766245)) (lf 56630687883271) (lf 66527500755017)) (node (node (lf 117108525703317) (lf 3162491) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 14027432133) (lf 130857723298000)) (node (node (lf 120409073885339) (lf 123155772080156) (lf 120409073885339) (lf 120409073885339)) (lf 16711590057) (lf 1098997070630109380) (lf 8389615725)) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405471) (lf 68725718556701) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 123158187999296) (lf 123705863905425) (lf 123705863905425)) (lf 11806208975238779502624) (lf 123709555343520)) (node (node (lf 112711552868493) (lf 3211615) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 16643981419) (lf 1417261) (lf 1417261)) (lf 12101532530700077023300) (lf 15638012073)) (node (node (lf 47832447000599) (lf 98965710602256) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 16040714383) (lf 2023603)) (node (node (lf 86322065875085) (lf 15771877406) (lf 86322065875085) (lf 86322065875085)) (lf 16845856923) (lf 119311441764553) (lf 137455464202430))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 15302418532) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 130307497435301)) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 8560262142083443753096) (lf 16980484325)) (node (node (lf 118209782145171) (lf 10200834072) (lf 118209782145171) (lf 118209782145171)) (lf 9002857884217955877012) (lf 15101206733) (lf 16443416757)) (node (node (lf 52231030431767) (lf 16912449571) (lf 52231030431767) (lf 52231030431767)) (lf 106115557187765) (lf 136904298930329) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 136352864600136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 125907840311429) (lf 128108608643271)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 1794243) (lf 1958063)) (node (node (lf 14563877015) (lf 138548666662936) (lf 14563877015) (lf 14563877015)) (lf 12282405017) (lf 14295916691) (lf 16712016089)) (node (node (lf 18144022470681) (lf 100067638165556) (lf 18144022470681) (lf 18144022470681)) (lf 7084401006900703232156) (lf 53332555817045) (lf 3490067))) (node (node (node (lf 92918464454789) (lf 3293521) (lf 92918464454789) (lf 92918464454789)) (node (lf 15637749927) (lf 138552827412566) (lf 15637749927) (lf 15637749927)) (lf 113812943986823) (lf 136904835916005)) (node (node (lf 117108525670533) (lf 3309947) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 15906480269) (lf 130857454665904)) (node (node (lf 120409073868947) (lf 136349911810076) (lf 120409073868947) (lf 120409073868947)) (lf 16711688345) (lf 1098995421161226388) (lf 8389501021)) (node (node (lf 53330676293649) (lf 13087719478) (lf 53330676293649) (lf 53330676293649)) (lf 106115691307167) (lf 53332690001951) (lf 3359007)))) (node (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773784) (lf 15772155968) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953559201) (lf 106993846205060452603936802)) (node (node (lf 918828891648401540) (lf 3408225) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094009381) (lf 138555109113976) (lf 4094009381) (lf 4094009381)) (lf 12101532530700077006856) (lf 909419)) (node (node (lf 47830836371463) (lf 13087408144) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 53331750412305) (lf 1859795)) (node (node (lf 103914386137229) (lf 12080021539) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311931) (lf 136904298930391) (lf 8120967233))) (node (node (node (lf 1543577607) (lf 3326271) (lf 1543577607) (lf 1543577607)) (node (lf 125905424130181) (lf 1925187) (lf 125905424130181) (lf 125905424130181)) (lf 46734143692805) (lf 9003056068993060733092)) (node (node (lf 82209907356971112272592904) (lf 3506535) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288719399) (lf 647235) (lf 16980484269)) (node (node (lf 118209782145159) (lf 105563317338136) (lf 118209782145159) (lf 118209782145159)) (lf 1396149973036711958) (lf 123709085524113) (lf 16712130743)) (node (node (lf 88521357615255) (lf 1376323) (lf 88521357615255) (lf 88521357615255)) (lf 139100906021045) (lf 9150562459341049888920) (lf 3547567))) (node (node (node (lf 1122313) (lf 3539273) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 125358553464916) (lf 127004935774343) (lf 127004935774343)) (lf 8412670172895966150788) (lf 9076870068535266394310)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715618958) (lf 5436448837) (lf 16040714415)) (node (node (lf 17044376608787) (lf 98966515908636) (lf 17044376608787) (lf 17044376608787)) (lf 16711688375) (lf 1744981) (lf 13946297033705294348346)) (node (node (lf 35736342749209) (lf 109963242962996) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 53332555767885) (lf 3408153))) (node (node (node (lf 110512261111941) (lf 3473749) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637749925) (lf 15772418144) (lf 15637749925) (lf 15637749925)) (lf 127008023109831) (lf 15638257833)) (node (node (lf 7822230220957885309074) (lf 3441021) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460909) (lf 6376005711) (lf 811091)) (node (node (lf 981886983818403986) (lf 98966650126366) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116992775226982552) (lf 1540282755446358086) (lf 14020088513050138345532)) (node (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (lf 12819325111) (lf 12913148743045081579550) (lf 3178789)))) (node (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 13423370312) (lf 417827) (lf 417827)) (lf 565315) (lf 55531981545509)) (node (node (lf 87420906365063) (lf 3162467) (lf 87420906365063) (lf 87420906365063)) (lf 7315234829) (lf 119311039013061) (lf 1958123)) (node (node (lf 84023517546408279781031942) (lf 123154966773776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661834789) (lf 12396644407632502259728) (lf 16712114405)) (node (node (lf 846763051944411276) (lf 13422362659) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738221977629) (lf 123709622493385) (lf 211114286383168))) (node (node (node (lf 2617434119) (lf 3440961) (lf 2617434119) (lf 2617434119)) (node (lf 810742502202318980) (lf 16913031292) (lf 810742502202318980) (lf 810742502202318980)) (lf 97926681079912863791333380) (lf 57731273482311)) (node (node (lf 6493974569610265067656) (lf 3195245) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 7896026205551489900678) (lf 116558433779736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12819292339) (lf 1728595) (lf 16577781975)) (node (node (lf 105014032031895) (lf 14362673238) (lf 105014032031895) (lf 105014032031895)) (lf 139101174472885) (lf 8255152219) (lf 3227913))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 40133852274697) (lf 40133852274697)) (node (lf 819750800968704134) (lf 136353669906516) (lf 819750800968704134) (lf 819750800968704134)) (lf 56630687899719) (lf 9076870067985174806694)) (node (node (lf 117108257235091) (lf 3449251) (lf 117108257235091) (lf 117108257235091)) (lf 1369129474381430828) (lf 5167947789) (lf 16040927441)) (node (node (lf 87421711769747) (lf 13087506460) (lf 87421711769747) (lf 87421711769747)) (lf 12953493673) (lf 186922681647172) (lf 2056411)) (node (node (lf 18143888220177) (lf 125356405981236) (lf 18143888220177) (lf 18143888220177)) (lf 35738356146207) (lf 53332555702301) (lf 3195163))) (node (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 876591) (lf 15301697636) (lf 876591) (lf 876591)) (lf 8486430125394151096454) (lf 16712016101)) (node (node (lf 17044108140563) (lf 3211649) (lf 17044108140563) (lf 17044108140563)) (lf 11879653521) (lf 5302181903) (lf 2023669)) (node (node (lf 51131384569883) (lf 13087522846) (lf 51131384569883) (lf 51131384569883)) (lf 8254890043) (lf 12617996332616565440534) (lf 139105000128700)) (node (node (lf 106113677910161) (lf 15772074038) (lf 106113677910161) (lf 106113677910161)) (lf 12819292319) (lf 6510338081) (lf 3211559))))) (node (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 109964048269376) (lf 106113677893777) (lf 106113677893777)) (lf 4362592317) (lf 123709555343520)) (node (node (lf 86321394720901) (lf 3244381) (lf 86321394720901) (lf 86321394720901)) (node (lf 1532079) (lf 15772467302) (lf 1532079) (lf 1532079)) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 86871082516496) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 14027448463) (lf 2056439)) (node (node (lf 10478164998020239958028) (lf 125354929586206) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 12819325107) (lf 1108004270018969750) (lf 16779231422))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 15033172035) (lf 55528894275589) (lf 55528894275589)) (lf 1630403) (lf 13134550210374361710628)) (node (node (lf 783713206245908614) (lf 3457381) (lf 783713206245908614) (lf 783713206245908614)) (lf 11611185293) (lf 8560226109437932765320) (lf 68726792429613)) (node (node (lf 118207768879239) (lf 138548129792016) (lf 118207768879239) (lf 118207768879239)) (lf 169328817643556) (lf 14027448465) (lf 16980549813)) (node (node (lf 52231030448159) (lf 15435874339) (lf 52231030448159) (lf 52231030448159)) (lf 68723570810925) (lf 136903762026649) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 56628540137479) (lf 126457259802696) (lf 56628540137479) (lf 56628540137479)) (lf 117111478853765) (lf 13208337187768711561254)) (node (node (lf 7674638256168252833928) (lf 3244399) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 1695939) (lf 16040911055)) (node (node (lf 1261025489527685128) (lf 10201423896) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9076653868811560468630) (lf 5839151123) (lf 16712130777)) (node (node (lf 855771900802154638) (lf 1925288) (lf 855771900802154638) (lf 855771900802154638)) (lf 139100905971885) (lf 14698569883) (lf 3522833))) (node (node (node (lf 92919001325703) (lf 3178833) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653543) (lf 14362173526) (lf 11879653543) (lf 11879653543)) (lf 98531217785703672605851654) (lf 66527500738633)) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783057) (lf 15906513101) (lf 130857723297968)) (node (node (lf 102815008776339) (lf 125354795368476) (lf 102815008776339) (lf 102815008776339)) (lf 16711590041) (lf 972894631594852500) (lf 8389615709)) (node (node (lf 35736342700049) (lf 138550545711156) (lf 35736342700049) (lf 35736342700049)) (lf 12953575611) (lf 105181121531399715726917660) (lf 3440925)))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 125357211287616) (lf 123708011454617) (lf 123708011454617)) (lf 12953575613) (lf 123709555343520)) (node (node (lf 112710479093893) (lf 3277151) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703013) (lf 16644923512) (lf 3288703013) (lf 3288703013)) (lf 12101424440460528091144) (lf 136904835670185)) (node (node (lf 30238650327059) (lf 100065222246416) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 1071971074416623758) (lf 2056419)) (node (node (lf 103914386186389) (lf 136350046027806) (lf 103914386186389) (lf 103914386186389)) (lf 9224227824150620029082) (lf 136903762043093) (lf 8389599329))) (node (node (node (lf 13221666949) (lf 3326269) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552453) (lf 15435874371) (lf 95119098552453) (lf 95119098552453)) (lf 46734412161093) (lf 9003074085041039229124)) (node (node (lf 9346855575561) (lf 3408231) (lf 9346855575561) (lf 9346855575561)) (lf 15906218125) (lf 647245) (lf 15906676941)) (node (node (lf 100615985488007) (lf 11275534360) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 123709085556881) (lf 2040055)) (node (node (lf 52231030431759) (lf 12080971828) (lf 52231030431759) (lf 52231030431759)) (lf 106115557187741) (lf 136903761928345) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3408201) (lf 11208417415) (lf 11208417415)) (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (lf 125908377182341) (lf 131407277777095)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 12819226767) (lf 1925339) (lf 16040714415)) (node (node (lf 10805780629) (lf 86871887822876) (lf 10805780629) (lf 10805780629)) (lf 16711606453) (lf 14698602707) (lf 1121531563521933528)) (node (node (lf 35736342749213) (lf 105565196386356) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401697948) (lf 68725987057755) (lf 3522835))) (node (node (node (lf 110510650499205) (lf 3375445) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653541) (lf 125359358771296) (lf 11879653541) (lf 11879653541)) (lf 127008023060679) (lf 128108608659625)) (node (node (lf 117110136348821) (lf 3342715) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 1062963875027648652) (lf 129757943038128)) (node (node (lf 837756402579759250) (lf 138548935098396) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711491737) (lf 1098997070629994644) (lf 8389500989)) (node (node (lf 87046201075363972919820304) (lf 109963377180726) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953575599) (lf 52232909938719) (lf 3490079)))) (node (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624773776) (lf 136352327729216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953460897) (lf 15504023779)) (node (node (lf 918828892453707908) (lf 3490145) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020201997) (lf 114912455614661) (lf 876643)) (node (node (lf 47832447049751) (lf 109960827043856) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 53331750363153) (lf 1859763)) (node (node (lf 720662262378037388) (lf 12214255651) (lf 720662262378037388) (lf 720662262378037388)) (lf 33539064504349) (lf 123709622509721) (lf 211114555015264))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 16643981379) (lf 99517413499013) (lf 99517413499013)) (lf 55530236715013) (lf 9003074083391570215076)) (node (node (lf 82209907429028706310520840) (lf 3539303) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449485359) (lf 745551) (lf 15906480301)) (node (node (lf 6715326495144419672198) (lf 10201096216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146124410372118) (lf 14027399313) (lf 2023655)) (node (node (lf 88521357615247) (lf 1597608) (lf 88521357615247) (lf 88521357615247)) (lf 139100906021021) (lf 9150593986187708924056) (lf 3383707))) (node (node (node (lf 40133852209159) (lf 3162443) (lf 40133852209159) (lf 40133852209159)) (node (lf 127005875364007) (lf 126458065109076) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 9076870068535266394278)) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 5436448781) (lf 16040960233)) (node (node (lf 32437673631771) (lf 100066027552796) (lf 32437673631771) (lf 32437673631771)) (lf 12282306713) (lf 51132995625029) (lf 2072827)) (node (node (lf 53328528793625) (lf 116560312827956) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 68725987057749) (lf 3473689))) (node (node (node (lf 110511187435657) (lf 3490133) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653513) (lf 136354475212896) (lf 11879653513) (lf 11879653513)) (lf 118211393151111) (lf 136904835915977)) (node (node (lf 7822230218758660702340) (lf 3539325) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686289) (lf 7449747535) (lf 811059)) (node (node (lf 981886983952621714) (lf 100066161770526) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116998272785121432) (lf 1540282755446358038) (lf 139105067180221)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (lf 12819325087) (lf 1843297) (lf 3309861)))) (node (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 811043) (lf 14227767363) (lf 811043) (lf 811043)) (lf 581699) (lf 57731139018789)) (node (node (lf 96216999387271) (lf 3309923) (lf 96216999387271) (lf 96216999387271)) (lf 11879686309) (lf 114912455598217) (lf 1925347)) (node (node (lf 87421443301523) (lf 126453501706256) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125476) (lf 123709085573321) (lf 16712114389)) (node (node (lf 846764701413179532) (lf 14227767331) (lf 846764701413179532) (lf 846764701413179532)) (lf 68723839311925) (lf 136904298930389) (lf 3162371))) (node (node (node (lf 4764917767) (lf 3506497) (lf 4764917767) (lf 4764917767)) (node (lf 1026915284316102788) (lf 116561655005256) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 117111747322053) (lf 57731273252903)) (node (node (lf 7674566190327676371080) (lf 3244397) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243471) (lf 1695949) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 12819292327) (lf 5839167571) (lf 16577781943)) (node (node (lf 105014031999119) (lf 15033761888) (lf 105014031999119) (lf 105014031999119)) (lf 106115557073053) (lf 6241869851) (lf 3326217))) (node (node (node (lf 9740205138888510980100) (lf 3293515) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583082487942) (lf 138552693194836) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 47833655336967) (lf 1908841)) (node (node (lf 99516339626131) (lf 3473785) (lf 99516339626131) (lf 99516339626131)) (lf 1369121227842879504) (lf 7315628109) (lf 16040730801)) (node (node (lf 102815008792731) (lf 109961632350236) (lf 102815008792731) (lf 102815008792731)) (lf 12953493657) (lf 1531274456545771588) (lf 2056379)) (node (node (lf 35736342732825) (lf 126455917625396) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148511) (lf 68725987057693) (lf 3244315))) (node (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994736881380318609442) (lf 15772450916) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 8486466154191170060422) (lf 15638241481)) (node (node (lf 30238247673875) (lf 3244417) (lf 30238247673875) (lf 30238247673875)) (lf 12953460881) (lf 7449862223) (lf 2056437)) (node (node (lf 51131384602653) (lf 109961766567966) (lf 51131384602653) (lf 51131384602653)) (lf 4228341787) (lf 1108004270019068102) (lf 139105000063164)) (node (node (lf 123705863954577) (lf 136351656640566) (lf 123705863954577) (lf 123705863954577)) (lf 12819226783) (lf 6510321697) (lf 3309863))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15d23aac6990ea9 0x15da54bc4630bd6 0xfbc1454a998a7e 0x23cc4524a9b87ce) (w 0x1edc43d857a953b 0x2a860a38a9f8fa6 0x1dfe3c086ff0efd 0xc823c0c5ed0af5)) (q (w 0x1ce42bf4aa38606 0x2a9e47c887a954b 0x23e44114aa9909a 0xcd4556c7d31557) (w 0x2ac61818143155f 0xd1a559c8f311e1 0xa2c1fd8785059a 0x2ad63bf83b70796))) (q (q (w 0x18ce31987010c71 0x1e7c3d087f50455 0xb4c0544639800a 0x2ae60868142956f) (w 0x134404b80a10181 0x1c2c38887828143 0x1ab401784528183 0x1d643bc85650ad2)) (q (w 0x5ba55dc54b0e4a 0x5da0c4c189019e 0x2af60cb819f0706 0x15dc55fcaa70fa5) (w 0x2b0e37c85769583 0x159e2b787030acd 0x1c943bc87110ad1 0x2b1618183348adf)))) (q (q (q (w 0x1d5c3bc4ac7822e 0x156a565c7251593 0x1ce42c14acd8a7e 0x15e2568c125159f) (w 0x2b5629f8ad3822e 0x16062c0870b0b0d 0x111c2b54ad788d2 0xe741904ad981e2)) (q (w 0x1e0256ec6f915b7 0xcfc1304781820e 0xdbc4d94adf8592 0x1c6c5644ae1942e) (w 0x279c35689dc95c7 0x297c3568a5495cb 0x1c843938a9495cf 0x2bae383877895d3))) (q (q (w 0x29e450c82011321 0xd8c1af89b295db 0xf941f6828a95df 0x2bc6309864287cb) (w 0x285c50385a31411 0x169c2d78a3e95e7 0x29342d28a5c95eb 0x168c49e4af595ea)) (q (w 0x2bd657a894b1276 0x2bde2d785ad1485 0x2bdc53b85ab1499 0x24ec2d4894095ef) (w 0x1f9257bcaf71296 0x16944eb47e591e6 0x1d5c3be4af993aa 0x2bf6074856895f7))))) (q (q (q (q (w 0x279457fc36f135d 0x21ec47c886e9603 0x263c1008a1690f7 0x23743f34b0394ee) (w 0x23cc41d4b059036 0x2c261b68ae0960f 0x272c4e086ad1595 0xda44e44b0b9376)) (q (w 0x2b865708b09161b 0x2c2610781f91309 0x26fa587c5330c09 0x2bea588c9bb0b42) (w 0x2c561de8b138e4e 0x15d458bc87b0ab9 0x1edc46786fa9633 0x2c6e38d874e919f))) (q (q (w 0x182258ec71f0e9d 0xd9c4e44b1f8402 0xf1c3be4b2186c6 0xffc1454b238eae) (w 0x290c2d28a52964b 0x16ac2d08a3e964f 0x237440d4b27964e 0x290c2cd8a609037)) (q (w 0x165c2d58a409653 0xfc43c34b299652 0x22cc466887e9657 0x2cbe5558816965b) (w 0x1b143c24b318666 0x2cce39f875707d6 0x2cd64bb89891322 0x21c259bc65f0c89)))) (q (q (q (w 0x1a1c5074b3991e6 0x18ba59dc9b3140e 0x16945044b3d8d5a 0x1a1c3174b3f940e) (w 0x26cc1ab89e89683 0xd4c1b489b09687 0x24d25a3cb43168b 0x24cc4978b4986a2)) (q (w 0x2c141924b4b968e 0x226444b4b05830e 0x10345838818912f 0x1ec440c8322969b) (w 0x2d462378584969f 0x24bc49a836b1295 0x23744394b5395c2 0x157c5aac7e710e7))) (q (q (w 0xd7449a4b57830e 0x15925accaef125e 0x2c845804b5b887e 0x2d7e3ab877a96bb) (w 0x161e39c84710b0d 0x29ba57ec72d15f9 0x23a43ee4b618cc2 0x20f440d83268fbb)) (q (w 0x16fc3004b63881a 0xbb414545c38b86 0x25641b4895285db 0x2d9e1b4897296cb) (w 0xaee15f82bb0665 0x70215fc43f0acd 0x14cc307443f83e2 0x257c2d5896496d3)))))) (q (q (q (q (q (w 0x2db6181832296d7 0x2dbe390871b13cd 0x1fa25b8c6ad0efd 0x1c9452e47b38f66) (w 0xda44d747e98e36 0x275a577caef139e 0x217a5b9c7270e4a 0x9fc25e88091122)) (q (w 0x1a74366828a96eb 0x1b9c1d883c116ef 0x11c40094b798ef6 0x1c9c1de877c96f7) (w 0x2dfe1c8877c96fb 0x202e13f87af1015 0x1612598cb3116d9 0x23cc46c4b818e06))) (q (q (w 0xc0c5984b839032 0x2e161f881c69663 0x2e1e1e487270ef9 0x27325c4c7250ad1) (w 0x26c25c5c9af06ae 0x2e2e5c58363069a 0x2e364a9835712ad 0x2e3e25484e50955)) (q (w 0x4a5c8c8f31031 0xdbc4ff4a399472 0x1acc3bf4b9386ae 0x2e5e44c881e972b) (w 0x15741918b9990ee 0x233443a4b9b8606 0x189c2ae8b9d914e 0x2e861fa828a973f)))) (q (q (q (w 0x21da5d1c72f1635 0x83c4e748779132 0x109c5bd4ba593b6 0x29841078a0a96f7) (w 0x8141018a0c974f 0x8140f889848407 0x2eae351877e9753 0x236246dc8dd11b5)) (q (w 0x18225d6c55d1672 0x23e44564baf83f6 0x2ece3ac85ca9763 0x9fa5dac6f90ab9) (w 0x1c9457d48099012 0x2ee60fd860c976f 0x1de25ddc4e90dc9 0x172a55acab50e0a))) (q (q (w 0x190a0b1c55302c6 0x1bba2a9c7b7115a 0x2e12456c6b505e2 0x1bfc3c34b858402) (w 0xcd43d88824977b 0x2efe5b683031032 0x23d24bec97d0025 0xdbc4de4bc19036)) (q (w 0x24f41b389d69787 0x23c658388f0978b 0x1c62583c4450c69 0xd644974bc78ec2) (w 0x1be41904bc99266 0x2f362d1874e9797 0x1e0a5e7c1db1255 0x23543d24bd18eae))))) (q (q (q (q (w 0x2f56002880517a7 0xf1e1da83c70515 0x12f40028bd310b5 0x2f5e46a885a97a7) (w 0x2f6643888f3109d 0xcca5edc1610b95 0xf2c1454bdd8606 0x1ebc3d64bdf876e)) (q (w 0x156437a86228f5b 0x1ebe3d88871114a 0x1c62452c2a50515 0x22644404be18626) (w 0x1c625f2c82717c7 0x17642ad4be78eb2 0x2fae37f878297d3 0x2fb65078433140d))) (q (q (w 0x10625f7c36b1379 0x1adc2684bf18722 0x109c37686e70a06 0x974145826717e7) (w 0x1a843ae875f0592 0x14c39887830f16 0x1e2a328c6530ca2 0xa8c3724bf5867e)) (q (w 0x2fd432842a38dda 0x1d3a328c6530e62 0x15ea329c71f0b1e 0xa8c35f4bf597ca) (w 0x1d7c1454bf78dca 0x2fee5f2833697f3 0x1f6a429c89910a5 0x2ff60a487db8f6a)))) (q (q (q (w 0x23d25ffc4330ab1 0x1e94002487390e6 0x1c7431747a58f4e 0x23d63ea81488f4f) (w 0x30064b3843312bd 0x300e19186f90ab5 0x301616482c50831 0x1afa603c5110dc9)) (q (w 0x302637386ed09ce 0x2f1a605c15f0385 0x10cc4ee4bc78a9e 0x10cc4f74c0d93aa) (w 0x1ed44144c0f93ee 0x3046128828a9053 0x2082609c15f0335 0x2f5413f47b58f6a))) (q (q (w 0x2f561b589ae9043 0x30563af83170e31 0x12f2402c80504fd 0xeb4145485b90b6) (w 0xf141d9828a875b 0x305e50a89590767 0x1e0a60cc75d17b5 0x23cc3ea4c1b8eba)) (q (w 0x2a7442748199032 0x21464668850983b 0x35418c4c1f8fae 0xc6604482b081ab) (w 0x242a610cc1f0291 0x1aec3184c2380ba 0x7ac0f08958984b 0x30a659c87d4984f))))))) (q (q (q (q (q (q (w 0x1e7e3d0879f0009 0x1ec63d888710ab5 0x15e2438caa7102d 0x434615cab9157e) (w 0x2fec2bc4c2d8a7e 0x30be1f5878497f7 0x50a5fcc6a117f1 0x30ce2ad8c319852)) (q (w 0xc8a61acc290ab5 0x26ca61bc219043a 0x1ee402f4c3984a6 0x30f61ed83389877) (w 0x12f442b87a11875 0x30ee3ab87848f43 0x25da61fc3d30671 0x7d46024c41820e))) (q (q (w 0x16c0a44c058786 0x3116216848e9887 0x15e2623c44f0c69 0x208c19b4c498df2) (w 0x22406147b78f6e 0x1f645cb83209047 0x307e60f8146972f 0x1e32625c44f0acd)) (q (w 0x30e44f44c4d87ee 0x313e2a485829873 0x2562626c75f1899 0x2f942bc4c518752) (w 0xeb219dc33b18a7 0xa0c1e843ad8772 0x169c58e43cf879e 0x31562d489be87a3)))) (q (q (q (w 0x181a62bcb2f0641 0x77c61646078a06 0x316e2a4856a98b3 0x1b9a62ec6f70c49) (w 0x190a62fc6ed09ce 0x2b32630c5790dea 0x17942ad4c638bca 0x319e369828a98cb)) (q (w 0x1252634c84f0929 0x153c2bf4bd997b2 0x4b42a8858498d7 0xfac3c34c6d8e82) (w 0x156a638c74118df 0xeb2639ca9910f6 0xa2a63ac3bd1526 0x5021d7c3af077e))) (q (q (w 0x1bd43234c35986a 0x2aa6554849098ef 0x191263cc6170cad 0x21ec2bc4c7b8486) (w 0x14fc22e8c7d959a 0x226445a864698ff 0x15e419d88810dee 0x22d6294860e9103)) (q (w 0x22a2439c8730ee9 0x2e743114c819132 0x22ce46688b2973b 0x28fa641c5230c19) (w 0x1b043c14c858d12 0x157e5cc855e990f 0x1962453c8cd114d 0x15e2644c24308ae))))) (q (q (q (q (w 0x2a9c46b4c7798ee 0xe3a646c57b1917 0x162c6274c8f82be 0x324e356877a9923) (w 0x1bb264ac70f0f09 0x1264bc67f0a66 0x1cdc32b47ad8f5a 0x1bfc37e8c2e9933)) (q (w 0x327622e86489937 0x31264fc0a3038d 0xfec5d04ca1813a 0x328e29186ec9743) (w 0x2102652c6130c89 0x14e406348419086 0x32a63098646994f 0x2fe43c24cab88ba))) (q (q (w 0x320664087d8995b 0x4ee09e800d0275 0xa2a09ec8dd1161 0x1952458c3c10762) (w 0x14fc63948dd8c2e 0x1fc642187f098e7 0x2fe2657c62b0ef1 0x32c63c587870d9a)) (q (w 0x32ce19a83d30f0d 0x10f425e8bd7108d 0x2c965928cb0908f 0x2f5e39b86c5189a) (w 0x32d64c881171401 0x18de3bc870f0c6d 0x2fe414583f70f0d 0x1e24383878a996f)))) (q (q (q (w 0x293c2198a828f13 0x2ade2868ab68f17 0x11f2240c4270901 0x10ac30c447d884e) (w 0x11ee213847a8c33 0x114222ac42508a9 0x10942294451884a 0x2b5e2c98ad688a7)) (q (w 0x1afa23fc42708fd 0x1ccc32946bf8d36 0x3561c580d48ca7 0x1aa21c5c6930d55) (w 0x86c12646a98d26 0x92610d8248849b 0x10f2125c21b0495 0x107c233443d883a))) (q (q (w 0x8a610c822888cf 0x1852355c6950d85 0x86411546158d2e 0x1b0e3938b228457) (w 0x161a591c5930b0d 0x1ca458345878262 0x30963918c24960f 0x32aa623c729188d)) (q (w 0x45c61e4cab8cc6 0x18de39186369973 0x2aea142c28517e5 0x1d5c55a4abb899a) (w 0x28600780a0956b 0x1231cc2190c71 0x1e8c00247ab8f56 0x163d480048f47)))))) (q (q (q (q (q (w 0x32a3d4c7c90195 0x1f3406547c98f96 0x32e3e780ca8f97 0x9fa3e6c80104fd) (w 0x201c13f47cf9006 0x200640682c284ff 0x12f2161c80f0585 0x216425e480390ae)) (q (w 0x203642e84bc900f 0x12f2407c85f0979 0x218c27144bd90c2 0x138e43284e290af) (w 0x185242cc8a10c29 0x227430a485d913e 0x217e46886fa8c2b 0x1d5237dc8d30df5))) (q (q (w 0x23bc3aa486191d6 0x2196476875490c7 0x1fb23aac8e50ea9 0x23e43d447ed91f2) (w 0x1f2647987c88f53 0x1f1242fc8f310bd 0x233442b47c5919a 0x1f6644c87d890af)) (q (w 0x1f2a3f7c8990fdd 0x210c3f547cb9132 0x1f1e42187c68fd7 0xb0a065c8430195) (w 0x239c41842c39086 0x1fee47387fa9063 0x1f32421c8e71185 0x239c40147cd91ce)))) (q (q (q (w 0x185647386149007 0x22f23aac8e70ea9 0x23a43d1489991d2 0x1f3e47487ce8f47) (w 0x1ef2403c8e9100d 0x232442447bd91aa 0x21ae464886a9093 0x9fa002c8c90009)) (q (w 0x2324406427f9192 0x212e448884a901b 0x1eaa436c89110d9 0x224440747ab9122) (w 0x20d641b8834901f 0x1f8a3fcc8370ff1 0x20dc3df47e3906e 0x20be41b882e8f7f))) (q (q (w 0x4a3f9c8370fe5 0x10a400944c7898e 0x109621280128853 0x4a41bc99b0025) (w 0x109c009441b8836 0x10ae2158012884f 0x4a260c4c10025 0x26dc00944cd899a)) (q (w 0x227651680129123 0x4a44fca1d0025 0x281400948a19442 0x230e51e8012917b) (w 0x4a464ca250025 0x28c400948cd93da 0x234e49c801291a3 0x4a46aca290025))))) (q (q (q (q (w 0x245400948e593a6 0x4e4ae801291cf 0x1342008c01109a1 0x3c268400b8016) (w 0x134610f8858801f 0x185242cc21f10b9 0x130c55d4615843e 0x217639d8ab48987)) (q (w 0x10a2050c0070141 0x15a42b3854d088e 0xe7c4b748e98e4a 0xc1441048eb873a) (w 0x11142564821860e 0x23be29988ed8cfe 0x2c00780111471 0x112425648f3951e))) (q (q (w 0xcd247cc67f0a66 0x196248ac3db022e 0xcd249cc2530e7e 0x14b4372495d9052) (w 0xab43be499b8d5e 0x274e5c18320936f 0x12aa4f6cbad0e89 0x277a502c5330d1a)) (q (w 0x1b9a50ec9d508ba 0x1002510c6750d8a 0x1d5c5e8878705a2 0x17c42f7880e944b) (w 0x261c333897e9453 0x27dc33389ee945b 0x29543338a3e9463 0x2ad62918604947b)))) (q (q (q (w 0x2aee4ea866713b9 0x2eb65418667149d 0x1ea618381550f51 0x2b1a5f9c42d0c45) (w 0xf6c65dc30318ae 0x1ac41288bf8997b 0x1b1451087850cae 0x32fe34086170e6e)) (q (w 0x330636282530cad 0x330e39d86810c2e 0x33162a1854117a5 0x1582610cc210929) (w 0x33260a48cc79852 0x2e4459c8bb50641 0x33363ab87869997 0xbce17982e70515))) (q (q (w 0x1612667c0ff0f49 0xc3c6474cd18e22 0x33562a78bda99a7 0x4ac06c4cd78eb2) (w 0x37c0ae83110aa2 0x2a3c179892499b3 0x47400287d099b7 0x33761858334823b)) (q (w 0x1ce46664cdf81fe 0x188c3518b5e99c3 0x338e20e84231456 0x25da672c61d10bd) (w 0x50a673c3eb07e2 0x1be419a4ce981fa 0x2ce4555855b19d7 0x4140a187d50fa6)))))))) (q (q (q (q (q (q (q (w 0x33be3ad877c99db 0x3382678c09d038d 0x3c420d4cf387e2 0x11a45524cf581c6) (w 0x3c00888bc99ef 0x1bc0634cf98016 0x194650406f810e 0x33ee1f884189943)) (q (w 0x333a67ec0890179 0x41419a4ccf8212 0x1fc63f881b299ff 0xde41f1827f1065) (w 0x34061e984189067 0x1be0378ca11471 0x156256cc72d15b1 0x2d7a650c421083a))) (q (q (w 0x7d467d4d038d6a 0x200c45d838a9a0b 0x11bc2bf4d078d26 0x16342c14d098e7a) (w 0xff46664d0b8a92 0x343e3628bd09a1b 0x344609a812d1185 0x191a689c1fd19f5)) (q (w 0xad46524d15807e 0x229c46f42b5856e 0x158421c8cc4856f 0x190a68bcca10ab6) (w 0xf468a4d1989fe 0x346e3ed88e29a2b 0x1e1a68ec745028e 0x1d5c1fe8d1f8e72)))) (q (q (q (w 0x348e36286ec9a43 0x1df2692c6130c45 0x188a693c32d0e26 0x1c9c6934d2989be) (w 0x34ae36287889a4f 0x1952696c72d14bd 0x34be362867308de 0x1de2698c6131a29)) (q (w 0xc42124d338d46 0x34de28b84949a6b 0x2c008800f1139 0x34b63938d2c9a73) (w 0x34ee39c86c50cb5 0x286267cca1519f1 0x264269ec7950f1e 0x1a5c3114d3f9656))) (q (q (w 0x41419b46938d26 0x350e3658bd09a83 0x1d14459c8b311bd 0x3516121834691bf) (w 0x10626a3c011084d 0x7d46a4ccb105ea 0x14442554d4b87e2 0x2fce5f9856c9a9b)) (q (w 0x353e36482570cad 0x44005800f1191 0x7cc0374d5194d2 0x162438a865480df) (w 0x354e339846f0d8a 0x355623885491549 0x1d5c3618ba10f0d 0x35662a485889aaf))))) (q (q (q (q (w 0x12526adca9b1961 0x51c28b87d710a2 0xba454d8cac9abb 0x10dc2484d5f85ea) (w 0x358e3ac88f29ac3 0x359617f81fd0831 0x357c33986c518bd 0x15246844d678d8a)) (q (w 0xb341454d098b1a 0x1c3c3ad86590caa 0x35a63bf877d0d6a 0x12aa6b5cced131d) (w 0x23ca6b6c67308de 0x1dea6b7c5210a56 0xb4465b4d718eb6 0x35ce3618ce117a2))) (q (q (w 0x1dea6bac6c90cb5 0x35de14583c70d6a 0x34d26bcc5510b11 0x2c2294d35801e) (w 0x35f638786569af7 0x35fe33886c50f06 0x36063c1870f0ca9 0x19c46bf86c50ca2)) (q (w 0x360e1ff8cb09aff 0xce26c2c3c50766 0x414556c147155a 0x15242c785689b0f) (w 0x361e1ed8d869b13 0x362e17a82e90515 0x363634e86a10f05 0x16226c7c6c31535)))) (q (q (q (w 0x364e07d8d9188ae 0x188a6cac5d71401 0x11c46a34d97953a 0x38c2134d4788d2) (w 0x110e22184ac9b33 0x2e3e5c784550951 0x196432a82cd04b9 0x186634f86189b37)) (q (w 0x367625580270945 0x15aa6cfc4550945 0x4d42c04da181c6 0x15442144da388e2) (w 0x369e3658bf69b4b 0x2b2a6d4c6cd0f09 0x1fac0c14dab8d66 0x1b341ff87849b5b))) (q (q (w 0x36c604e80bc9b5f 0x15a26d9c72f0e9d 0x260a6dac77d0656 0x17469b4db7820a) (w 0x346622d8d189a6f 0x10c621886a50c45 0x36e608283db0669 0x9ea6ddc4e908a5)) (q (w 0x9141994dbd84c2 0x91c19b4dbf87b2 0x20143d58ccf1b83 0x13cc3214dc39012) (w 0x231435544f789ee 0x10742468a1a918b 0x1b143744dc5883e 0x11bc1298d3a9b8f)))))) (q (q (q (q (q (w 0xa641144d3b8d1a 0x1b1433986549b93 0x34be39c8d2e9b97 0x30f2660c6751981) (w 0x10ec2b04c3d820a 0x195432886569b9b 0x142423e46518e5e 0x34c0bb464f8c9e)) (q (w 0x143e8811a9b9f 0x3140108096800b 0x147c30640218186 0x30e3978b2a812f) (w 0x70c0e082cf0151 0x46e39d8c3a8153 0x1de23e8c7911395 0x1bc43ba4dd18d5a))) (q (q (w 0x1cdc3628d5e9ba7 0x165c09285829bab 0x376635786ee9baf 0x446edc00b1121) (w 0x377e3c789ca9bbb 0x10a26f0c1290b05 0x1e3c4e4406980d2 0x26e433289c29bc7)) (q (w 0x1e7c422843c9bcb 0x1ac411c86309bcf 0x37ae30b86309bd3 0x22426f6c7931395) (w 0x10cc2b040df81be 0x37c61e18afa9bdf 0x1592683c2991a0d 0x15242b24df3885a)))) (q (q (q (w 0x37de3978ccc9beb 0x272a6fcc433173d 0x11142b24dfb962a 0x2ec46304dfd8b3a) (w 0x14cc3774c61954e 0x2e765ce855c9bff 0x2da206fc0eb01bd 0x17042ad4e018b26)) (q (w 0x8741994e038b76 0x4342bc43338436 0x381e02e89129c0b 0x107c2888539091e) (w 0x381c0a3448f883a 0x382655588d69c0f 0x50a705c36f1369 0x3836190881f0fb2))) (q (q (w 0x256c1ce8e0f83be 0xc0c49b813702c2 0x171c2c180fb13d6 0x28ea708ce0b0e66) (w 0x2a8c1c8839f0efa 0x287c2ae88790f6a 0x1074210858f0e96 0x160c0698e109c27)) (q (w 0x171c2e489eb1c26 0xbc2b44e118e66 0x385638f8e138aca 0x385e501836b1369) (w 0xd944da4e119c22 0x38467088e1993a2 0x176470dccc70285 0x83c3044e1d83c2))))) (q (q (q (q (w 0x38863ed81429c3f 0x50a650c5d71941 0xc0c6594e2383d6 0x220c414810d0b92) (w 0x386420f84211c0a 0x72c3044cb39446 0x38962d486089c33 0x1582713c5a9161d)) (q (w 0x1a2c4da4e298bb2 0x32cc70589369c57 0x3812659c9eb1c22 0x32ca708c421083e) (w 0x2e641904cb38e5e 0x1e22717cbe91c5b 0x38ce1f78e318d9a 0x38d63c482d3038d))) (q (q (w 0x26d271bc6b51ab5 0x168457e4e3986d2 0x25ec0e68cec9c77 0x1ce43c383d307e2) (w 0xd744da4e3d8bca 0x39063b483209c7f 0x220c43e87b510be 0x108c210841f1c0a)) (q (w 0x34c09b4e438606 0x182456782011c8b 0x1d12723c5c70b16 0x288a724caa711ae) (w 0x38fc4e88e471c86 0x390e4f58e39126e 0x1ed446787691545 0x287c2ae887910de)))) (q (q (q (w 0x108c20e84211c86 0x27ac71f89d10606 0x14cc2c986049c87 0x28ac3338a1b1c8f) (w 0xe44511877d0e46 0x23645518e110e8a 0x21bc59c87b5154e 0x1074210855d10f2)) (q (w 0x33c01780f29c97 0x39362e385690aca 0x162c727ce051445 0xc8440b8aa71c9a) (w 0x1c943be83910786 0x390c51d8e4b143e 0xc0c2e48421083e 0x38e449b8e3f13a2))) (q (q (w 0x390e6598a3713d6 0x393607684470acd 0x1df43bf86fd1c6d 0x1e3c7198a3b1162) (w 0x172451a8e43144e 0x256a71bccb3146e 0x3b41818321073a 0x33c67a841b13a2)) (q (w 0x28ac333862299eb 0x108c20e86a30d5a 0x1d1415b86229c87 0x1cdc51786611ca3) (w 0x108c20e86cd0f06 0x1ab41458e539456 0x1de41c182ad0d46 0x39562e48a350efa))))))) (q (q (q (q (q (q (w 0x14e43054e579476 0x3ec2cb85829cb3 0xf6c48a83351446 0x397659c855c9cb7) (w 0x10844bd8e5b104a 0xc0c50185c7083a 0x27ac2e48e4b126e 0x16ac3338a1a9cb7)) (q (w 0x396c0fd860913da 0x392c49b841d0842 0x286a72dc9eb0b92 0x39863028e5f8a66) (w 0x287c5158e5b13a1 0x1bf439287230e4e 0x28ec3ca8a271cae 0x38dc5018cb3146e))) (q (q (w 0x398e3c88a369caf 0x2b4a732c3631369 0x395a569c421083e 0x28dc71b8a030f22) (w 0x8ec1964cb39966 0x28d47188d769c6f 0x11ac32a4e578eae 0x1e0a235c7370da2)) (q (w 0x280a733c7370d8a 0x1fc44414e698f2a 0x15242c88ad08fe3 0x39ae3ca8a2695a3) (w 0x1e4451d4e6d9406 0x2c0478abc9cdf 0x181c51a841b02e2 0x165c567857f01a6)))) (q (q (q (w 0x2b3a047c7391bae 0x23c102817101a6 0x23e39c85971bae 0x182410281fb02e1) (w 0x165c04785510c0f 0x23c0678606811f 0x1fc42be408f8b2e 0x28ea2bec421083e)) (q (w 0x2b1c3c889d11626 0x28ea3f8c3db1052 0x220c2bc4abd9cc6 0x25ec1c181170fe2) (w 0x107c10281fb02e6 0x23e0478a230842 0x2a3f8c5ab0c11 0x28d4305852d0a46))) (q (q (w 0x39b4501808f1baf 0x42731ccb313d6 0x28d4305852d0a46 0x39b40478e630836) (w 0x23e4f58cb31406 0x288431882630cad 0x1c8c30b87370d8a 0x199451589b5145e)) (q (w 0x390c3a2865f0cce 0x1e22731c8a711b2 0x2c20d4e6d8d96 0x39ce2918e718022) (w 0x2d7a73ac78f1475 0xaa411e4e778d5a 0x23e71c808e9cf3 0x256a73dc3c30efd))))) (q (q (q (q (w 0x1cf45a84e7d82ba 0x39ce2968e7296a3 0x381273fc62d0ad9 0x11142b54e819c92) (w 0x3a161c487869d07 0x80467d82fb06e9 0x3a1e3a1878f144e 0x198450d8d09145d)) (q (w 0x199c7404e898cce 0x16742c58a1b1446 0x289c10586091d17 0x3a36210841f0f1e) (w 0x37c2721ce431435 0x3a3451d8e8f8e4a 0x107c7454e8d9456 0xe446714e8b8842))) (q (q (w 0x23643da8a9d0642 0x30ea671c74511c6 0x288436286b51536 0x28bc4da8dd50e6e) (w 0xc0c51a8ce30cc2 0x393a671c7251456 0x229c3b286231d12 0x205c40e8aa7119e)) (q (w 0x338c51d83a90642 0x108420f8e8d12b6 0x23c49b8423083a 0x38fc4e889eb0606) (w 0x36746cf4ce39456 0x37fc29985930d66 0x1cf407d8d529b3f 0x354c70e83aa9aa7)))) (q (q (q (w 0x367c51387551056 0x286c51782fb08de 0x197c33386611476 0xdf43b48a23136a) (w 0x2a8c70887450446 0x2a9c46788d916da 0x21e44378b390f6a 0x28ac6718a1f0aba)) (q (w 0x12e4211841d0842 0xc0c201808f126e 0x1d5671f89d113d6 0xf0c4588daf02e5) (w 0x1d5c39c8e770706 0x28d43c78a3b0e46 0x338e1e0877a9057 0x11f26cfc7230eae))) (q (q (w 0x82c06b85891c02 0x1b140b981771b9e 0x1e1c3c183f10d96 0xf4c19a4dcf8e72) (w 0x82c4bd8419020a 0x3a1c0b94e4f9a0a 0x274418189371c9e 0xe441904e4f93d6)) (q (w 0x209440b8e4f1cef 0x373c3a8885f119e 0xbd43588d9f1476 0x28d439c8d5b0506) (w 0xc0c04784230842 0x289c71f89d113d6 0x20ae65987551056 0x2a8a6cfc6bb1b3d)))))) (q (q (q (q (q (w 0x28ec6e7c72316fe 0x1ed442f87511c82 0x288c702888310fa 0x108c210841f1056) (w 0x27ac181808f126e 0x1d563aa8e3f13a2 0x397a415c3830ef9 0x39bc501448f891e)) (q (w 0x1d5c5c34e418eaa 0x397e1c18afa9c9f 0xffc72b417382e6 0x1d5c0b981671aee) (w 0x220a0b3c727146a 0x1994517417392ba 0x32cc727816692bb 0x39f44bd41679c82))) (q (q (w 0x395e0828ab09aef 0x25ec73ec3db03aa 0x162c5c44e8782ba 0x15745118a1f1d13) (w 0x207c55388771c0a 0x256c1ce8321102e 0x1074210841f1d0e 0x289c18180d7019e)) (q (w 0x24dc0b389d10f2a 0x1d5450189eb011e 0x3a2c51541679c82 0x1ed467a856d089e) (w 0x162c5118e051106 0x3a1e210841f1c26 0x1c947458dd11455 0x23a4721856e9d17)))) (q (q (q (w 0x1ed454e8cf51d16 0x288c702888310fa 0x1c9474387110a92 0x23a620d8421083e) (w 0x375a67ac6b30ef1 0xe240bb817503ee 0x2c5c7024dd799c2 0x108420f8dd71446)) (q (w 0x32cc4748a1f083a 0x280c4f5808f126e 0x59c20d8e410eaa 0x23e3aa8a031cd6) (w 0x1d5c38d882b02e9 0x2f7c6d7817682cf 0x1d5c0b3877d0706 0x59e38d8a350e5e))) (q (q (w 0x106e08b85ed0af9 0x15f6551839115f5 0x10842ae88790f6a 0x36ba3aac71b083a) (w 0x23a6397882b8eae 0x32cc0478167146d 0x32ce38d8afa82cf 0x50a6ebc7b51155)) (q (w 0x163c2c14e41957e 0x39042bc4e438e66 0x3a1e38d877c9c83 0x35da746c6891b65) (w 0x287a6bbc1db03ca 0x16b42cf893718b2 0x16542c14e91883e 0x3a564148ac69d27))))) (q (q (q (q (w 0xc8274bc7310e9d 0x157e20e84210abe 0x160a74cc71b1b11 0x3a6e39980d301ae) (w 0xf2474ec75513a1 0x17646d688789d3f 0x35dc74f895b1c52 0x16542c78a27143e)) (q (w 0xe440a9841d1d36 0xf2462c895a9aef 0x220c3da8aa313a2 0x31661c8841f1c22) (w 0x36b638d8e910ad1 0x220c08687db1c45 0x256c6d68a271c0a 0x316450f8421083e))) (q (q (w 0x167c20d8a269b5b 0x25ec2b483db03aa 0x316450f8dad02ba 0x1c6c0a98d771446) (w 0x30aa20dc0d7019e 0x434210841f03c2 0x1c6c2cf85689857 0x3844665887c98b3)) (q (w 0x30ac5138c59143e 0x17642af4d77883a 0x157c74c8a1e8abf 0x288c3998e93144e) (w 0x256c4e883031aee 0x106c50183c3077a 0x32cc1c88e0b126e 0x59c06780d701a6)))) (q (q (q (w 0x33e0478a3713d6 0x35e0478e0b146d 0x289c06787931475 0x33e0478a371c2e) (w 0x59e09b81bd0f0d 0x3a120deca351649 0x1b04321438d871a 0x157e51a8e728837)) (q (w 0x2c9639886710e9d 0x59a6bbc20b0c15 0x38420b3cacf01a6 0x59c5118dad962e) (w 0x1bfc381871f143e 0x27ac20e84210e9e 0x28dc39780d7126e 0x36b450f4167811e))) (q (q (w 0x10842ca859f1446 0x1c7c6c44dad883a 0x36b471581669b13 0x33c06b893713d6) (w 0x1832047c08f146e 0xfc40bb40cf83fe 0xe34388854f0f0e 0x15fc028858281af)) (q (w 0x1ccc2a4858f02cf 0x382e1b789369b5b 0x287c4da83651d39 0xe7c5514e179b5a) (w 0xdac4e88a031ce7 0x26d443c87b506ca 0x32862ca8a271942 0x1ccc0b387030e9d))))))))) (q (q (q (q (q (q (q (q (w 0x287c70b8a3b1942 0x1ccc3a74ca19b5a 0x32844f54e178e36 0x1602650ce2b011e) (w 0x1d3a715c04f0b32 0x18c2742c7330b2a 0x114431a4e918d5a 0x3a6e02785849d33)) (q (w 0x35fa74ec1f70c11 0x10842ae4e9f8e62 0x21f459c8ea1883a 0x3a9650f8ea39c22) (w 0x289c2d689370b3e 0xca619486309d4f 0x159c385862b0e9d 0x1acc2294ea98ade))) (q (q (w 0x1740a34eab8d5a 0x72c0ff8e069d5b 0x381444187db0c12 0x381e210841f021a) (w 0x381e7038baf126d 0xa0c1c4872f1961 0x1812757c20502de 0x21fc758c851091e)) (q (w 0x182475789371c0a 0x34210841f1c0e 0x381e5118ea7144e 0x3a9c757cb0f144d) (w 0x23c5118e071436 0x382a703c9eb1942 0x388c5014e0b9c22 0xdbc49b810d06d6)))) (q (q (q (w 0x382e70588830fb6 0x27ac6508a23136a 0x1ca47414ca19c0e 0x11de23b85889c0f) (w 0x3a0e3ad85c902e9 0x3a9e39280e50ad1 0x12b2759c5490b22 0x38e47344eb58a42)) (q (w 0x280a75bcca1146e 0x397c0b74eb99c72 0x1e3c51d87251be2 0x33846158a229cbf) (w 0x28ec1f88df112b6 0x24dc006878f1cbe 0x30ac3928e749857 0x1e3c6f88a3a9857))) (q (q (w 0x1fac5bf81829be3 0x38a40f085d910f2 0x10746f8895b1d06 0x1e3c51d800d02a6) (w 0x34bc5174df1943e 0x288c33386611436 0x2a9c46c8e110e8a 0x28ac750886f1672)) (q (w 0x28ec6f887010e46 0x24dc6158a1f0f1e 0x1a8c3568e529857 0x3adc6158e689be3) (w 0x27ac6508a37011e 0xe0c72a81749857 0x343928e830efa 0x394e6508a37011e))))) (q (q (q (q (w 0x28aa6e8c7231ba1 0x3c3338e550e46 0x148c299852d1436 0x1d144bd81fb0c16) (w 0x2ce455388d915a6 0x3a8c49b855d10de 0x108451a8e53143e 0x328451b808f083a)) (q (w 0x394e6158a2713d6 0x6f436c83cb0efd 0xe343c1860b02ee 0x1c8c4e88a2b1cb6) (w 0x3437e86ff0e4e 0x289c7298205011e 0x328451b84031856 0x1de46f88bde837b))) (q (q (w 0x28d40de875715f6 0x3ae46508a371ca6 0x37c62d08608837b 0x394c10281bd143e) (w 0x18120decc2b144e 0x123c7508a1f1d16 0x214443e8b390eae 0x107c2108e0510fe)) (q (w 0x28dc0de89371ca7 0x30ac51389eb1942 0x1c947258a1e837b 0x274272ac77d13a2) (w 0xe246704e5b9c96 0x39a600681751cbf 0x39a473ac5c7159d 0x3472f816f0262)))) (q (q (q (w 0x35ce39c8d729cd3 0x162c50f8e4b13a2 0x3a0c72f816f1cd2 0x392e49b800d146a) (w 0x287c3ab8b871cb5 0x288c72589370b16 0x23c6508a37037a 0x396e6158a2713d6)) (q (w 0x397e383871102cd 0x18245c3818b1ca9 0x392c49b8e5b1cbe 0x30ac51381bd1446) (w 0x27ac0478ca1146e 0x165c00686069c97 0x392c2cb81271cea 0x289c04781bd1446))) (q (q (w 0xc0c42f41bd9856 0x32840de8abc8c0f 0x392e6158eae957b 0x1f5a72ac20b0c11) (w 0x244c02e81471d62 0x256c0e686090422 0xe32489c97b1436 0x39544894e5b8e72)) (q (w 0x392c58f897b020a 0x2af45018e39126e 0x244e4f58c2b144e 0x28bc42686650aa5) (w 0x182c36086c5091e 0x1ce40bb85c90f06 0x286c211841f1cb6 0x182c428848e8aa7)))))) (q (q (q (q (q (w 0x154c5118e0510fe 0x28dc49b8421083e 0x14cc30545538416 0x154e1058553109b) (w 0x164c2ce8ea51445 0x287c71e85b49c97 0x1d1271ec9371c96 0x235c39b895d92ba)) (q (w 0x288c7028aa71ab6 0x392c50d8e3d0b16 0x5c40b785c90506 0x28d420f855312b6) (w 0x28dc49b8a3b0842 0x235c362895c82e3 0x381455383f10f12 0x108420f858b1446))) (q (q (w 0x35c02685888aa7 0x16d40988739170a 0x5c449b8a1b0aa6 0x21340068a371c72) (w 0x38e448981710402 0x289c0de8abd1406 0x23c0068ca11856 0x394c51d408f93d6)) (q (w 0x392c4f540d78f22 0x162c06b8a2282e3 0x2ce47318a3a81af 0x287c2ae879110ea) (w 0x27ac20e842101ae 0x287a06bc1711436 0xbec37741bd9d42 0x28bc17d8d228aa7)))) (q (q (q (w 0x1d1432f8665136a 0x214446b848f891e 0x288c702887f154e 0x286c210841f0b16) (w 0x214446c848e8b93 0x17240de88751672 0x280c0b88a1b13d6 0x7ec30540d781ae)) (q (w 0x2b546e2897b0a22 0x235c4708aa710a6 0x165c511841f0e8a 0x24dc2d08a1f0b56) (w 0x2b220b8c9eb01ae 0x39bc0dec7230d5a 0x280c0b886671456 0x24dc2d58a1b1c72))) (q (q (w 0x1e4450140d781ae 0x280a247c20102e3 0x1ab451d879106ba 0x1cac4da82330c62) (w 0x157e007855e8b93 0x244e07484450acd 0x1074210866513d9 0x172430b8a2f1cc2)) (q (w 0x414710495b81ae 0x123c3a2897b11c6 0x18a433287791476 0x287c6fe85651436) (w 0x24dc30481cb12b6 0x1c5430b8a2f1cca 0x35c4f585c90e1e 0x1a044da448f8e56))))) (q (q (q (q (w 0x7ec4bd448f891e 0x107c7028ad3126e 0x15342b445c98842 0x256e06b8b0e8c53) (w 0x17449b820f02e1 0x21b4460851b0716 0x12c425a87f70ff2 0x144430782290bee)) (q (w 0x188c6e284910532 0x238454e88530c4e 0x286c333874511b2 0x107c2478a2b12b6) (w 0x35c211841d0006 0x3c73840038636 0xa663568d7082e3 0x123e2918a350abd))) (q (q (w 0x1baa0b8ca3502e1 0x1cc47c44b1858e 0x146e2a68e06896b 0x157e20e842113d9) (w 0x324a3fcc8d90e89 0x199c515886d8e46 0x288c2e4860e9183 0x26d4517807b1ada)) (q (w 0x21b42998a2b0cc2 0x22d22e4c8c11436 0x128c0a484550396 0x35b4237805500ea) (w 0x172449b8e051446 0x107c2ae88790fb6 0x197c50f841d0842 0x28ac4da8661145e)))) (q (q (q (w 0x230450d853310da 0x2a9c46c87450eae 0x10842ae886f1672 0x27ac06b8a1f083a) (w 0x23e6716855c8b93 0xe444adc41d0842 0x27444f583030b92 0x183a2e4ca1f0006)) (q (w 0x1da4467495d8a5a 0x28ec2ae895b10de 0x108c20e84210b92 0xc4e889eb0606) (w 0x1d742e54003943e 0x1da643883208b93 0xc047854b0b91 0x25ee29686048007))) (q (q (w 0x35c0018ab502e2 0x35e28287888007 0x20920b8c167084d 0x1c443bc4abd90be) (w 0x13942738ac98aca 0x153c0b34ad38e4a 0x324e38185ca9857 0x23c345874f0dfe)) (q (w 0x123c4da8003146e 0xc51b872f0c0a 0x288a047c6050a5a 0x24dc4f585951d46) (w 0x23c2cf8a1f0b5a 0xc7a001c003146e 0x15445a8408f873e 0x366c7158658891f))))))) (q (q (q (q (q (q (w 0x2d4633b846f0e66 0x14c4650c08b018d 0xc7058a269adb 0x5126b8c9b513d6) (w 0x194c5114d9b9852 0x35c64da868b1ae2 0x280c1cf87551475 0xd944e88aa306d6)) (q (w 0x287c75088790f6a 0x1d564f589b51ae2 0xeac5178d531c39 0x286c515882f0cc2) (w 0x21b414a8a2310c6 0x2db4708837d1182 0x1ed455388cf0722 0x21bc4ad855f0f2a))) (q (q (w 0xc0c750875710f2 0x12e4211841d0842 0x289c4f5878f1476 0x12e63aa8a370006) (w 0x12e625c8e3f13a1 0x1d5451b80031cd5 0x157c25c8a028abf 0x157e29086ec8973)) (q (w 0x12e625c8bb7143d 0x28ec25c8e331161 0x289c3c78a03146a 0x12e63aa8a370006) (w 0x28da460c7391055 0x289c25c87550f2a 0x1b3c37344b98006 0x27ae36586ec92b7)))) (q (q (q (w 0x24da50dc47d0afd 0x1e5450184b91c72 0x1d5451b8003144e 0x12e62d289128007) (w 0x160a3aac4451be9 0xd5c4da49138a9e 0x28d63ab8c70945f 0x1c5431a8e790c5d)) (q (w 0x14cc2564d538e06 0x37606e851a9ae3 0x107c3a28c8b0af1 0x1c8c59e451b8842) (w 0x371615e86aa9917 0x1592699cd330c45 0xbc46ff4df58e4a 0x2a743fc4e078d62))) (q (q (w 0xa9e153823c9c17 0xd1a517ca2f0005 0x1152710c73b07fa 0x38ae2518d9d09d2) (w 0x369e25f85231b4d 0x21b437382e91161 0x2b0c19b4e398d5a 0x2c00888a09c7b)) (q (w 0x334a71fca5b001e 0x2e846564cd387ee 0x3692656c73b05e2 0x1cf42c0858308f2) (w 0xb8617082ec9b4b 0x2f7c36482e50dcd 0x11c24042ed8efe 0x392e25184ad0a12))))) (q (q (q (q (w 0x2f82729c7370ca9 0x1cdc32d4be18e7e 0x2c7272dc6c50cb7 0xc411e4b1d8b3e) (w 0x18c43d382a51cc3 0x1ab45b887790e1e 0x191c15e82489cc7 0x185c49c42498c86)) (q (w 0x2f3e0f58bce9ccb 0x234a734c20119f5 0x2524005800f0022 0x39be2a78bb29cd7) (w 0x39c6388870b0f0d 0x39d628f8529001d 0xcd208dcba10235 0x2aac0868e839586))) (q (q (w 0xe041454e8b954e 0x1df43bc82ad1d47 0x3abe0e681429d4b 0x1d52410c8210641) (w 0x1ce463547558e52 0xc1c00f80049d63 0x1619083270606 0x15e2732c66f1cc9)) (q (w 0x20a455383370082 0x3ade08c88e311ae 0x23a75cc3651325 0x2a62047c219043a) (w 0x45c75dc82717c6 0x203c4324ebd958e 0x3b061b789929d7f 0x3b0e0a18d1b0e89)))) (q (q (q (w 0x26aa762c7931345 0x10cc3134ec78f22 0x3b2e10f82191d93 0x1ba268dcd1b0291) (w 0x95c63c46e98a66 0x3b361a5899298f3 0x264a767c6171a5d 0xf4c6704ed186c6)) (q (w 0x20da76ac3331da7 0x20de005800f0022 0x3b5419b810d1341 0x25c276bc21d0436) (w 0x2ae408289a11ae6 0x2e1c4a881df0286 0x209c3ec89a90eae 0x265c768892d1dae))) (q (q (w 0x16745874ecd9d9a 0x26641ae89929da3 0xcda766cecd1daf 0x1cdc61d4ed9821a) (w 0x1c2294edb8d8a 0x3b7e36087889dbb 0x3b62770c4e908a1 0x269a771c21d0436)) (q (w 0x3b9636086c50c96 0x192a566c5d71599 0x1e1c36087111b22 0x1ce410f821b0f12) (w 0x26b475c8ec69b23 0x35d275cced71d9a 0x1b146044d7584a2 0x3b5e0ee81489d9b)))))) (q (q (q (q (q (w 0x2664773c3691325 0x3bae3c789a29dd3 0x3bb639484450ad9 0x183a777c3511325) (w 0x3bc6299859d0416 0x3bce75c8c371329 0x1b2c2af4ef59722 0x1c7c2d18db28abf)) (q (w 0x3be61ac89929def 0x3bbc4cc87911356 0x3bbc76c89969ddf 0x3bd4412821d0436) (w 0x36cc36e87889db3 0x26ac2d08bb90e3e 0x26643c987911346 0xf4c76c892d133e))) (q (q (w 0xcdc08b89710666 0x86c77a8825132e 0x14cc5dc4333843a 0x24b477383329ddf) (w 0xd5c4c943339db2 0xcce76c892d0666 0x3bba76cc6c50ca1 0x2cbc7714ee78b56)) (q (w 0x3ae44ca821916da 0x3bd62d4874e9ddf 0x156a77ccef9132d 0x207c46788770ece) (w 0xccc29f8c37102e 0x3ae44ca821f043a 0x1e5459989988667 0xfec65686ec9667)))) (q (q (q (w 0x32b64d48edb0d8a 0x1d444d68dd11349 0x14cc32f8cac9df7 0x19844d38b331346) (w 0x26b45558ee3132e 0x1d14333899d0666 0x265461b8b9111b2 0xccc77d89931d72)) (q (w 0x14fc10f821d119e 0x265c2038bdc9667 0x86c1b483571332 0x1ed418f8eb9132a) (w 0x86410e874511c6 0x35c2656ceb9132a 0x199c4ce807b0b56 0x197c2ae842d1df6))) (q (q (w 0xda44cc87951346 0x2aac1998993195a 0x14fc10f821d119e 0x2cce4d58b33125a) (w 0x87459988170645 0x2cce75c89950432 0x21e4656c7b51de5 0x2dfc18f4b339666)) (q (w 0x3ae44ca8219043a 0x3bbc760892c9df7 0x2cce5998ef91666 0x3be2760c72f1639) (w 0x1cbc1e8892d1dde 0xc8a777cb33133e 0x269c65588b70f6a 0x1a1433c899d134a))))) (q (q (q (q (w 0x86410e821b0d1e 0x264c7778eb9132a 0x2dfe3928b7e916f 0x268c5d7c5a1175d) (w 0x26ac599899f0f2a 0xcdc08b8971116e 0x22c245bc21d0436 0x38e443689718d9a)) (q (w 0x3ba271cc9a90eae 0x2db245bc92d116e 0x22dc4128ee99722 0x22de75c89950432) (w 0x2b2c1568ba11999 0x1c944d4873b15f6 0x267c19989ad1ddf 0x22de45b89971666))) (q (q (w 0x183a77cc3f9038d 0x3bfe2998efd8b3a 0x265a63cc73f18f1 0x205c5558ee31dde) (w 0x87457d8391063e 0x2ccc4cf87250432 0x3ae44ca8333135a 0x19c476c4333916e)) (q (w 0xf4c19c8996916f 0x2b3c3c380fb0682 0x2684399821b0b2a 0x3b1438186ff0666) (w 0x265404788171556 0x23e38d89ad1d72 0x269c5ee83d31b21 0x1f640a180fb1afe)))) (q (q (q (w 0x205c40f8aab1762 0xd6461b81eb132e 0x3a144d1836f125a 0x3ae44ca821b0d16) (w 0x23c19989a10e66 0xdac4cc408f9326 0x20da047c993011e 0x199c76548379352)) (q (w 0x26aa599c08f1356 0x269a6c8c08f0e8a 0x26846c886611a5e 0x267404789ab0666) (w 0x2e4445388d91666 0x26943808ef3103a 0x3b16392899f0e46 0x265a247c121091d))) (q (q (w 0x86c07d8129066e 0x3b2e19989a1043a 0x3bec38387110b05 0x268276cc3331342) (w 0x3b62771c33319c2 0x86c5ee88251722 0x3b92777ceb9132a 0x205c22b87831762)) (q (w 0x1d043ab8ed90b02 0x87c10d8eef132e 0x3b1676283331342 0x3b1676283d31dc5) (w 0x3b147658b4f1049 0x3ae44ca8219043a 0x2ccc65688aa9d8b 0x1e544cc8e39134a)))))))) (q (q (q (q (q (q (q (w 0x165c4d1808f1356 0x166c4ce8591133e 0x3b1619989a11d8a 0x264a765c03108a1) (w 0x2684333899d1a76 0x34ee04789ab0666 0x2f7c76cc6b50efd 0x26a467083fb1742)) (q (w 0x3bca771c3331342 0x3b8c4cb8ed5165e 0x1bba597c3331342 0x267276ac6b30a5a) (w 0x37fc32586450912 0xb5c36286b5134e 0xe740ef814916c6 0x265c6388ba11332))) (q (q (w 0x1e0c1e986c11662 0x87c4d4821b199a 0x207c3ec88171762 0x24b459789510646) (w 0x3ae44ca821d1d8a 0xccc4d087390432 0x1ab4510464b8eae 0x199433389a7134a)) (q (w 0xbf43a2808f1356 0x236402e89091326 0x1f640f081491722 0x86410e8323103e) (w 0x3ae44ca8b2f12a2 0x3b14496864b1346 0x265a484c08f1356 0xf4c4d28b311a76)))) (q (q (q (w 0x268410d8edb1d9e 0x3644484899d0666 0x8741918b9111b2 0x242610c8eb9132a) (w 0x26943ca8e391331 0x364448489a70cc2 0x8741918b9111b2 0x268c10c8eb9132a)) (q (w 0x192e04789ab0c96 0x26ac3a28cad11c5 0x192e325865f011e 0x1822484c5390c19) (w 0x1524744492d8b2e 0x268e5c887f89327 0x3b1a325c64b1359 0x11f24d6c64b011e))) (q (q (w 0x30ac3c18b2f8d8a 0x14b441b875d1d62 0x380439c860d1906 0x2cc25b1c3331342) (w 0x31c43c3899707a6 0x3ae44ca82190436 0x32b619989a10e72 0x1b143188b37134d)) (q (w 0x10643c482a50d82 0x1ac417a821f0436 0x268439c89a91ab6 0xa964d689990666) (w 0xf4c1f58b31132d 0x1bfc38782a5132f 0x229c59989a5195a 0x30dc40b881d1762))))) (q (q (q (q (w 0x26745b1858b133e 0x268410c821b1c02 0x26544d689990666 0x26ac3258eeb1d72) (w 0x347c4d042a5811e 0x86c4cb499d8666 0x265e75c89950432 0x205c3778bb1166d)) (q (w 0x20dc18f852d0d6e 0x1b1436583a9134e 0x356c3c489510d82 0x86410e821b0416) (w 0xccc4d08739043e 0x362c3ae8eb9132a 0xa944cb899d0ebe 0x26b44cc89a90c96))) (q (q (w 0x192c04789ab1dd6 0x8665178936811f 0x134210dc42310b1 0x108c30a421d8846) (w 0xa9638d8b5e843f 0x390a199ce110431 0x16343aa44238a92 0x3762d280dc89a3)) (q (w 0x23ba247c59b091d 0x198465446158b3a 0x1d563308ca48c97 0x344a41bc6611a61) (w 0x1cdc660485985fe 0x24de3948dfc91df 0xa624a8c7331d25 0x16ac25a42998e46)))) (q (q (q (w 0x265633a8d74896b 0x355a4cbc4cb1b4d 0x1cdc6b349998e76 0x267e2c68d54933b) (w 0xbb24d0c71d1cc5 0x2407c42ed8cea 0x13144ce40f581ea 0x267633e89a081f3)) (q (w 0x26864e480791249 0x19606f80651215 0x26964e4806b1471 0x269e2e685d50979) (w 0x1dfc69387111cfd 0x26a607783c90efa 0x1b3c4d5c0111a69 0x9d4137849d0dda))) (q (q (w 0xc4274823f08a6 0xaa42b4856d0516 0x1a84388875b0eb2 0xf245c38d270efe) (w 0x190a077c72501de 0x1bfc37e845d190e 0x332c46c423f915e 0x274c3a2426f8e8a)) (q (w 0x87610e88ce84eb 0x15624d6c2270645 0x274e29f843317b2 0x2e1a517c08f1bcd) (w 0x13a43bf4b318eb2 0x2cde28884929667 0x2d8e5558aa71c79 0x11742a381010af1)))))) (q (q (q (q (q (w 0xc8c6eb862697b3 0x182c29985b4986f 0x1cec6864c878c12 0x50c55f8a989953) (w 0x32b60868c7e957f 0x184c660c45d0c85 0x344e08681449a1b 0x1c6268fca7f1a71)) (q (w 0x2802693c7570e76 0x34c64f3894d069a 0x15da69ac6f70645 0x382419a4d398202) (w 0x2f4a69dc1050e8a 0x2a642ba810108c6 0x22342f94bd3811e 0x15e26abc8071aab))) (q (q (w 0x3c46cc4d6788ba 0x15b424c85689aeb 0x153c2c444999aea 0xcda6c8c7391aeb) (w 0x2a626ccc1130616 0x114c2b64da79c92 0x37f6369878c9bcf 0x78e48381e3129d)) (q (w 0x78c0e881d91209 0x197434e8c6683b3 0x1ce42c441e38e6e 0x319e296860a920b) (w 0x182a708c58b1be9 0xaac7514e398a3e 0x10fc0cb8199059e 0x17bc2bb443f8386)))) (q (q (q (w 0xc141904e3d820e 0x1c0438a856c9c87 0x39fe0ea81469cc7 0x1ebc46c4e89820e) (w 0x1e7e047879e8f5f 0x33123d1c08f0f45 0x23c3d64cc5811e 0x1e9604787a48f5b)) (q (w 0x20223d5c08f0f55 0x23c4054809811e 0x201604788049017 0x1f3a3e6c08f0f99) (w 0x23c13f47cf811e 0x345e0478d1684ff 0x2dd208ec08f0239 0x23c4194b75811e))) (q (q (w 0x333e0478cce9067 0x126e1c08f1b85 0x23c4104005811e 0x1eac3ff824a811f) (w 0x27dc33089f89043 0x3a8e3d588089d27 0x1ee602f879f0f71 0x3afa75cc72f17a1)) (q (w 0x2ce442f8d170b7a 0x37e63098df89d7f 0x2352762c10d157d 0x29d4008800b001e) (w 0x3b3e3d684bc9d8f 0x2d62771c2070831 0x2b1c4954ee58806 0xf4c1f583f11266))))) (q (q (q (q (w 0x1d0409685829dd7 0x1ab43774eef8aa2 0x25c461d4ef38a66 0x83c2cb860e92e3) (w 0x3c06608865a9df7 0x36966d2847d0b01 0x2afa597c503165d 0xf32781c1d5020e)) (q (w 0x1962782c281050e 0x3c1e39e825508f2 0x3c262f585e910b5 0x3b3a3c6cba10f19) (w 0x16942b34f0b885e 0x1292786c44701ce 0x111e22385670046 0x3c3e181810d0669))) (q (q (w 0x23643da8b391805 0x14cc3724c0391c6 0x18c2788c69b0d3a 0x1a6c262862f1d96) (w 0x90c32e4f138d3e 0x13143c78ec68cbb 0x195a262c4cf0996 0x14c32a44cf8cd6)) (q (w 0x3c5634f869d0cae 0x1a6c35087270ef5 0x3c5e0e981488ef7 0x51a78cc1050285) (w 0x152450d4f1b83a6 0x1e2278ec7331b5a 0xbec4e34f1f8d3a 0x2a4c63a877a9e43)))) (q (q (q (w 0x16ec5ba42898512 0x31d6108860e8ef7 0x3812791c7370f09 0x18ba792c3370df2) (w 0x15da793c6311cc2 0x1e445494f298226 0x174c2f1885a9e57 0x3cbe3ca8a8e9e5b)) (q (w 0x1a6c35087250ef1 0x4346758e049e63 0x235c55388e31052 0x3cce133865699d7) (w 0x384a708c5491c21 0x271a79ac7250a92 0x14c64c8f378cea 0x29d279cc69f0d3a))) (q (q (w 0x3cdc7994f3b8f2a 0x1cf44e3869f0d3a 0x3cce2658f3908f6 0x3cde34e8f370cb5) (w 0x1a7479b82691ca5 0x271a134c9c70d3e 0x3ccc3398c9904ce 0x9a634f869d04d2)) (q (w 0xa6e14a829b0c49 0x1a7435087390f05 0x29fc37e8f129933 0x214c246843317a2) (w 0x296c525869d11c2 0x1b942888f310e8a 0x1174788869d0d36 0x292c3328c9914d2))))))) (q (q (q (q (q (q (w 0x1e545498a751e22 0x2a1c7908a150f22 0x1cbc6c6426984d2 0x9a61348a8f1b1b) (w 0x31da50dc1671435 0x1e1a63bc4650232 0x271a789c73b07fa 0x1602134c26904f2)) (q (w 0x14c74d4279824a 0x3c86029847c9d37 0x1de2798c221063d 0x359a799c6a10d36) (w 0x1eac3ff4f37954e 0x8841934f398492 0x188c60e848c9e7b 0x3cfe026847c983b))) (q (q (w 0x9a434d8a21138d 0x3d0e1c882749e83 0xc0c3bf8d8d151e 0xa244f1835113fa) (w 0x30ba144c69b1526 0x1a8634e86a10e76 0x3264249845d14d1 0x292c288892300ba)) (q (w 0x30bc29c84c4985f 0xa243a288e110a6 0x1bac373865f0d1a 0x2a1c134869b0d3a) (w 0x271c6c68a8f1e82 0x13161e98f0e8513 0xa264a482891429 0x30be3138dc90c45)))) (q (q (q (w 0xa226e4c4331995 0x3d066c68a8f0f22 0x16c02b87a31025 0x38445344f4585be) (w 0x10b4219845d14b6 0x248c02e84950926 0x214c79d85110a72 0x2a1c53f874511c2)) (q (w 0x1a3433a86811496 0x271c37386eb0cbe 0x1a741448f411526 0x363454782690d36) (w 0x42c3d642899292 0x17545ba49238202 0xe401b8f249293 0x14d42da4a5b821a))) (q (q (w 0x1eb253fc60b0c12 0xdfc0ac4a938082 0x92c3e787fc86ff 0x312e0768c4a9e4b) (w 0x271a79dc7030b05 0x3cca7a0c28906c6 0x3cac34e8bd10dfa 0x3cae6c68a8f142a)) (q (w 0xf4c1f88ac71319 0x1d1447188291e3e 0x278c79586a113fa 0x1a866c68a8f1e82) (w 0x1a844c6cc9914d1 0x19943748a4a8d43 0x2a3c134869b0d3a 0x1a8432f8a751b1a))))) (q (q (q (q (w 0x15c4788847a84d3 0x394c78a8a750996 0x9a4543869f0e6e 0x2634350865f0d3a) (w 0x45c561891484d3 0x4643d244cb8bda 0x9a46c68f2e8d37 0x9a41b48a1484d3)) (q (w 0x31da134c9c70512 0xb043224289848e 0xfcc1c7469d8572 0xa2c008815d0ec2) (w 0x28c05288910766 0xe3e134830d013a 0x1a7e0ea81071d85 0x248c3d684650af1))) (q (q (w 0x12c165825e8d43 0x7dc71083fd038e 0xb2e1e4877c8097 0x1ba64b48e4f1515) (w 0x1d8621c8d290ab1 0x26364ab8e21129d 0x17a4e3c1f7190d 0x22242f349e383ce)) (q (w 0x27424049fd901a 0x285625380c50a16 0x248c701888b0bcd 0x235c55385790aea) (w 0x156c2ae84d9083a 0x292e46c8b390a7e 0x12a425385330b65 0x29d639b8bd094d3)))) (q (q (q (w 0x1cfc6874a878d8a 0x12de25b85e6951f 0x1e4413489991395 0xff43c44c779362) (w 0x79c52d87a09933 0x380c26c84330876 0x156c2ae8ab91a26 0x14fc70284f90666)) (q (w 0x2a9c4e2810d1532 0x1f6c46c8b3911ae 0x31dc3a288e31052 0x27a465489788667) (w 0x14d473a8ab68f43 0x70c305878902c2 0x2ade1348201170a 0x292c44284f91005))) (q (q (w 0x157426c8e030bce 0x236459c853f0ab6 0x3b0c49189a69497 0x14fc2ad85fb0bd6) (w 0x2e163a288d91672 0x26cc63bc3491361 0xdfc3e543338666 0x337c18581dd03a6)) (q (w 0x1f8c3df87ad00be 0x10cc21d8a5b097a 0x2ae46898e0309b2 0x381427c855b0aba) (w 0x343e0868a990a7e 0x1f6c59c8aa70666 0x236446b88e11052 0x26d44e2874511c6)))))) (q (q (q (q (q (w 0x7d410589848667 0x7040c680be9b1b 0x242c06f8065013a 0xa2c1c78ef880cb) (w 0x67c11c815f0116 0x224204ec32d0332 0x57406f83b31c6e 0x12c0e1825b04ae)) (q (w 0x254c0fb83fd1c42 0x25cc19989c10e56 0x26c418680fb0d3e 0x9a44df8da7021a) (w 0x6c2428a2e817f 0x7ac0ef80be81bf 0x40408580df0292 0x26d41998da70aea))) (q (q (w 0x235c55388e30fb6 0x14fc2ad855d09b2 0x2fe3a288d91672 0x14bc0b0815d1bb5) (w 0x12c48581c304b6 0x183402e83fd1c42 0x13c427a85b50926 0x248c51784bd0906)) (q (w 0x4fc2b885550e86 0x214c4e289b50666 0x156c2ae84d911c2 0x236459c8e030a7e) (w 0x1a7c4b981f70e8a 0x15cc085810101f6 0x4344d8830d017e 0x1cac04e418d84d2)))) (q (q (q (w 0x327a04ec269061a 0x19404e83b307f2 0x5240f3890b0a6a 0x5421a801b1372) (w 0x3ec08689b1031a 0x238c3ed83331382 0x236459c853f0aba 0x1a7c4b981f70e8a)) (q (w 0x1214423401584d2 0x15e40a284f90036 0x17ec00d814880cb 0x156c47187db170a) (w 0x236459c853f0aba 0x32a44e5409d8e8a 0x26fc00a895318ca 0x19408689b1013a))) (q (q (w 0x1a7c4b980bf1c06 0x1f6c4e289b50666 0x136446b8aa711c6 0x2ce429f855b0aba) (w 0x31da00ac74511b2 0x380c03240bf821a 0x156c2ae84d91532 0x26cc05f80658a7e)) (q (w 0xccc4e289b5002a 0x236459c88e30fb6 0x563a288d7154e 0x2fe27c87a31aa9) (w 0xc9a0c6c5b50c11 0x32a44f341998ee6 0x20b20e0c9cd12ea 0x32c212bc3ab04fe))))) (q (q (q (q (w 0x12f212dcd4b077e 0x4044918a2f08b2 0xc9a199c41f0216 0xdda1c7c39b0446) (w 0x563a1813f002a 0x278a1bbc67314d1 0x39d46ee482d8072 0x82c71c860b0a52)) (q (w 0x1d744e58c6312a6 0x1cec1f58787199a 0x343c21989b11372 0x238c3ed882911c2) (w 0x27144da88d7154e 0x236459c853f0aba 0x9a400a89bf0e8a 0x278e1008c869247))) (q (q (w 0x248c032810712e6 0x15c42aa89bf002a 0x235c55388e30fb6 0x236459c89c5136a) (w 0x563a1813f0e8a 0x1e544d983e91db5 0x136421d8bd31386 0x235c55385cd0aba)) (q (w 0x14fc2ad85d71396 0x42c3a288d91672 0x41c4b9810d1362 0x271400a809d1b4e) (w 0x17fc0a44923936a 0x404085892301be 0x5404e8da70aea 0x27142ad855d09b2)))) (q (q (q (w 0x1f6c59c8aa7136a 0x1d1447188d911ae 0x393c4a640158a7e 0x24aa491c9311252) (w 0x4445c2c9331952 0x32a44bf4c778226 0x14cc2514d4b93de 0x376e55b818c9aab)) (q (w 0x37764f381bd13b9 0x38de21a84591d9d 0x255a71ccee51261 0x233a772c757170e) (w 0x396a77cc6990d2e 0x6f46074f118ce6 0x1b1430b8e529e2b 0x261a795c66b1e3f))) (q (q (w 0x10f2797c9f71952 0x2224401884908b2 0x212626c85e7110a 0x116422e880f0435) (w 0x2114231821e8437 0x233c10d843d108e 0x86e26c88490ed6 0xd1a10fc2050fe1)) (q (w 0xf0c4f4443d8e76 0x9a408d484592ae 0x17842e8885a8237 0x1ab433f86329113) (w 0xf5c1ee88049e67 0x12de25784b687af 0x156c2ae84d9145d 0x16f41be8862945f)))))))))) (q (q (q (q (w 0x3d06734892a86fb 0x3d1e50c81bd141d 0x3d265f68f111421 0x2dc41c88f3d0c6d) (w 0x117c71b4f3d8d5a 0x32a44c24e37885e 0x7ec4a74f4b93ea 0x25dc54789889e9b)) (q (w 0xa601482a6951f 0xa9e39d83eb1999 0x233a7a7c9f7141e 0xc1c3d6431d863a) (w 0x1f2e08987ca9ea3 0x1d5c3c386fd0ef9 0x281c10187f09ea7 0x80e49a8959141a))) (q (q (w 0x1cdc30b86c5099d 0x31be39d8c6e899f 0x29e27aacc871281 0x17ac2f88f4b9e96) (w 0x3c143ad88a49eaf 0x1c8c3bf87790c6e 0x18de13489dd15ca 0x22964e682a7139d)) (q (w 0x18ba7acc70f0c5d 0x1b4c5e84f5b8e12 0x19ac3174f5d8e6e 0x33760898cdc9ebf) (w 0x2a6a7afc6171ebd 0x9a41454a9b84d2 0x2176134885c8517 0xf92050c2690141)))) (q (q (q (w 0x9a460443e584d2 0x2f7e1348bde9813 0xeb21d9c2690765 0x9a41d743ad84d2) (w 0x2fde1348bf6875f 0x2e825ebc26917ad 0x9a44584ba184d2 0xf1e13483c69163)) (q (w 0x2a65bc269196d 0x9a4179400b84d2 0x3e134800e85e7 0x2662008c2690021) (w 0x9a46b9499984d2 0x35a61348d689ae7 0x356a6afc2691abd 0x9a46c24d5b84d2))) (q (q (w 0x35ee1348d7a9b0b 0x363a6c5c2691b15 0x9a46ea4d8f84d2 0x351e1348d469bab) (w 0xb82752c2691d49 0x9a417642e184d2 0x39d61348e7485db 0x26aa21fc269087d)) (q (w 0x9a476649ab84d2 0x1e36134878c9d9b 0x3042780c2691e01 0x9a44b84c1184d2) (w 0x1d4c18488ce84d3 0x2504100892a8ea7 0x9719612 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,6247153013599625744691190539935750),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,6198651001501764984857),(16,515044718053547161499015979150),(20,98967322140813),(37,569520426900938313425690534038),(50,56831393532348857358355310152226381846),(52,7785431306752970793092),(55,5030552625516973389041000359534712),(71,6247244621162532862840330510188548),(75,1013428677307343008),(78,2454434036765831028136353276117017),(80,4422080338314117699579800034803847),(84,62265583384414002768642182),(95,1947346557761475259192859433156612),(96,1949907),(97,137455665160351),(101,15975249690491451785235),(103,1013428677374107793),(106,100067639189659),(107,14027448510),(110,1031441426146336915),(111,247610980067397176060280905734),(119,1139536064345972893),(122,954862087519273109),(124,127007351972033),(141,139104194322604),(142,212945636025492529259076435972),(157,963870386419859607),(158,3449191),(177,137453651599507),(179,1108004270019068039),(184,74356907868128918732161156),(185,1544768760739938326),(196,837758051981418645),(198,74961702814827060042924184),(204,11363757359288130379812),(222,2072805),(224,810716106271916062),(236,711654512695975969),(241,8523413684433733386406),(257,7083982109455409184792),(268,548888),(269,2531761961262765412458834822233743725466952946314031366148),(270,124836643967869845626306610),(271,123708548292761),(276,1315079681447600132),(277,1315106069726666756),(287,125737324612948544522477641),(292,886453928013460644046087569414),(293,1324114368627269638),(294,1324114369164140550),(299,307041168638452088749129302044),(301,1107991623957209245),(308,1139545958608519357),(311,4464580486932766097461),(314,544992733543440434),(316,972895730300870809),(319,1806001728584532012),(322,8781695134059420057773),(324,108211478896886720403791879),(325,12483674284),(332,139103590383803),(333,13134550210374361653293),(337,130857454665901),(338,139104932954300),(339,16980123831),(346,13208337187768912715823),(347,3088741),(349,1396146124410445839),(351,972894631259349140),(353,130870278536229392593764366),(357,1139548161054253213),(368,106115355779241),(374,1139540463600345245),(377,106115355779217),(396,71333560125763489279221905),(398,124826092322162294972129317),(404,73753182904656193364926645),(409,17614299407966004495187798652459606020),(413,215426352397781691466688806934),(443,5030609574689117785028225318191240),(446,1837536825943236669),(447,10404369016175280226331),(453,1639378441399271468),(454,16510312603),(455,1387164214929825837),(470,106115557138606),(471,106115557081245),(473,103915996954781),(483,139100905971886),(487,1135012671898681500),(488,1121531562716471449),(491,14610298723676822274079),(498,106115691282591),(525,13208945174268498165830),(529,136903627808918),(530,108311694327940),(531,109411205955716),(532,116008275722372),(533,124804368744580),(536,107599010100150317097787465),(542,855784546461073558),(543,48362899556350420787052692),(545,70125667467949770584162437),(547,7969952820925856006277),(552,954875284611965060),(553,1026932878649892996),(554,1026937276964839556),(563,12027736546106405347334),(565,1044962122311262409),(571,9076766473647597731975),(573,963883583378350214),(574,1035941177416278150),(575,1035945575462789254),(576,1035945575865442438),(583,1040449724912705683),(588,73752334255334215948607622),(600,1071986467646464175),(602,1031448023216103557),(603,12839492374438441771036),(604,1031441426146566297),(606,15053020595190753755202),(608,112709740839044),(609,1139531116745236680),(610,11437841561061196996633),(611,113809252466820),(613,103374594995273491332653087),(614,120406322233476),(615,15504023718),(616,125908511531209),(625,130567973429475023482552332),(635,13208337187768711651407),(653,544992735355494422),(681,1062977069368484009),(687,127557242003632),(691,118761551593620),(695,1139540462594072724),(702,1387247789826039861),(704,118761685827734),(707,972895730502197383),(737,12986944727088527310875),(740,14698561690),(771,15385134050509878386741),(778,1031448024021803144),(780,15436906723),(788,1098997070629601427),(793,1062977070777794724),(795,626456904327923993936141254708),(796,30225580658762184805892100),(805,13208413748962578186278),(807,1076488417469587590),(808,1121527164670107874),(809,136904768676053),(813,1071984270166769830),(814,9076870067985174806567),(841,1603340298196131908),(845,119989097627488584571437060),(846,13208337187768711503919),(847,4464580488032076161049),(848,8296352310013454361379438493581316),(852,1639370194458083372),(853,201218077605934),(863,1135037413527748780),(865,16980025517),(884,1035927428419862556),(893,1945622115810689074),(937,15237573608719084118071),(938,13208413752811003355174),(944,881516070503235683983752314957),(948,188570271129650),(957,2150170654704944627616125928456236),(959,16980476092),(960,12618009843414641926169),(964,1949886),(965,9298185943824139460677),(966,1126035162746249388),(975,1751936540138848260),(976,1139516263136411678),(977,1769950938648330244),(978,1787965337157812228),(979,9187541525778134745284),(980,124824616379946375282081811),(981,1823994134176776196),(982,1842008532686258180),(983,113945243463828613737652292),(984,229254349103186),(985,3514653),(986,3547445),(987,1860016886029533206),(988,21763099804354644795244548),(990,3252489),(991,3350793),(994,3481873),(995,3547409),(996,15384953880132746133523),(997,129660504256463213819019283),(998,1751958533056086060),(999,1769972931565568044),(1000,138549740380225),(1004,3514649),(1005,3547417),(1006,3219739),(1009,3350811),(1010,3416349),(1012,139104663568468),(1013,3547421),(1014,3383583),(1015,3514655),(1016,123708548317337),(1017,3350817),(1020,27918278760),(1021,3186983),(1024,126941269622481847775969294),(1025,14352044320389790793794),(1026,1783483730447679532),(1027,14499618272979467206722),(1028,1819512527466643500),(1029,1842030525603495980),(1030,14794766178158820032578),(1031,14942340130748496445506),(1036,2531609),(1037,3449141),(1040,30830043577577798159613956),(1041,62870636653085369849487502),(1044,3547447),(1045,139104731127967),(1046,653654104027164259058037366788),(1047,3350845),(1048,3187007),(1049,32038895686789422668677150),(1050,3350847),(1051,13208413748962577801223),(1056,3547457),(1057,3187055),(1058,9334903781686459678748),(1059,2150183033198643116711202311913476),(1060,1382790498649770401601173323471359296974061572),(1061,3318087),(1062,15101141152),(1064,3481929),(1065,3514697),(1067,128452353245149422426816524),(1068,106115489849489),(1069,14610298737421724516418),(1070,1139540460379021462),(1071,1878068121400131634),(1072,1801508028924248122),(1073,1837536825943212090),(1074,1819522427433730106),(1077,3285329),(1078,139105000005820),(1080,2810165),(1081,12581242475300793319484),(1083,3514709),(1085,2810197),(1088,2109625640725028670359478737354774),(1092,119688268305299409180672066),(1096,92368775725188),(1099,3514721),(1100,3219821),(1102,1026900988382969956),(1103,900800198816596040),(1104,954843394345042004),(1106,1139509666066645044),(1107,3481957),(1110,1139538263033618601),(1112,139101174472878),(1113,3088743),(1114,1013428677173125280),(1115,16711999714),(1118,864771401797632064),(1120,139102650753183),(1121,1134987379439861884),(1122,215511728767022),(1124,963850593599782998),(1126,819735405523927094),(1127,1860053722890649650),(1128,1035908187637710950),(1129,684627416702812184),(1130,1008886589873487968),(1133,3449209),(1134,9076870068535266418886),(1135,24093073512),(1138,810728206269186100),(1139,657604719426961424),(1140,139104932454559),(1141,1134992872366907445),(1142,8449581680390435315848),(1143,127008761110697),(1144,3121473),(1145,1117012568181407864),(1146,228700566265864),(1148,3136315825087490465842),(1154,118211594469526),(1156,123709554950289),(1161,1108005919353659542),(1162,11437373174605322534943),(1169,684615316571127832),(1174,123709487841433),(1179,1031448024021876937),(1180,8560329705973257527465),(1188,17614238568165740802326436309092384812),(1192,1121520016703504534),(1197,1062977069301235887),(1198,123709555318944),(1208,869283245211238424),(1213,15101264077),(1214,711649014467035166),(1222,53803323994527478711566364),(1225,1139534415213011092),(1226,1108012515215138985),(1227,1135034664748851407),(1228,16980041909),(1229,1071984270032773325),(1230,1139547610291798184),(1231,118211795820679),(1232,1117003217701371920),(1233,20737630312),(1234,9150490364358582894712),(1235,123314344747336099095494722),(1236,9335151505514488570013),(1237,981897982156251301),(1238,1387164214124494853),(1243,1139548161054711981),(1251,74961702814827057291436184),(1257,257522056942897136030431387656),(1265,74961702814827059573153944),(1269,127557309161648),(1270,544992735221399620),(1278,2515281263158786803703400460992540),(1282,8302007721203017785480),(1290,315820256148460409418912161102249963167880),(1293,74357424381469331744735432),(1294,8486403092793753395252),(1296,129757875667113),(1298,9335160492370966266014),(1300,122407650373614628820762655),(1302,8412616104406569263134),(1303,6896266878942124277331461853462532),(1304,8412616117600708796470),(1306,139102650900663),(1308,1116972980930379896),(1310,8412670170691841892436),(1317,513166414500883000288617107126252527099908),(1325,103374594950219900188172295),(1332,5030612050569196355788775116439688),(1338,16980492519),(1343,74961702814827057358504081),(1347,2072807),(1351,1139497573988876318),(1353,15089756444154457636868),(1355,12618036870511105556559),(1356,1540282755446382614),(1357,12953575596),(1358,3416421),(1359,1265563178176659478),(1360,28412966809682178847457288),(1361,169328817659957),(1362,118761685926086),(1363,3383639),(1364,12654934849062871531528),(1365,3383607),(1366,18740379517029239962648584),(1367,1265545583842967574),(1368,2287643992258695602198),(1369,3416445),(1370,15101264079),(1371,68009493813739714675712150),(1372,1261055728110796825),(1373,8412616116501197168692),(1374,1400686560898859058),(1375,3468379745756368805910),(1376,1265563178176757782),(1377,1540282755446104086),(1378,1396149973036736534),(1379,11437373172956055117855),(1380,9335151509362980856004),(1381,16980476117),(1382,1531292599292977237),(1383,118761685926038),(1384,118211795476633),(1385,1139529467276435661),(1386,12617964806318856790047),(1387,1013428127551529110),(1388,7969952822025367494789),(1389,1387144422915194909),(1390,1387154319325175837),(1391,126456656355462),(1392,10268639296),(1393,16980582636),(1394,1067452076055625780),(1395,1067469668241670228),(1396,134702322122872),(1397,139104798802156),(1398,9297884160865784561694),(1399,10268180532),(1400,13208364209916567396422),(1401,8006751685094735937600),(1402,977347095474798616),(1403,977347096280104984),(1404,8006697660041149349940),(1405,16980541628),(1406,972894631594729625),(1407,136901278507060),(1408,98966315139124),(1409,9150310206077084893214),(1410,227799103071384261606997467148),(1411,8560320698775009566884),(1413,92367299051604),(1414,136352395108472),(1415,15101264073),(1416,977373488384573524),(1417,16980082869),(1418,16980123829),(1419,188571949088836),(1420,3468379745759724617796),(1421,1139547611433074904),(1422,1121531562716569813),(1423,123709555220639),(1424,12147957880),(1425,1013428127148458119),(1426,136905574113496),(1427,977365238222061640),(1428,977365238222078024),(1429,137455463833759),(1430,2941271),(1431,1076475223330054278),(1432,139102919237789),(1433,139101979844796),(1434,7121154849369577930782),(1435,12102005421855090458632),(1436,3416405),(1437,1049444273005068352),(1438,9335151507164830122180),(1439,8006751703236677795904),(1440,73753182891143743537709225),(1441,105563384447030),(1442,12953264182),(1443,10268180534),(1444,824251650742419480),(1445,4295409688),(1446,11400380605617169367072),(1447,229251731570724),(1448,75264155684704446714396840),(1449,8053587992),(1450,2793757),(1451,227806659927749087301925576716),(1452,12147228696),(1453,9002984002601856114889),(1454,10268639284),(1455,139104597409980),(1456,8412724170455587283040),(1457,15237433991081509568534),(1458,85772175147036),(1459,106113476534302),(1460,123709555286176),(1461,8006589573650897764380),(1462,169328482099236),(1463,136905640345652),(1464,16980418748),(1465,139104663273524),(1466,262470492037476332793191841836),(1467,16040542380),(1468,76473782561670217097289904),(1469,968384434159108228),(1470,139104999710901),(1471,139104999874621),(1472,9076901584935490994326),(1473,3088693),(1474,1139494272232570904),(1475,139104999612573),(1476,1139529467276443796),(1477,10268098612),(1478,85772175065116),(1479,574473094970082794893887996036),(1480,3416373),(1481,92919001186358),(1482,16980222140),(1483,154485410668594),(1484,2793781),(1485,3136315825087154921508),(1486,32644834507279763442909252),(1487,31435797993682746101760036),(1488,12819292332),(1489,139104932921560),(1490,6641553030194527731764),(1491,7895931627206777421888),(1492,725165861937872926),(1493,16980082797),(1494,9298185943824139755625),(1495,123709353615513),(1496,3383655),(1497,139102919475354),(1498,186922681532467),(1499,16980287676),(1500,1013428677374107801),(1501,1071984268623323333),(1502,16510787774),(1503,279253417023799318),(1504,3121461),(1505,136903560208470),(1506,1121512861085368344),(1507,74357940935341591244529842),(1508,136899398647832),(1509,169330361204789),(1510,9187586568371679437001),(1511,711652310518341665),(1512,16980558062),(1513,31240779577655527425639675988981227375052806209540),(1514,136902151143476),(1515,15503556767),(1516,12618036865012607426579),(1517,1126020317460029597),(1518,1396149973036736550),(1519,139100905914525),(1520,75566866777478066511241399),(1521,3514711),(1522,2810167),(1523,76473634987712128990462130),(1524,1531277205324840989),(1525,16510787822),(1526,8412616123095850721344),(1527,136903560536150),(1528,869299193499615293),(1529,7221141998022214130081459254108258),(1530,1400671166997774358),(1531,9298230997419579539660),(1532,16845750444),(1533,26297162157928486757777430),(1534,238046415101960),(1535,12544240884268099321929),(1536,8412616103304641421340),(1537,1697907642758242340),(1538,9334921792243591536797),(1539,130857723297873),(1540,9298230997419579277484),(1541,7010605009111549714582),(1542,8412616116498780954676),(1543,8412616117598292582454),(1544,1040433780048076967),(1545,6936818032816711508108),(1546,9076897086833086128275),(1547,7084401004151520624668),(1548,120410617405597),(1549,16510730459),(1550,267426484283635819374929559620),(1551,1481701871268839432),(1552,31435023117832310411698184),(1553,756683907134595081),(1554,9335097462319832473764),(1555,864776896871931929),(1556,2793753),(1557,1108005919353659527),(1558,3210116313280386695193),(1559,881501563393400308432514744324),(1560,187468880224278),(1561,3394583760613008416790),(1562,27808430166941764950343688),(1563,31435797993673398306619428),(1564,1040437078246555702),(1565,139104731644094),(1566,11437274089914821238809),(1567,1396220891536605206),(1568,6715326459403781218327),(1569,1261048029985841157),(1570,12101951365465422479368),(1571,8560320698775009263749),(1572,1540278906014556182),(1573,1031443076219117701),(1574,135255903658143),(1575,1108004270019092630),(1576,7084252354570109820981),(1577,1400667318371532822),(1578,1121515617717125216),(1579,170978085085234),(1580,9335174021313602404500),(1581,9002984003701568995476),(1582,13134568226422339821604),(1583,130857454641328),(1584,124825649627337670324174870),(1585,1531292598621872157),(1586,1531292598487629853),(1587,15101173920),(1588,15348159487672958091272),(1589,1108005919353659590),(1590,972895730301067411),(1591,16778797239),(1592,137453383458999),(1593,423388948346871830),(1594,1013428677374386321),(1595,9334737096270760042515),(1596,8781695141208258961583),(1597,13208620918393929523298),(1598,3394592769464886411286),(1599,3800443658184346378262),(1600,2924825),(1601,123709555335328),(1602,1121524414547656776),(1603,9150598488138068525208),(1604,9076843046387409543207),(1605,1139538264443338948),(1606,1697908742404227094),(1607,75564874335441879278280861),(1608,1108009217821417622),(1609,137455396937882),(1610,135255903985854),(1611,1071982620496699568),(1612,15973408927),(1613,134706147893431),(1614,108202919607636519171989542),(1615,7010550965916021211281),(1616,62871706577752443885592712),(1617,1071984269764190384),(1618,13208364209916567396390),(1619,8301827554674377588872),(1620,16980041887),(1621,13208332683068834390054),(1622,31133234447846165530992665),(1623,9335178535359932571845),(1624,16510337196),(1625,16980582588),(1626,9297978755151536250903),(1627,135251608567967),(1628,11437373174605322436639),(1629,3210012724991399206943),(1630,3210026235790281318431),(1631,1040457420756091049),(1632,108202919607636519910301769),(1633,127008962437289),(1634,262468981064678267941168398340),(1635,154487558414404),(1636,3394583752916427022344),(1637,1878047778421571637),(1638,16980558014),(1639,14647012062339038109700),(1640,9261373529272213880982),(1641,9224218816401206665373),(1642,1126020317795573917),(1643,1139531116677685405),(1644,968373436358566035),(1645,9150454357554480742416),(1646,1396163717401862163),(1647,1396149973036507155),(1648,16980304062),(1649,9335178535360133603501),(1650,126035018155287723565793317),(1651,106115690315806),(1652,1261025489930362899),(1653,13909236883231651323929),(1654,27808430076882417256488985),(1655,139104597016763),(1656,7010483411371250819207),(1657,139102650900639),(1658,139105000128717),(1659,972895731106570441),(1660,981897982156210240),(1661,869298093987987615),(1662,53199119357155448965939336),(1663,11437260579116744433689),(1664,869298093987987519),(1665,139104597016749),(1666,869298093987979421),(1667,37480722203628425615786021),(1668,127008023158985),(1669,1108003720128962710),(1670,108202919607636520111628361),(1671,4783975407861244568791948342856168318983135257),(1672,9298127387684947132540),(1673,1261055728110739464),(1674,13208337187768711176199),(1675,841831266974935055394060419076),(1676,108202698242201286787850313),(1677,207260089524232),(1678,4464580457792821968904),(1679,1026940575633997924),(1680,139102650818719),(1681,127558852673712),(1682,13134568226422474448964),(1683,9335151503865019818162),(1684,107598235323386772811522116),(1685,1892542),(1686,134702322122836),(1687,127008761372873),(1688,1134975279442591768),(1689,881489781753752353368714264644),(1690,169331434889252),(1691,99135754568056224505602065),(1692,12617996332616565071891),(1693,36573843245363280944029721),(1694,138551350992993),(1695,9298285048309339881502),(1696,11437229051169768464409),(1697,16980558031),(1698,9076653868811560337447),(1699,8043748802220925706372),(1700,1107991623957446816),(1701,1139520661719793694),(1702,8560262138234951237713),(1703,9076843046387410460847),(1704,981902380337037398),(1705,70126147096801536703266948),(1706,8560302678878136615108),(1707,262472306053458110236139733022),(1708,1108003720128938134),(1709,16510361772),(1710,2109610781212800197153784948989960),(1711,135255903707313),(1712,99135754586070623149162501),(1713,9335183041156771053688),(1714,869299194304913553),(1715,12618036865013211799574),(1716,76473634987715428330553532),(1717,5030428807029197617494281119072281),(1718,7563957791726800871560),(1719,1117012568382709880),(1720,8560302678878136598664),(1721,139102650802335),(1722,1108005919286411414),(1723,123709018349725),(1724,1108003719121911955),(1725,8412697195593711812805),(1726,9261373541367982907558),(1727,16712122599),(1728,1108016365787996358),(1729,135251675676831),(1730,1107989424329973917),(1731,19647073881740212246355976),(1732,136903627808916),(1733,12953534641),(1734,869283249305419806),(1735,139101174489269),(1736,120410953269398),(1737,1108003719926571031),(1738,9297978721614351212598),(1739,15385071003414905503812),(1740,1396163716931960851),(1741,187468410437640),(1742,8560262142083443769477),(1743,139103590424749),(1744,73752444949314404689027219),(1745,972895730502393991),(1746,65289927286993155009855620),(1747,4464580491881843695638),(1748,137455463809199),(1749,16980287693),(1750,136903627808903),(1751,137455463686303),(1752,53198639737299335484866695),(1753,136905574121688),(1754,76473782561659220706082997),(1755,7895918079571503816727),(1756,11437274089915626545177),(1757,1067478469435760772),(1758,4706088535477877643381044008779910),(1759,11437445232199360462895),(1760,11437445226701466550279),(1761,3456759802610970293228846808983953707041439748),(1762,201218077605927),(1763,1062977070912110768),(1764,15385039467770274086965),(1765,1108012517094400198),(1766,1531279404817883141),(1767,11364333897565130383413),(1768,16980590821),(1769,14020088505352483135548),(1770,15503728817),(1771,2924853),(1772,1044961021591658672),(1773,337597496863913006610388781924382854545558),(1774,98964368818228),(1775,138549740380257),(1776,9076770979996205768857),(1777,136350717157473),(1778,1035937876733272169),(1779,604183655802242451499356684420),(1780,9003056068993060610221),(1781,9003074085041173471396),(1782,138549740183617),(1783,1531279404817883209),(1784,123709353623705),(1785,1098997070630109253),(1786,1139529467276443844),(1787,16980582590),(1788,31435871794169839822118948),(1789,106115020161148),(1790,1126035162276544687),(1791,1062977070509400240),(1792,123709488177312),(1793,186923352809557),(1794,12617964804669589348377),(1795,8560320698224448217257),(1796,3088695),(1797,23958855784),(1798,2213848007115335213078),(1799,19647258416744839222861846),(1800,1139534415213011140),(1801,1098997070630109317),(1802,1121515068766961797),(1803,1139547610493419735),(1804,15101263905),(1805,3394583752916427022358),(1806,3579051193653321211926),(1807,123709555220633),(1808,824256599485046934),(1809,1261061226339966998),(1810,136904298799264),(1811,16711950537),(1812,1531277205324726301),(1813,586853704731496090487578239174),(1814,187470759501874),(1815,29319587441475446460792861),(1816,1556655),(1817,1581231),(1818,855780147206545558),(1819,2150158273491421285300415744196626),(1820,106113073053720),(1821,1013427028241064089),(1822,12617982821817683009561),(1823,981901280825409620),(1824,3210102802479961022486),(1825,169328817692725),(1826,6715326496793754263686),(1827,15101255881),(1828,23019331688),(1829,591805464962424588981524570308),(1830,972894630990553221),(1831,16980025501),(1832,4464598511778850947140),(1833,1071984270166999238),(1834,123709555220637),(1835,2287643992258695651353),(1836,15100805265),(1837,127558852591782),(1838,229253879316548),(1839,138003206561927),(1840,887308094182588581),(1841,124808865546388),(1842,1040457421293019305),(1843,2048231),(1844,1013416031648350367),(1845,981897982155882520),(1846,1695934),(1847,139102919516314),(1848,1728702),(1849,1387177409069375541),(1850,1013429776953188487),(1851,169337474687026),(1852,1067452079008948356),(1853,139104060186781),(1854,292764215905869849),(1855,10330469432297236119560),(1856,36573843357968116377640985),(1857,103374594981762692249214998),(1858,1121530463204942039),(1859,139105000169660),(1860,10330568530181138620424),(1861,15237433991081979469849),(1862,136905573990601),(1863,139102516682909),(1864,9335151507164830122148),(1865,8486529194685113376822),(1866,15975272215088604815391),(1867,1121530463204991192),(1868,4949482416688578056024804088381572),(1869,9076770979996205637767),(1870,123709554942109),(1871,2040039),(1872,22817710147),(1873,262463237744553761983627837444),(1874,1139548161054335150),(1875,9335025395928627650713),(1876,626472924513715980811563065492),(1877,1139541011276013700),(1878,10330505461644010897425),(1879,1261024940040331286),(1880,120411020517574),(1881,1139528917520195737),(1882,8560262141533687939208),(1883,13909236889828251287559),(1884,16980582638),(1885,1400671166997897238),(1886,28412966877252667945951263),(1887,312047773396463397028901846949616248358679174914818052),(1888,136904768757973),(1889,544992731664162838),(1890,3468379745757912367129),(1891,1008926177124515936),(1892,107598235323386772274618404),(1893,954875284611965093),(1894,9298203975272059240620),(1895,262470492037476332790507159556),(1896,15101239497),(1897,16980303935),(1898,1139538264174731440),(1899,1261023840260202504),(1900,16980082861),(1901,16980435134),(1902,1026932878649892999),(1903,1556591),(1904,1067469673342738564),(1905,7121298999746992775313),(1906,1139510773430009884),(1907,123708548309145),(1908,229251865813028),(1909,93698872323617310477033496),(1910,1031441426750709908),(1911,118761685704851),(1912,1013427027637182621),(1913,9335097462319765594288),(1914,9187586568371679535305),(1915,136904768659657),(1916,227056332455986),(1917,1013428127618572441),(1918,1013427028107010208),(1919,123709353959584),(1920,71939646596761015184359593),(1921,3468379745758583447577),(1922,864795044384989340),(1923,8560329705974398263431),(1924,119687567288493311217205314),(1925,17614096571487847391846150224063021060),(1926,117111478493317),(1927,11437373172956055117849),(1928,127007083511974),(1929,16778715295),(1930,9334953321283770163254),(1931,1261024939771830280),(1932,1261038134381240345),(1933,10330316306611169271816),(1934,75264118746180303827091656),(1935,127558852845766),(1936,1035941177416278183),(1937,137454927274174),(1938,32040297616812779986280454),(1939,604186074354943536044875022504),(1940,12617996332616565317651),(1941,15504023750),(1942,119687567270473414545522717),(1943,1139536056761630750),(1944,1387199398966370354),(1945,1139536613296603300),(1946,1139529467410686085),(1947,15237474523479968129046),(1948,59485062437019034444379789088444694532),(1949,1108020213004820630),(1950,1387247788820561973),(1951,1035941177416278159),(1952,68009198643308840133836824),(1953,851246857006260274),(1954,1480779323962796200050553404915721),(1955,105561438584896),(1956,564560506826501707421557760064),(1957,1008874492694806558),(1958,8301759998481479745564),(1959,1139536056761712694),(1960,15089733919010300411908),(1961,16980099260),(1962,74961296977421648653975576),(1963,8264699843608314503222),(1964,9261364533069216522436),(1965,9113790580479540109508),(1966,16980435119),(1967,1099008066954502340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2022584c00b11c9 0xf7c6ab4f6187b2 0x22944f34f6396ea 0x2c00888cc914b) (w 0x3d9e5d087869ecb 0x230a7b4ce59121d 0x39d40058f6b8022 0x23427b6c5290a3e)) (q (w 0x3dbe0058011001e 0x253200ac015125d 0x30e47a44f718f1e 0x3d2646f8af09873) (w 0x1fe27b9c78f13cd 0x3ada7bac55b1672 0x13d42464eb78606 0x21ec6b34f7789f2))) (q (q (w 0x1ec3468d7090f7 0x341436683ae9ae3 0x3de61f882fb0f12 0x2c26008800f1611) (w 0x3dee2b88555190d 0x3df611886b10c61 0x8c47bfc6b10c65 0x3a544714f818d02)) (q (w 0x3e1629f8f749f07 0x3e1e00580111121 0x32da7c4c5ab1c3d 0xffc7184f8b9b5e) (w 0xa2a7c7c3c71f1b 0xc3c5124f9187fe 0x1b645e8470d8e1a 0x1d5c3be877f0dfa)))) (q (q (q (w 0x34541244f938c16 0xd341a580148493 0x33745498578869b 0x12f41ed81171972) (w 0x3c7b54a939aae 0xe6c4044f6b8016 0xe8c4a94f958726 0x16ac03d8a049f2f)) (q (w 0x33343698ea49f33 0xf1a7cdc73717a2 0x1d5c7cd4f9d8d9a 0x3e7e35686329f37) (w 0x2a4a7d0c45f0af1 0x2c3a7d1c5f10bde 0x3e9e4dc8fa58b56 0x189a6b8c5ab1ae1))) (q (q (w 0xffc71a4fa98c26 0x1cdc1ff8dfc9c6b 0x18242d58f149bfb 0x2ea47a689649f57) (w 0x3d365ef877e9753 0x1d8c0e0869f1261 0x2f7c76c4fad865e 0x1a346ff4faf9742)) (q (w 0x3ece1028b8c9f63 0x3ed61fd8faf12c9 0x3ede58a8e4f12b1 0x3e127dccf8f1625) (w 0xd744f44fbb8bf2 0x3a0629f8e809f7b 0x1e4400a8b591f7a 0xc2dd8d5709f2))))) (q (q (q (q (w 0x3ef25accf850bc2 0x3efe00a89330d3e 0x2ce45538d0f00c9 0x235c47088290fb6) (w 0x45c3a288e311b2 0x3f0e3c889349f83 0x3f044a08f550416 0x1d0c2b885551f7e)) (q (w 0x3f044944fbf8006 0xc5ac8fbf12ae 0x236426c8e5c96b3 0x13e47dfc74513fa) (w 0x28044a68fc59d02 0x3e142dd853f16b2 0x7346ab4b598006 0x3a040868ec309f2))) (q (q (w 0x17942f18a01129a 0xc7c285bb16b2 0x2d647dc897696b3 0x14fc7e289229f8f) (w 0x248e3b18f850b76 0x13e47408fb91255 0x3f1c49185e31aae 0x2d640018f850b76)) (q (w 0x1a7c4f449239f76 0x3f165ac8b151266 0x3efa7e3c4d913d9 0x1d8c7dd85bb0a7e) (w 0x15727dfc5f11f0a 0x6f44a18fc98876 0x20a459c8aa71f46 0x1d1447188d911ae)))) (q (q (q (w 0x3efc2f18fc1126a 0x2d6458a89231f8a 0xc7dd8f850a7e 0x34c43c88fbc9247) (w 0x248c09f89b11dca 0x17947dc8a0096b3 0x2d667c2897716b2 0x355a698c3631395)) (q (w 0x3e142dd853f1f8e 0x2bba7dfcfbb0006 0x393c4e54fc58f22 0x10d42464e4f86c6) (w 0x393c4b2860916d6 0x15e408c81130f3e 0x235c4708aa710a6 0x3f1425b88850e8a))) (q (q (w 0x2ea47df84f909ea 0xc7dd8f850a7e 0x26ca5accb591246 0x3ee44b94b6b9bf6) (w 0x17946fdc3631396 0x2d664918f8516b2 0x27a2727c7911419 0x3f144914fbf8f22)) (q (w 0x3f2e5c589229f8f 0x15740de843b1381 0x2a9c4a985e31f46 0x235c5c388291672) (w 0x1d143ab88e311b2 0x3e1429f89cb16d6 0x396448b4b6b86c6 0x3f1c5b58fca9f47)))))) (q (q (q (q (q (w 0x3eec001892316b2 0x2d663c889789247 0x355a491c34d1245 0x16ec2eb85e11f82) (w 0x2dae74084f91f0a 0x238c3ed81cb1571 0x276c64389310e8a 0x15c42aa8931013a)) (q (w 0x27649189d10e86 0x2727e0c791139d 0x28c05e4fc79f8a 0x3e142fc89da9f97) (w 0x115c7cc4fcd9246 0x2a9c7338579143a 0x25d408b874511ae 0x3f3e4d7853f03f6))) (q (q (w 0x25d27e8c369139d 0x359c56a80fb1c6a 0x14fc7ae89df143a 0x2f7c7c94fd393aa) (w 0x2a4c21a855c9f27 0x3f562f1853f0b76 0x3ddc21684330c6d 0x100c4e889551faa)) (q (w 0x236459c88e31052 0x235c55388e110a6 0x26bc2fb8fd10e8a 0x3f3c30485ab13aa) (w 0x3e147e389e70eae 0x3e4c4918fcd013a 0x1d1446b8aa71fa6 0x3f347e786090b56)))) (q (q (q (w 0x2747e389e70eae 0x1a7c4e7409d9246 0x321c0fb820b12ea 0x1d0c2b885551262) (w 0x17944aa8fbb13b6 0x3f0231bc9231f0a 0x2744e6863706a6 0x2ce411f43539246)) (q (w 0x22941ab8fac8c6f 0x2744e6835313ce 0x17a04ec923135e 0x74c219843b0072) (w 0x50c0328579028a 0x22246ab87bd020e 0x15742f085d70b76 0x94c53843538a7e))) (q (q (w 0xc0437b8e210c86 0xd44506839f0642 0x17c42bc898501f6 0x2ec41a984f909fe) (w 0x1f6c3da8b39154e 0x238c46c88d713ea 0x14fc4a0874516d6 0x175c4df8a27013a)) (q (w 0xe9c7b148a59f0a 0x22941b489be9247 0x175c7278f850bae 0xbc414548a59f0a) (w 0x1a3413d8b6b85ca 0x33741bf87ca9c9f 0xc8c2ae801f0f4a 0x238429f8eb70606))))) (q (q (q (q (w 0x2ce447187b51052 0x1921bfc7e311b2 0x27f23f1cd0f021a 0x157426c85bb1eae) (w 0x235c55387e30a7e 0x20a43ed88d91672 0x289c3a288e111c6 0x3d5e0838eae9a1f)) (q (w 0x2a9c3f18d0f1e96 0x238441487db1672 0x1d1447188d911ae 0x3e147dd8a271282) (w 0xe4c75f4d0f914a 0x184c3d283070642 0x3d2e59c855d0876 0x27d27b1c15f0515))) (q (q (w 0x3eec7bbc9bf06ae 0x13642ae4fad9a1e 0x3f362dd8d571f8f 0x12dc445837f110d) (w 0x2ce429f85bb1f9a 0xda4506437f91b2 0x8641bf8915110f 0x238c4148303027e)) (q (w 0x3f3c56d88869f9f 0x1d1418188e30f6a 0x343c7dd89bf1f5a 0x229604e8f85114a) (w 0x27a40fb83f11bb5 0x25e2687c97712ae 0x321c6edc1f70416 0x1d0c2b885551f5b)))) (q (q (q (w 0xd444ac4fbb914a 0x15e407d8d0f1f76 0x15c42aa88d7154e 0x13e400a87430a7e) (w 0x3e142dd85e11aae 0x1e443a288a50bee 0x10743b8826e9a1f 0x343e04e8f851a1e)) (q (w 0xc1405b82910755 0xc9c41787f303de 0x7444581490646 0x140425b801b003e) (w 0x2ce47e6855d09ea 0x23643ed87b50f8e 0x14fc3a28a4b11c6 0x22942fb809d1f0a))) (q (q (w 0x7be5c2894c816f 0x1fec3e6824d0585 0x190c20584050736 0x140427f8885060a) (w 0xc8c69a832709f2 0x44fe85e70292 0x292c26c801b003e 0x2ec4750855d016e)) (q (w 0x235c3ed87b51672 0x7bc3a288e311b2 0x3e142dd853f1a1e 0x645285f7013a) (w 0x292a05bcb491265 0x2a9c03283531f92 0x235c28d87db1672 0x1d1408388e311b2))))))) (q (q (q (q (q (q (w 0x22942fb8f850a7e 0x1e4405b424d8be2 0xa4600a8001049a 0x253466683fb1f5d) (w 0x24a4499873b0522 0x25da000c001049a 0x1d5c3d08c6f0402 0x93664385f715da)) (q (w 0x1b144fc8ca91515 0xf4c64387890426 0x20c16c80ad081a 0x56c0c08297011e) (w 0x190c3d287c30fbe 0x390c19386f7003e 0x100c1ce8adb03be 0x15e40858101049a))) (q (q (w 0x15746ab84f909fe 0x2ce45538bb11d42 0x235c42087b50fd6 0x7bc3a288e311b2) (w 0x1d0c29f85710aaa 0x5e445285f70b76 0x42f185e5013a 0xa9c49a40ad9f0a)) (q (w 0x3b0a0f7c933129a 0x2bc2148c107039a 0x250c4a28f4b08ca 0x6f43da8bb11cce) (w 0x1d1447188d911ae 0x1cec3ab8bd10d82 0x24cc4a681ef10b6 0x2b42f882910432)))) (q (q (q (w 0x14fc00085e50bc6 0x604e8f850b76 0x2b6107820512b1 0x1e440f7cb470001) (w 0xeae78a8a008587 0x11747c98f5d13f1 0x14444f783ab091a 0x2804304860b0b56)) (q (w 0x1d1447088530586 0xeae45280011f66 0x3d42205c1151f41 0x102c2ae8321086a) (w 0x8642f884bd0a7e 0x33341fd8f928817 0xb0c1ab873b1396 0x22940008fb30756))) (q (q (w 0x2d0a161c001171a 0xeae00088a5041e 0x4fc4b9840b1f4d 0x2ce447187b5073a) (w 0x1d1446b8aa711b2 0x13fc3218a8e896f 0x17dc4c88d5709f2 0x13fe0fd813f0432)) (q (w 0x103416c8357121d 0x211c1c78b7507ba 0x12dc27f85f10816 0xc9c37b8305003e) (w 0x2ce45538bb115b6 0x236446b88410f6a 0xe744f6874511c6 0x72c0fd820d0756))))) (q (q (q (q (w 0x86445285bb0a7e 0x179404e8001027e 0xeae7c282c30bc6 0x26c41eecca912e5) (w 0x32a425b440b9396 0x280225bc9cb1362 0x27b425b83571f56 0x17942f183ab03de)) (q (w 0x16ec29f80010586 0x6452809d1f0a 0x238c3da87710641 0x27400087450606) (w 0x3f1c4fe41ef9f0a 0x16ec0f7837f0be2 0x14fc45285f71f0a 0x236459c832f0006))) (q (q (w 0x7be04e80010e8a 0x1fd4467861d0455 0x1f2c3d6879f10c6 0x7c1cb817d074a) (w 0x17945b683210aba 0x23843da8b3903de 0xc47188d911ae 0xcbc3a28eb70606)) (q (w 0x16ec29f809d0002 0xfcc14540019f0a 0x38e449a409d87f2 0x7be1a68fbc82fb) (w 0x2734161c351139d 0x255a0f7c01503de 0x105420b8b351a0a 0x30e4508437f86a2)))) (q (q (q (w 0x6c30d8bd306fe 0x41c0e5814901be 0x115c5a581010216 0x10621bfc53f0aea) (w 0x28041d5c3c305f6 0xfce673835112ae 0x19ec21d8bd31421 0xfe6503853f1676)) (q (w 0x1e40a481e91221 0x281c1fc84a900aa 0x38dc22b837f07e6 0x3a842ae8575085a) (w 0x4043ed8b39154e 0x236446b81070216 0x2d2c3a28da711c6 0x17342eb85d90baa))) (q (q (w 0x54000853f1f0a 0x15543a185710b66 0x369a1bfc7950bee 0xeac4a643f3821a) (w 0x24ac0fa80150f1e 0x24d429f8be91252 0x20a459c81171dd6 0x1d1447188d91b4e)) (q (w 0x1e541f9893502fa 0x1e0a1bfc00106fe 0xfe624083ab8a12 0x12a220bc6b510b9) (w 0x1b347a644b78d1a 0x302c6c544ff8db2 0x2fa44a983c30832 0xfc429f878f1396)))))) (q (q (q (q (q (w 0x2ce44d9897303f2 0x369c46c80fb022e 0x41bf8b470e8a 0x18741be88ce83f3) (w 0xda41bf45018f5a 0x1d5c67a41f983f2 0xc844d685008a37 0x3d1c280c55d0646)) (q (w 0x369c3da8b390226 0xc0c47188d911ae 0x3edc4e787451d6e 0x3e142eb85d91432) (w 0x429f8b4703f2 0x7e61bf813f0432 0xa2c65283131a89 0x3b6c36086cd1386))) (q (q (w 0x105c4e08ba10236 0x7e21bfc73b037a 0xfcc0be41f98f2a 0x30ea0f7c00103de) (w 0x10fa2ddc7370da6 0xf1c3be45e782ba 0x7ba3e5c7270f43 0x271c4bb41ef95de)) (q (w 0x15c44998957020e 0x3d745e989f88fbf 0x15740a483c70036 0x178c2e981df0efa) (w 0x28043ab8ee50e4e 0x15d401f841f1266 0x1e440e047f38a7e 0x1fcc2ad47fb820e)))) (q (q (q (w 0x369c1a687910a7e 0x236459c88e30fb6 0x1fce3a288d7154e 0x369c3f987fb1261) (w 0x25323f9c1ef0002 0x45c49587911f72 0x1fcc1f989311b4e 0x37ea3f9c1ef0002)) (q (w 0x1e446d38b8b022e 0x1fee00081ef0fe6 0x20be299868d0dd9 0x1572431cb8b0fe5) (w 0x22162e9853f1c6e 0x27544428f9312a9 0x182471a85750b56 0x235c0fd8b39154e))) (q (q (w 0x44c3a2897511b2 0x369c07d8863022e 0x3e143fd89db13ce 0x1fcc09f82190f22) (w 0x7e4000853f03de 0x26fc1a88a0c83df 0x1fee00f8a2e8fe7 0x10f453783010a01)) (q (w 0x218e513826d0d0e 0x1e40a481e71239 0x10b443184a900aa 0x399453748638aba) (w 0x290c22e843314e2 0xff43f9879110c6 0x15742ba898508ae 0x3ec083810b0202))))) (q (q (q (q (w 0x1f6c3da8b39154e 0x236446b8da713ea 0x1d147ba83f311c6 0x15c42aa85b31282) (w 0x7bc00087430a7e 0x86a431c1f9137e 0x1dac2e888cf0c3a 0x156c2ae8575003e)) (q (w 0x86e5b6832118ca 0x1fea443c887137d 0x15742ad83230a02 0x7e47bb88628ff7) (w 0xe6c111831e9117 0x27b61c98808914b 0x11742de87ad0439 0x14043fd8e37003e))) (q (q (w 0x44c2ad855d16da 0xfc3c8888b0606 0x1ed459c8aa70aea 0x369c47188d911ae) (w 0x289c43188870e8a 0x7bc0fc80010a7e 0x25dc6738ab6843b 0x2562431c9e912ae)) (q (w 0x155443183511f5a 0xd444f748638ae2 0x40471b8863140e 0x31942e880b7020e) (w 0x15742ad841f0e86 0x3ec3a288d91672 0x5429f80011b4e 0x41c1264863843a)))) (q (q (q (w 0x15544318571016e 0x540008da70e86 0x39242ba40b7843a 0x2de000853f016e) (w 0xebc0af82e10831 0x1fec442855a82bf 0x38d40af892918ca 0x25c477585750386)) (q (w 0x1ed459c8aa71256 0x3ec08b81131052 0x369c47188d911ae 0x1d1475b8003126a) (w 0x2dc19783f30606 0x7bc0fc80010a7e 0x2e8466640b7802a 0x94c322894482bf))) (q (q (w 0x46c1a386c10486 0x1bdc180873b1742 0x2dc44a1424d882e 0x3a8419085010722) (w 0x396a20bc94d0ab6 0x118c4a282530cf6 0x24ec00f87a510b6 0xe742e98885064e)) (q (w 0x31dc20b824d1252 0x3ec00a8933129a 0x3a845d888e30f6a 0x15d43c8803f08ae) (w 0x46d388d7154e 0x14fc2ae855b09b2 0x2dc3a288d91672 0x1d0c3ef424d83de)))))))) (q (q (q (q (q (q (q (w 0x2f4c1bb89f8882f 0x27bc0a4801f00aa 0x174c44281df064e 0x15c42aa8417073a) (w 0x238c3da87db0e86 0x15d401f84571d42 0x156c26c88d7154e 0x2ce429f855d085a)) (q (w 0x369c080874511b2 0x9b413584a686ef 0x293c1808f6d1c42 0x15742168ea10ff6) (w 0x1e2c7328a8a882f 0x105c241845d0fbf 0x7dc1fe81c302c2 0x157422b896f1322))) (q (q (w 0x19144c444178a7e 0xd1c360824304a6 0xc0439d8ba10236 0x2ec43fd86b50dee) (w 0x399479747fb9d42 0x1fec22e84331312 0x105c654894f10ba 0x238c3da80fb002a)) (q (w 0x15d43c8803f08ae 0x14fc2ae88d7154e 0x41c3a288d91672 0x9341bb8da70202) (w 0x40f7821d016e 0x94c5348a46882f 0x10341e9834704da 0x1eec404805f05b2)))) (q (q (q (w 0x1e8c3d58bd3071e 0x52400f805501be 0x77c1808305064e 0x2b6c1ce85d3110a) (w 0x4041bb873b082e 0x157426c842d049a 0x1d0c2b885550ab6 0x210407d8015043a)) (q (w 0x3a8447187b50fb6 0xfc22b88d91672 0x1d1446b8aa70aea 0x7bc05b8da70a7e) (w 0x1e4405b40158002 0x37e71a8f9280bf 0x7dc07d805f129a 0x1ed41818adb1252))) (q (q (w 0x24ac10e874511c6 0x7bc05b8da7022e 0x56000801507e6 0x3d747c9405f968e) (w 0x2ce4553821a816f 0x238c46c88d70f6a 0x14fc02f83030e8a 0x8640f781f90002)) (q (w 0x18e202fc015027e 0x157400f82950a02 0x2ce45b683210ab6 0x236446b81130f6a) (w 0x1d1475b8da711c6 0x14fc02f8b470606 0x4fc10c81ef0002 0xdfc4a9405f802a))))) (q (q (q (q (w 0x19641288bde83f3 0x1c8c337861715f6 0x37c4a9421b8e6e 0x1b9a126c9cb12e6) (w 0xdde33a86c505e2 0x13f440482d90171 0x216c1c7806109e6 0x1eac3d28a2f0f76)) (q (w 0xc14193801f0f46 0x2b6c1ce85d3110a 0x102c4a9890b0222 0x156c26c803f0432) (w 0x3002030c53f0aba 0x1ed44b78f3d1ae2 0x14fc2ae842d11c6 0x8143a288d91672))) (q (q (w 0xb646b8891686ff 0xe3c40483d7081a 0x7c3d587a5145e 0xc1419380051c6e) (w 0x2b6c1ce85d3060e 0x814106806106fe 0x210409f82190396 0xfc47187c70f6a)) (q (w 0x1574216855b0f22 0x1d1446c8b390a7e 0xdfe0078f86800b 0x272c5d880fb03f1) (w 0x369c3a288d70f22 0x12920fcc05f0002 0x26e403b85350b56 0x5e40e7888500c2)))) (q (q (q (w 0x26c4205811103f2 0x1f1c3da813f0432 0x156c3c8845711c6 0x236459c855d085a) (w 0x1d1446b8aa70aea 0x17c0008da70a7e 0x1860f7821d002a 0xd5c03bc00f1ec9)) (q (w 0x1fc41ab89ee83f3 0x105e3ef8a0087af 0x255c607821b13f1 0x120c22e841706ae) (w 0x14fc2ae845707ae 0xc1c71b83d68437 0x18410d8adb0ba6 0x1ed409f8219000a))) (q (q (w 0x2a9c2ba879111c6 0x540008da711ae 0x14fc2ae855b043a 0x17c3a288d91672) (w 0xe6c31c400583de 0xc842808061803e 0x14181811316da 0xfc3c8855b0aba)) (q (w 0x1ed459c8aa70aea 0x369c47188d911ae 0x4fc10c805f0e8a 0x429f81ef002a) (w 0x1615c824a8003 0x20ba00ac4350921 0xfe17d868d1c96 0x3c2a02fc11f0bcd)))))) (q (q (q (q (q (w 0x10cc03241ef886a 0x184c3b042198aba 0x182a10dca9d1672 0x302c145421d8a46) (w 0x2aa42ba424b813a 0x1c8c7ac43d788ba 0x105e6e886810d5a 0x27ea252c2950455)) (q (w 0xd3600089e1069a 0x1a7c52d801b017d 0xc2c3ca855d028a 0x1f6c59c885f154e) (w 0x235c0868e811052 0x251c50988e311b2 0x14fc1b1835d0e8a 0x28cc34b84bb0d32))) (q (q (w 0xd3400089e1138a 0xfcc1b18946817f 0x27144f0834d017e 0x3be446b40bf8002) (w 0x29221a6c3030e8a 0x33044a3842d1ae2 0x2ec4542869f0aba 0x235c733898b1672)) (q (w 0x2a443ab8ca911b2 0x1e543c8874514e6 0x27ec4e286970d2a 0x429f80bf069a) (w 0x17941d4887287e7 0xfcc50944bb98ca 0x2fc1a689fb06a2 0x629f8001138a)))) (q (q (q (w 0x28745788b2d1acd 0x129a05fc48313be 0x18dc5ff434d885a 0x13f626c89fc87e7) (w 0x178c21c808116ad 0x179e1188c248a03 0x47e08f81231471 0x1572091c6c90cad)) (q (w 0x2fe466946379b36 0x1b4c6be46978516 0x94439b867b1bfa 0x3a2472e87d484a3) (w 0x1a66219853f00ba 0x2ae23ddc2091211 0x14fc2ae87c79852 0x1fc61518bf88fbf))) (q (q (w 0x319217cc2f91249 0x21760ef87fb9862 0x252c63281df0f8d 0x30ca3e3c96d0a7e) (w 0x218e4a5896d03be 0x21ce2ec8b8712d9 0x21ee29f887b17fd 0x2ce43ec8be300c9)) (q (w 0x18c2442c825104e 0xa2a445c6ad0d02 0xa243d649718d76 0x213a517ca97097a) (w 0x14fc22e848d1cba 0x12343608c069467 0xcd2525c45d1a1a 0x20b47024a5b904a))))) (q (q (q (q (w 0x1f645f18143028a 0x77c3ef482d821a 0x18c40178ee0951f 0x91c440402f8c6a) (w 0x209c66f488188ca 0x30ca55bc7ad105a 0x2aa46b34b2d8bae 0x2aa64ea89df143a)) (q (w 0x2e7c2ae80191b35 0x12f43de8ab70876 0x220430985e11112 0xce259ac53f021a) (w 0x20b455b8041104e 0x27f43df81df185a 0x14fc21c843b097a 0x3a744c747bf821a))) (q (q (w 0x16d43dd89250d32 0x29dc2b88555149a 0x1a66000894b0f8e 0xa8c1728bf91ccd) (w 0x1a3429986c5105e 0x27f62318c2c905b 0x263c0ea83db166a 0x120c4168a89138e)) (q (w 0x15543e385d10d32 0x252c1ae8a170ae2 0x41b28a771502 0x20bc2198a4c966b) (w 0x25b45b586cd151e 0x2bec16583b5078e 0x2cd45748a950eae 0x2a044a5835d142e)))) (q (q (q (w 0xb2e000836514ee 0x32da59ac2d117bd 0x14fc1f94b3b9b06 0xd2c4ff43f38c26) (w 0x365a5a1c3650002 0xfcc11f8b478eda 0x2a2211fc4330c26 0x10ec54943f39cce)) (q (w 0x218c54785d30bc6 0x43419780030a7e 0x2aac7628c2d09f2 0x77c55c87d3154e) (w 0x29d2549c94b12da 0x19bc0174a758da2 0x293422e8a890c2e 0x115c72d8a889693))) (q (q (w 0x2ab47028d670486 0x263c3e983db154e 0x79c02e81f7028e 0x1eec34089250c12) (w 0x293434c85b51502 0x29dc29f85710aaa 0x44a587c7021a 0x263c0ea8c328d33)) (q (w 0x15c42aa82cb138e 0x43419780030a7e 0x29dc1ae8a170f8e 0x2022165c0011296) (w 0xc243e280bb05b6 0x1f5c00d801d048a 0x2ae455b8c3d1b72 0x21a428c87df110a))))))) (q (q (q (q (q (q (w 0x222440384bd0f7a 0xc29f85f11452 0xf6c0ea810d065e 0x7678185d10bc2) (w 0x2ee36682e5192d 0x824492801d1865 0x14fc2b88555190e 0x263c0ea810d14ee)) (q (w 0x764a58a170f8e 0x1ef635784410c65 0x263c1ed88810039 0x2a24165861b138e) (w 0x1f1c34c8483105a 0x29dc29f85710aaa 0x252c086835d142e 0xc3c145401d8002))) (q (q (w 0x19bc1e38c25065a 0x2a245a48f5d0c2e 0x30b4540845d0466 0x2e1c4b68a9303be) (w 0x252c2aa8a4d0eae 0x21b2165ca9515d2 0x19be3ab80bb078e 0x1d5c5c38a931502)) (q (w 0x285c00e8a950596 0x2d0c53b8b5d06ba 0xd7450b401d8002 0x1f1e00087930597) (w 0x30ca416c3f716d5 0xd8c4a5810d03d6 0x2a5429f875710e6 0x45a1801d0f8e)))) (q (q (q (w 0x21f200ec0010596 0xd9400e42cb968e 0x1f1e1b589ce803b 0xefc434c6cd1811) (w 0x21744aa4881875e 0x8fc58789d49527 0x1c043a588b713be 0x43c989db13ca)) (q (w 0x21ec1658d66847f 0x277a165c53f0c26 0x275460682cb1afe 0x277411f8db30b52) (w 0x24c408689e50e5e 0x1e4c4ed800116ba 0x174249423f93ce 0x182c72c8511121a))) (q (q (w 0x359c43f88510597 0x24323a5c53f021a 0x8240a3887b80ba 0x1f6c3a5887f8396) (w 0x277c50e8d671106 0x2d74498810d1526 0x36cc2d489d50a7e 0xd644e6823f0e3a)) (q (w 0x273c3c989db0d16 0x44f289e706d6 0x185c45b474b803a 0x273c345823f0e96) (w 0x27941ac836b139a 0x243211fc001003a 0x17428886ed05fa 0x2fc5548a330d82))))) (q (q (q (q (w 0x2794345853f13be 0x2754498810d0002 0x14443088c1c817f 0x2654376812308ae) (w 0x2f7c5b58c110d92 0x1d2e398868b076e 0x28ce1458c110245 0x1df4549c70f0eb6)) (q (w 0xbb435186b50e96 0x2a3c4aa80bf0e62 0x1a2c38d89dd181a 0x44f28359139a) (w 0x16a430d89d51262 0x1c6c3b18db31bba 0x8fc5ae89e50d16 0x2f4205fc001003a))) (q (q (w 0x1df43978bdf0d9a 0x44f2871b0eae 0x25542ec8c3285db 0x24c4086853f05da) (w 0x27944ed8359139a 0x2fc4ed81eb0002 0x411f8b5d1262 0x744f287c7003a)) (q (w 0x16a46d9401d8002 0x333211fc68f017f 0x2c5c6b342ed9d4a 0x1f1e219874b8a7e) (w 0x512554c2271735 0x1540a24aad80ae 0x2e7c18e886e956f 0x1104253431d8aba)))) (q (q (q (w 0x1f6443b8064962f 0x19640b881f154e 0x18d25a1c10d1546 0xd4a5a3c6fd0e12) (w 0x2e6456d435389f2 0x2e161818be91693 0xf645c8838f16e9 0xf6c75e4b8b87aa)) (q (w 0x3c3a5e9c5ed171b 0x17445ba4c019052 0x18742ae4c078bc2 0x20ce15c88328c3b) (w 0x252a604cf0f066e 0x32f2608c00106ae 0x2d246324c25873e 0x5343044b498606))) (q (q (w 0x27fc5a4896d040a 0x14fc00e8a95142e 0x252c608800114ee 0xfdc6054c298002) (w 0x58429188f29817 0x814633843f0c16 0x29dc102860902a2 0x25b46128001131e)) (q (w 0x285c60889ff1692 0x252c29f801d152a 0x285c3c98c290002 0x2a220a8c001152a) (w 0x2a9c5408d671986 0x50c3ea87d31b92 0x25b43dd892503ce 0x16d41cf853f10ba)))))) (q (q (q (q (q (w 0x155409f85710906 0x14b435b86ee887f 0x1b2c71088f304da 0x1e2417887130eba) (w 0x263c1fe8cb10f0e 0x1cec21f80fb020e 0x4fc241869913fe 0x9b60008a77003a)) (q (w 0xe404285190169 0x219c1c789250076 0x211c10487a50f82 0x15e464388891006) (w 0x7c56183070be2 0x2a9c3e283270642 0x17842e88b911996 0x30cc3ea87d30fae))) (q (q (w 0x271c4c781d50286 0x15c42aa885d12da 0x4fc1cf8a370a7e 0x1a8c6ff403b94ee) (w 0x25b43a882f10976 0xff44e387871962 0x41c4ff898f0e76 0x2934346803b021a)) (q (w 0x14fc2b8855504da 0x453b813f003a 0x450b8151152a 0x454a8a170f26) (w 0x2162018b528077 0x249205ac0010076 0x15544f1415183a6 0x30ca136c13f0ae2)))) (q (q (q (w 0x30d221fc5e5039a 0x25b449285e500ba 0x18240e5820b0422 0x14fc136898f020e) (w 0x15c424185b50002 0x2a8a136c555027e 0x33ec4ff85198722 0x124a34cc2fb06a2)) (q (w 0x170c0a089d30666 0x145c69b808100fe 0xea40c3818300ba 0x7d40fe896d124a) (w 0x1ed43ed86990396 0x21d442888790fd6 0x14fc2ad8b39112a 0x741368a770bae))) (q (q (w 0x121c30040818002 0x17b40eb8781186a 0x2254040898f020e 0x156c4378b39154e) (w 0x14fc1368a770bae 0xd444ff40818002 0x207c43b8c6484db 0x8044e3869912da)) (q (w 0x4fc29f85710aaa 0x121e09f8f7a8667 0x72c10587fb12d9 0xccc4c78107090e) (w 0x14ac37743338a7e 0x72c55c826c890f 0x21e43da87db0d32 0x29dc2eb853f0ab6))))) (q (q (q (q (w 0x3532136ca950666 0x30d4300845700aa 0x41c2f681d70f02 0x2a9c44a826d131e) (w 0x175c2ad886f1672 0x1a341998a770b66 0x15c42aa8081149a 0xec0008a950a7e)) (q (w 0xee00e80b5027e 0x30cc43c81a71d29 0x41c29f855b18e6 0x2d61ac803a8103) (w 0x23e2136ce25140d 0x3c7a199c9430866 0x15e44a285c388ae 0x9c6de46999ace))) (q (q (w 0x1ac42288377000e 0x32dc5b58f810462 0x1a623a8ce351816 0xccc3a880fb0ed2) (w 0x1cbc34585550906 0x24a4633839f0606 0x741ac89331692 0xcce01d836f0a7e)) (q (w 0xccc49d8af716d1 0xdbc2fb8001126a 0xddc5eb43338076 0x2e743518a4b13f2) (w 0x23e442788af0dee 0x14fc4fb8c0f1b92 0x170c4fc46998906 0x3da22e1cd670af2)))) (q (q (q (w 0x220c3ed814303ce 0x33023a8c53f0b86 0x1b046658611115e 0x1b9c216863113f2) (w 0x3e0411886b106ee 0x3ec71a8cb705e2 0x1a6438e86990ea2 0x1a661ac872f0d16)) (q (w 0x2a8c47c843300c9 0x1a64181810d0ea3 0xec1ac80030a7e 0xd4c2ad4699803a) (w 0x1f6443b8e051532 0xd4e40b881f154e 0x1a644f7810d1546 0xd64001853f073e))) (q (q (w 0x1a6601d8e25003a 0x434181853f0ea1 0x1d747338a108ea3 0x265c5078cf90f8e) (w 0x186c4428c088ed3 0x1d441d38c670ed2 0x281c4f48303021a 0xc1998e250d32)) (q (w 0x1a2c00e81a106b2 0x309449943338076 0x7449a892b016a 0x1a66199803b06de) (w 0x303a3b4c1d50285 0x1f4c6658aa70b86 0x41c0ea81430faa 0x14fc241875112ee))))))))) (q (q (q (q (q (q (q (q (w 0x38944f745c38006 0x32f4712897e8ff7 0x1fee1cf85c30ff6 0xc745088611116d) (w 0x14fc5078bed0f8e 0x10d41eb431d8906 0x28a4508822b00b6 0x1f3440484cf0fea)) (q (w 0x3c3c19b83e10486 0x186c032888516da 0xe641d3876b063a 0x434181853f0ea2) (w 0x19600e80810bc2 0x1fec4f4897904da 0xccc34c80b50006 0x8ae01d868b003a))) (q (q (w 0x24aa18ec35913d1 0x2d2449481f7184a 0x14fc49a80b51266 0x8ac01d836f003a) (w 0x1745fe88788667 0x1d444ab890f18ca 0x10321ebc0030a7e 0x61c3c380b107a6)) (q (w 0x1f6c3f586ff0292 0x16a443c8db31082 0x243c4f78c650bca 0x1a661cf872f12ae) (w 0x2ae43b5c8191545 0xe7c1eb86990ff7 0x43461943d78a7e 0x25644f485e50d33)))) (q (q (q (w 0xd640fb81ff07ae 0xf5e0e5868b0a7e 0x200e3fd8e2713dd 0x741cf80b50b86) (w 0x200a2e1c03b0d16 0x17441f085f11246 0x2ac476280650bc2 0x41c1ac89e91866)) (q (w 0xf5c2e18a0312f2 0x14fc11581cb0666 0x1962fb803b003a 0x8ae02a8457094d) (w 0xcce0f38e59124d 0xf6421784590ef5 0x1f7c6168ec51866 0xe6c1c983331562))) (q (q (w 0x14fc7128a4f0ea2 0x2b6a199c10d1476 0x50c4b787d51722 0x43419981cb03ee) (w 0x25341ac8a010606 0xc0c48a433386de 0x2aac1ac8a0107af 0x41c0ea81430fa6)) (q (w 0x28644a683331322 0xec00e836f00ca 0x2b545f2891480cb 0x10be1b7894c8667) (w 0x2a9c19b8c891c09 0x43429f835288b3 0x21e42028c0086a7 0x10cc3a8855d0fbe))))) (q (q (q (q (w 0xf6c55845c38a7e 0xdbc4a0477b83aa 0x36ca401c03b0f26 0x1ac437748478e3a) (w 0x27d41a98aa290bb 0x741cf88030f26 0xd4e05a800300ca 0x200e1a9800116a5)) (q (w 0x31ca433c3a71065 0x200c0868b2d0bfa 0xd4c4f48a0d0bae 0xd4e032853f016a) (w 0x200e1a9842f0075 0x3c0a444c3591401 0x17a45c548b78bda 0x2ac43ea843909f2))) (q (q (w 0x2ae43ef8c2d1d8a 0x28ec05a8a01021a 0x286440181eb003a 0x2d6032835314f2) (w 0xe6c1c983d91291 0x2ac461984f90bd2 0x4346168ec51686 0x7ac05a83591402)) (q (w 0x29e451d8a191006 0x7429f806506a6 0xee01d836b0076 0x19623284631d9d) (w 0x2c6205ac1f71c49 0xc821a9c457085a 0x217c40688610726 0x1d8c29f8b910436)))) (q (q (q (w 0x184c00e83030076 0x17b475d89149007 0xc0c4018a5a90c3 0x91419d4803803a) (w 0x202c231811307b2 0xe4c1be8ebf0f5a 0x229419089ad0ab6 0x2e4459c885f0436)) (q (w 0xc0c01d87630a7e 0x218210dc613003a 0x7c424433b822e 0xc8c2ae855b0af2) (w 0x2e4459c8be315b6 0x14fc19a8825104e 0x10ec55448498606 0xa2a430c7ad10bf))) (q (q (w 0x2a62171c2ef05c6 0x184191417382e6 0x1bdc19240618642 0xf4c7a94325973e) (w 0x21e41c88829066a 0x2bdc219855d11f2 0xc0c29f82050c12 0x252657b86089247)) (q (w 0x263c21989d383f6 0x25b41ce8cbd11f2 0x30444ff83031246 0x252c01d801d0a7e) (w 0x263a4f1c00114ee 0xd5c4ff811701be 0x15745cc832481bf 0x12f43d6843b044e)))))) (q (q (q (q (q (w 0x17bc2f881150222 0x24944c7839d0a02 0x81410681fb12da 0x451b853f0396) (w 0x2bdc288848c8223 0x21444b68e9d0c16 0x157447c8875073a 0x10cc4a4411594ee)) (q (w 0x45c4c78115041b 0x44460889ff0606 0x29dc5a989e30ae6 0x44a5801d0a7e) (w 0x91c2328bfa8223 0xc962038334822b 0x157447c88791052 0x32a44ff83030a7e))) (q (q (w 0x7401d85ed131e 0x32c37d44658002 0xf543d2886502b2 0x14fc3098803022a) (w 0x74181803b0ec6 0x203c40687e107e6 0x119421c843b1e12 0x17ac51b853f170a)) (q (w 0x32a44ff87570bd2 0x42f6898f0076 0x36fc35540cb803a 0x2ec47338a8915e2) (w 0x156443c886f1052 0x232c4d384bd0872 0x44c4308303146e 0x2d4c06585730232)))) (q (q (q (w 0x263c3ab8ca913fe 0x4442f685eb0bd2 0x28dc01d801d0a7e 0x248c4b640cb8002) (w 0x44f18b528223 0x81407d80de88cb 0xe7410688f881bf 0x263c0fd80df12da)) (q (w 0x30444ff8303022e 0x252c01d801d0a7e 0x2d4c232800114ee 0xdf467240df8002) (w 0x31cc19083230aba 0x1ed459c88a51016 0x220c43e83d507b2 0x27fc1818a9902e6))) (q (q (w 0x74000853f06ae 0x252c5a9803b0ec6 0x3d82065c0cb0002 0xffc61d420d87aa) (w 0x2e4a1bec7370da6 0xe3c4f644658002 0x156c43c87b50642 0x21f46df8a97134e)) (q (w 0x2a1c544821b104a 0x44c42f87ab0f5a 0x14fc23283030232 0x451b803b003a) (w 0x252c06f80cb16a6 0xf6c42440cb8002 0x6f454040df8bde 0x11965ef8afa8437))))) (q (q (q (q (w 0x401d80cb0435 0x37442968d628197 0x274c4a544bd843a 0x1c3c445450194ee) (w 0x2daa2b9c7231ba2 0x12f46e886ef0eb6 0x23e225ec6810d5a 0x1aec5af46fb885a)) (q (w 0x200e654803a8f5b 0x20362f785f109f9 0x3c0a407c70115f5 0x1f5459c855d101a) (w 0x41c0ea81431866 0x14fc0bc8803131e 0x32c51b803b0ec6 0x1c0449c48498002))) (q (q (w 0x2a241fd8ea50cf6 0x15e422b8065199a 0x2a9c3d48a4d0876 0x1d5c39d8dc91996) (w 0x1f543e985e30ba6 0x263c0838eaf10c6 0x21244b6839d1006 0x451b803b0a7e)) (q (w 0x174e00e80cb027e 0x19ee000880313fd 0x174c33d88b7131d 0x174e00089ff0196) (w 0x2bec33dcf0505d9 0x42e9821a8f53 0x13e427e45d38076 0x30b461985b91007)))) (q (q (q (w 0x147c0f388f30fbe 0x182c2da89250a52 0x15c42aa8e9d14fe 0x4fc51b87630a7e) (w 0x29dc0fb8179021a 0x220c3da8aa29093 0x3b1454c8173080a 0x2ae2202c10d0606)) (q (w 0xc0c0ef8adb1032 0x1dec424898e90bf 0x217c4b68405021a 0x202c1cd8aa28ef7) (w 0x269c1ea83d91722 0x17ac5588c330faa 0x21260f58e230737 0x174c08684050ef6))) (q (q (w 0x451b803b0a7e 0x285a2e9c01d0196 0x218600085d306a2 0xf0c0b08c930ef9) (w 0xe9455148658eb2 0x136427c8d56914b 0x7743ef8c2d1866 0x23cc2dc886512da)) (q (w 0x16d449285290a3e 0x15543048a7f0c16 0x4fc51b853f0ae2 0x29dc10081a1021a) (w 0x21961e98bf089b3 0x203453f81510fbd 0x15c42aa81790416 0x54653b813f146e))))))) (q (q (q (q (q (q (w 0xf845c888a51011 0x2ac43ea8a2907be 0x25b40e68eaf0bc6 0x13644c7808102a2) (w 0x2060868a370ec6 0xde40a8c29504ad 0x2a8c5b682b902fe 0x220c41487b5066e)) (q (w 0x3b1454c8c7302e6 0x27fc181810d0102 0x32c01d876310c2 0x42e98a17003a) (w 0x1366654898e82ff 0x784619480d8bda 0x3de44c748618bb2 0xbe420c48a58bda))) (q (q (w 0x5cc0e581e907a6 0x25b41e188a51d8a 0x27fc181810d10c2 0x174c50b817f06a2) (w 0x74000853f0196 0x1ec441240cb8076 0x5fe03c8a1482e7 0x35a217cc36f1265)) (q (w 0x183247cc99517be 0xd644fc49238b5a 0x25260ff8e589273 0x16c24d3c3590005) (w 0xd6417c49d386de 0x278e3e9814285f3 0x92249cca871271 0x42c3d588af0ffe)))) (q (q (q (w 0x1f1c1138e5d0202 0x14fc6fc84330c26 0x6f44fb49ed88ba 0x269c4f68359142b) (w 0xec065893905f2 0x41c3b449a7803a 0x1d5c47482ec8ed3 0x32a4f6c9770e5e)) (q (w 0x8fc4f742f985f2 0x8fe38d835913ea 0xbb2525cbdf0ef9 0x25dc3ab8a5b9b5e) (w 0xd64397823f116e 0x32c38d89a705f2 0xffc75242f98076 0xdbc7cd8944934f))) (q (q (w 0x1b045e84a7f8e36 0x39744578d0d152f 0x2aa6397853f0866 0x1d3c1b7868f1275) (w 0xe7437d4ad595ee 0x1aec11889290c66 0x23a465b84650d0a 0xccc1b7892b1286)) (q (w 0x1cbc56a845d1552 0x1c6c000853f14fe 0xdf452546fb8606 0x292a474c9291256) (w 0x2c6639787571b5e 0x2e2e494892b0e36 0x1bec5c2833b06de 0xc0c065803b0a7e))))) (q (q (q (q (w 0x212237dc01d05f2 0x101419780030a7e 0x200c7024849821a 0x2f8c2ae855b1c06) (w 0x3c3c41288271672 0x21243978ccd07a6 0xc37d840510be 0x7429f82f9065e)) (q (w 0xee065803b0ec6 0x146217cc4331cb9 0x15dc441877d0f6a 0x17ec0b944058a7e) (w 0x1e1c1e98ab11e1e 0x14fc3ab872f080a 0x1c22841738e36 0x1bee1688ea48bf7))) (q (q (w 0x1cbc401c7830f0e 0x4525cec71b0eae 0x16bc4dc41158232 0x24bc1ad89b08b5f) (w 0x2f966cf8a9a973f 0x2afa5fec3870e31 0x3bd2600c10703ae 0x10740f746778cee)) (q (w 0x30062f68c0083df 0x3332604c3551361 0x1c6c57d840f881e 0x1a0c77a4c118e5e) (w 0xf1c3d68cb69853 0x2bea1ffcccd07fe 0x115425347ad878e 0x30c61b5892e88ab)))) (q (q (q (w 0x157261ac6b51535 0x1ed459c8b6d0c3e 0x43454c888310fa 0xc744d94c398a7e) (w 0x27d42d489ee863b 0x31de40c8144987b 0x25ca2d7c5af125d 0x1b1c3764c898402)) (q (w 0x10646478d8a9927 0x325e4588afa991f 0x398422883c11665 0x19ac31786310062) (w 0x329630b87230d5a 0x2e7400080cb1391 0x3b6c61a86e69987 0x18d261acdd50d8a))) (q (q (w 0x1142669c4490476 0x8ee11d8b339666 0x2512672c35d1391 0x33d6661865f186a) (w 0x11044d585210ddd 0x18c431787591b16 0x33ee3918e909357 0x21b414c870f1355)) (q (w 0x270a4d5c6ad0e46 0x197c61a4d0f86d2 0x330c67a8d0f1a6b 0x18bc1de823a9987) (w 0x185c3568ca50c62 0x197c6f289c10e46 0x8d4599862e8477 0x1c8c30b888b0d5a)))))) (q (q (q (q (q (w 0x251c1b489c49667 0x26ac4a14ca59986 0x26ac4e04cc39276 0x26ac4c34cf59372) (w 0xda467a4d4592fe 0x1984000865f1986 0x330e6528b530002 0x26fa5b2cb651251)) (q (w 0xda44dc89c11de6 0x2d941818e2f1eaa 0x155420a84131696 0xe445ce853f0ae2) (w 0x198432f8cc30786 0x104e6528b530002 0xef42098aef1261 0x199400044139986))) (q (q (w 0x104e652841316a6 0x25b25b2c6731869 0x20604088a510c2 0x16ea452cce513c9) (w 0x16ee45883c11536 0x26aa652c7231501 0xd744f249ab8cfe 0x101461c8ca49987)) (q (w 0x32c29f8081021a 0x27fc661810d151a 0x104c4e4875706a2 0x26ac4fb4081973a) (w 0x2f9466640cb93de 0x30e669a89c2880b 0x44005800f113d 0x33d633089c29987)))) (q (q (q (w 0x27e26a6cc3513bd 0x34026b1c9ef16ca 0x12945514d018396 0x35a63fa84a596da) (w 0x356a6bfc2a706e9 0x1dfc35a8afb0dfa 0x32e1a880ca9b07 0x27726cbc35113ed)) (q (w 0xcbc0018a7d1686 0x366e40c83269687 0x3536330865f1a99 0x3be43ec88770fc5) (w 0x205c40f8aab154e 0x1f8e29f83031546 0xd440018d4d1ac6 0x30e600086611872))) (q (q (w 0x255443080bb13b5 0x2d0c3f189af13aa 0x14fc197810d0006 0xef41e188b11872) (w 0x1b3408d4d4d8722 0x1b9a6d3c9b11ac7 0x365c3568df98d9a 0x35346d382e11b2f)) (q (w 0x432f88b11872 0xef41d883c10722 0xec620980811b06 0x2ccc37386c91161) (w 0x277c57282fb1667 0x2b9632f87631576 0x27dc4fc86ad1665 0x362a599c35105f6))))) (q (q (q (q (w 0xc3f142998532 0xe4459987e3865e 0x197c2098ae51b06 0x120c333823b0cca) (w 0x155404080010762 0x4333823b06ba 0x15541d884830102 0x8ee3308f468103)) (q (w 0x43b18a871422 0x2060408b9d142e 0x28ca1bbc6b506ed 0x148464943b18e6e) (w 0x28ce35a828a8827 0xdf435a83f70515 0x172a152c2a51db6 0x1c0c37f8ae582ca))) (q (q (w 0x2f7c1e58d629667 0x30e614f86ee8797 0xf72649c1df12c9 0x1cd43a785af1802) (w 0xf764dc86890e36 0x26c442485af1b65 0x27144d7808107ba 0xf764dc86890e36)) (q (w 0x1a2405fc71b017d 0x16bc1ee89be8b5f 0x3e421eec9c91372 0x115c60e45af87ee) (w 0xdc2600c5110d46 0x19c63388e970b5a 0x21e43ed87690815 0x157419787630102)))) (q (q (q (w 0xd6c497853f0866 0x2f4c15289728817 0xa9620589b10102 0x1cc4152882b17bd) (w 0x25cc29f8b8512a6 0x102c4d8808117a6 0x2aa63318aa8854b 0xa9655482a51385)) (q (w 0x12340fd85111245 0xbe4199884f12e6 0x19c44e1866308ba 0x170c49782a5137e) (w 0x10cc20589b10606 0x1c6c04084030a7e 0xa964da89c5135e 0xf74152899d1381))) (q (q (w 0xbe63358dea854b 0x19da152c2a51391 0x1d6c4b843338e62 0x102e35c877887bb) (w 0x1dfa2e1c1eb1d89 0xf765ef877d07ba 0x1dfa338c3810799 0x19de5ef828b0d7a)) (q (w 0x31e2491c30315b5 0x1dec4ff49718da6 0x2a3404085011952 0x1d5c39187a88a03) (w 0x2aa62c58f348f53 0x26a23dec67f0f79 0x1c7461449a98e56 0x222e391888a97a7)))))))) (q (q (q (q (q (q (w 0x353a614c72b19a5 0x1c8c205473f8e7e 0x10862108cc48817 0x1e3263cc5451c79) (w 0x163c78e478d8e76 0xece1d98696998b 0x12621eec72307b9 0xc3438644998e5a)) (q (w 0x1a5e3a18ad4861b 0x19227ec41d09f9 0xfc412d4065883e 0x107e33a88f884b7) (w 0x3432077c9a901dd 0x36c02f470d8cc6 0x36e1e1888080bf 0xcca440c34f0549))) (q (q (w 0xdf475243338e36 0x24bc45b8973199a 0xccc1b38757137e 0x1cc4040871b1372) (w 0xdf6219855c8667 0x2a3c47ccb8712a5 0xd9c49749a98102 0x1d5c21989a915ab)) (q (w 0x194436987ac9353 0x26a44e0866d0c2e 0x1c6c44083331362 0x2aac61f4333854a) (w 0x20471187d3199a 0x10ec5174651821a 0x2704699876119ba 0x2aac5538bb107a6)))) (q (q (q (w 0x33341ff8b39153a 0x190431f87d50fa6 0x388c2f48c2d12e6 0x170c0f588b70ca2) (w 0x27143ab80810a7e 0x389c4df43ff821a 0x270c4d8892f07fe 0x1cbc001871b1372)) (q (w 0xd9c15283331102 0x77c47c43ff854a 0x2b543ab8081185a 0xffc4e189b108ba) (w 0xcce15283331102 0x27b21ffc34f1361 0xd6449989f5116e 0x19b6040871b06de))) (q (q (w 0x8fa369ca490075 0x8fe199866d0bee 0x22e45b689e1100d 0xcbc00186690c3e) (w 0x107c4b544398872 0x21843ef84390076 0x17a42f5863b0a7e 0x7ac61684570b86)) (q (w 0x20471187d51722 0x5cc4ee441f821a 0x3be44244173821a 0x1c6c20f81728873) (w 0x5ce11f87310666 0x261466682511d49 0x1c6c4ed8e7d0eae 0x1942128c7310102))))) (q (q (q (q (w 0x185c22b86590486 0x9440f58173185a 0x15c42aa8e970b62 0xdbc11f80810e36) (w 0x5ce19986790e62 0x2e143ab833b11d1 0x5cc49889410606 0x8fc040871b0a7e)) (q (w 0x10e20b9c33306de 0x72128c53f0606 0x277c39786510c7e 0x30b43e9825113c2) (w 0x43404081eb1c46 0x1d5c52d8984803b 0x744ed8e7d0e5e 0x2e2a00ec0810e36))) (q (q (w 0x25041818b850676 0xdbc0b9801d1262 0x8fc19980810a7e 0x197c34786d2803b) (w 0x257c58c897e82e7 0x16a44ea885f1cfa 0x2040b9871b1b66 0x5cc397869682e7)) (q (w 0xccc38d801d0bee 0x1144319401d847e 0xccc1b2801c82e7 0xec3318938803b) (w 0xd644fd8a150102 0x1224349803a847f 0x21d455388a71c0a 0x10cc1be863710de)))) (q (q (q (w 0x3a1a128c10d0a7e 0xcbc00187510722 0x9443ab87631bba 0x25aa128c23f0102) (w 0x39f442f898b1632 0x1c6c11f825113c2 0x198c53f423f8102 0xdbc04089470076)) (q (w 0x946199801d047e 0x8fc1b781bd1285 0x761288333003a 0x79c11fc05d0291) (w 0xcee17286ee84a3 0x7619983650039 0x1362199c68f1b65 0x21244ff880d1e06))) (q (q (w 0x29dc00e8081151a 0x32c220fc01d1296 0x122639d84399742 0x174c32f8533115a) (w 0x2a34040877b13fe 0x252c152841f0bee 0xd1a20fc01d13ca 0x1dea26cc7070e26)) (q (w 0x20400e8a8d1092 0x25c423287a88b63 0xdf46b38a811512 0x1f4c39d8b39154e) (w 0x263c08387690faa 0x197c201853f1952 0x2a3404082a50ba6 0x16c44ff841f149a)))))) (q (w 0x170e00e89e51296 0x2a0433188ef1511 0x27fc2e187010e46 0x174c20f8a4d0b62) (w 0x2a344a58081054a 0xd5c20fc01d13ca 0x5b1854a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1491011),(2,1324114369768120326),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,99135754514013029111234565),(14,1139547602976170069),(16,515044718053547161499015979150),(20,98967322140813),(23,604184865318429938479321612437),(29,6235476935654773530689),(31,4665511347147453021144332090482857),(37,569520426900938313425690534038),(47,720663362091032723),(48,6247229766788977217963932338241542),(50,262474421489161483201370275844),(52,7785431306752970793092),(55,5030552625516973389041000359534712),(59,981897982156128310),(64,139094060081216),(66,12952993816),(71,6247244621162532862840330510188548),(75,1013428677307343008),(78,105015642783903),(80,4422080338314117699579800034803847),(84,62265583384414002768642182),(86,1013398437112578076),(90,1121520015763562653),(91,1139537714418548893),(93,1031448023216283817),(95,1139547610493493449),(96,1949907),(97,137455665160351),(101,76471679380607392576766006),(103,1013428677374107793),(106,100067639189659),(107,14027448510),(109,8560316177031829520541),(110,1031441426146336915),(111,11327819764938919170474202828297608658560791863318),(119,139102516584605),(122,954862087519273109),(124,127007351972033),(136,189339731877716576991384091222543158387419647242862614),(138,3800421137435417001991),(141,139104194322604),(142,212945636025492529259076435972),(143,9150301217023463555192),(145,9076843046387410395302),(157,963870386419859607),(158,3449191),(168,307041168638452088749129244700),(175,139104731193516),(177,137453651599507),(179,1108004270019068039),(184,74356907868128918732161156),(185,584377824689800799288105926788),(190,83567179104280),(191,315820256148460409418912161107197832716433),(196,837758051981418645),(198,74961702814827060042924184),(204,11363757359288130379812),(222,2072805),(224,810716106271916062),(236,711654512695975969),(241,8523413684433733386406),(247,262470492295739760873408970758),(252,8043708269822131511350),(257,7083982109455409184792),(262,14905446628856175190060),(268,465562775817001835550563986536251024154646),(269,139104864895076),(270,15101190304),(271,123708548292761),(276,1315079681447600132),(277,8560226109437797523465),(285,7084108237185762517056),(287,1261048029985841169),(292,886453928013460644046087569431),(293,55314776489014043176312982),(294,68008276179990069559672860),(296,1261048032200433681),(299,307041168638452088749129302044),(301,135252883529885),(308,1139545958608519357),(310,9187491964187369340992),(311,4464580486932766097461),(314,544992733543440434),(316,972895730300870809),(319,1806001728584532012),(322,8781695134059420057773),(324,108211478896886720403791879),(325,12483674284),(328,4464580488029794443289),(332,1139536612759666865),(333,13134550210374361653293),(337,130857454665901),(338,9334863241596990316629),(339,16980123831),(346,13208337187768912715823),(347,3088741),(349,1396146124410445839),(351,972894631259349140),(353,824257699197222964),(357,6653187477422991629354801065000985),(368,106115355779241),(369,102266461036689),(374,1139548161188987054),(377,106115355779217),(380,1099008066954502308),(390,1139516270989172894),(396,71333560125763489279221905),(398,136902083084342),(402,11437274093214497128470),(404,73753182904656193364926645),(409,1121530462131003561),(413,1062977069368336553),(422,8560226109437932273733),(425,7342691402145879203922),(443,139103724478633),(446,1531279404348096585),(447,119860593524904),(453,1639378441399271468),(454,16510312603),(455,1387164214929825837),(461,210278847096134445764877484664558861518613615036538902),(469,137455463948487),(470,106115557138606),(471,106115557081245),(472,8560329705972452130985),(473,815247201609703581),(483,139100905971886),(485,139100905988253),(487,1135012671898681500),(488,1121531562716471449),(491,11437373174605322559519),(494,139103590269085),(498,106115691282591),(505,137455597453414),(508,9224480048821309071494),(511,136901345738806),(514,139104731570369),(517,139105000005837),(519,139104731275453),(521,1044962121036144816),(523,139103590449321),(525,13208945174268498165830),(527,9334863232800897294421),(528,32039670540121858879045636),(529,136903627808918),(530,108311694327940),(531,109411205955716),(532,116008275722372),(533,124804368744580),(535,1135044006637436952),(536,107599010100150317097787465),(540,16510279852),(542,855784546461073558),(543,37782068178761906154315798),(545,70125667467949770584162437),(547,7969952820925856006277),(552,954875284611965060),(553,1026932878649892996),(554,4706083592785844875715963922743428),(556,4605525874510022603832636355902232696084176918),(562,139104596902045),(563,12027736546106405347334),(565,1044962122311262409),(571,9076766473647597731975),(573,963883583378350214),(574,1035941177416278150),(575,1035945575462789254),(576,1035945575865442438),(579,1062977069167222960),(580,1499308),(583,1040449724912705683),(588,7859258841836291530886),(594,11364509455475548790788),(600,1071986467646464175),(602,1031448023216103557),(603,7969898772232433639560),(604,1031441426146566297),(605,37783433354946641343717405),(606,76473708707133876306444408),(608,112709740839044),(609,1139531116745236680),(610,11437841561061196996633),(611,113809252466820),(613,103374594995273491332653087),(614,120406322233476),(615,15504023718),(616,125908511531209),(620,1130507972356915350),(625,130567973429475023482552332),(635,13208337187768711651407),(638,307041169819187842248950194204),(639,139104261644445),(640,5132063696042587146527603216154677),(652,169337474703413),(653,16980541645),(681,1062977069368484009),(687,127557242003632),(691,118761551593620),(695,1139540462594072724),(697,139103590228132),(702,1387247789826039861),(704,118761685827734),(707,972895730502197383),(727,12819202207),(728,9334876758992942194773),(733,139103724642493),(740,14698561690),(745,74959636293042663605313601),(755,9335097462319832473769),(765,954875284611965063),(771,15385134050509878386741),(778,1031448024021803144),(780,15436906723),(782,12544240888116390019109),(788,1098997070629601427),(793,1062977070777794724),(796,30225580658762184805892100),(805,13208413748962578186278),(807,1076488417469587590),(809,136904768676053),(813,1071984270166769830),(814,9076870067985174806567),(823,9335083949320249450665),(824,7084410015749225414812),(827,1139523418150256797),(829,626473226819025401562355105948),(841,1603340298196131908),(844,27808503967456348474703897),(845,119989097627488584571437060),(846,13208337187768711503919),(847,4464580488032076161049),(848,8296352310013454361379438493581316),(852,1639370194458083372),(853,201218077605934),(863,1135037413527748780),(865,16980025517),(884,1035927428419862556),(893,1139548161054728383),(902,13208364209366677250121),(927,1044962122311065775),(933,3800421139085892550678),(937,15237573608719084118071),(938,13208413752811003355174),(948,1261055728781877273),(949,154485410684981),(959,16980476092),(960,12618009843414641926169),(964,1949886),(965,9298185943824139460677),(966,137454926880940),(975,1751936540138848260),(976,1139548161054253230),(977,1769950938648330244),(978,1787965337157812228),(979,9187541525778134745284),(981,1823994134176776196),(983,113945243463828613737652292),(984,229254349103186),(985,3514653),(986,3547445),(987,1860016886029533206),(988,21763099804354644795244548),(989,123709554925713),(990,125907840344228),(991,6227534775198857171187852011463855040225679728964885855789081),(994,3481873),(995,3800484190580992712726),(996,15384953880132746133523),(997,139104999612590),(998,1751958533056086060),(999,1769972931565568044),(1000,138549740380225),(1004,3514649),(1005,3547417),(1006,3219739),(1009,3210116307782828728345),(1010,3416349),(1012,139104663568468),(1013,3547421),(1014,3383583),(1015,3514655),(1016,1130534363924660398),(1017,123157584019520),(1020,27918278760),(1021,3210003715043231006745),(1024,126941269622481847775969294),(1025,139105000145140),(1026,1783483730447679532),(1027,14499618272979467206722),(1028,1819512527466643500),(1029,1842030525603495980),(1030,76473708499910564254572631),(1031,16980402364),(1036,2531609),(1037,3449141),(1040,30830043577577798159613956),(1041,62870636653085369849487502),(1044,3547447),(1045,139104731127967),(1046,105015240106143),(1047,1071980419862626473),(1048,3187007),(1049,32038895686789422534418462),(1050,3350847),(1051,13208413748962577801223),(1056,3547457),(1057,3187055),(1058,9334903781686459678748),(1059,136904768790744),(1061,3318087),(1062,15101141152),(1064,3481929),(1065,3514697),(1067,128452353245149422426816524),(1068,106115489849489),(1069,14610298737421724516418),(1070,1044961021591421101),(1071,3210026233041367834649),(1073,5030423864941480082096186242637846),(1074,869291495843684413),(1075,309517048717031858147919454238),(1076,9298203973619302129836),(1077,3285329),(1078,139105000005820),(1080,2810165),(1081,626473226892528611492075642965),(1083,3514709),(1085,6641476425017444212745),(1087,5679631816447748581184259464830998),(1090,770030744659466993303550107670),(1091,123155570753600),(1092,1135044006637436982),(1093,1139536614974103716),(1096,92368775725188),(1099,3514721),(1100,3219821),(1102,1026900988382969956),(1103,900800198816596040),(1104,954843394345042004),(1106,136352394838068),(1107,3481957),(1110,1139538263033618601),(1112,139101174472878),(1113,3088743),(1114,1013428677173125280),(1118,864771401797632064),(1120,139102650753183),(1121,1134987379439861884),(1122,215511728767022),(1124,963850593599782998),(1126,819735405523927094),(1127,1860053722890649650),(1128,1035908187637710950),(1129,684627416702812184),(1130,1008886589873487968),(1133,3449209),(1134,9076870068535266418886),(1135,24093073512),(1138,810728206269186100),(1139,657604719426961424),(1141,1134992872366907445),(1142,8449581680390435315848),(1144,3121473),(1145,1117012568181407864),(1146,228700566265864),(1154,118211594469526),(1156,123709554950289),(1161,1108005919353659542),(1162,11437373174605322534943),(1169,1387144423049437213),(1174,123709487841433),(1179,1031448024021876937),(1188,15100797073),(1192,1121520016703504534),(1197,1062977069301235887),(1198,123709555318944),(1208,1044962122512392367),(1213,15101264077),(1214,711649014467035166),(1222,53803323994527478711566364),(1225,1139534415213011092),(1226,1108012515215138985),(1227,1135034664748851407),(1228,16980041909),(1229,1071984270032773325),(1230,1139547610291798184),(1231,118211795820679),(1232,1117003217701371920),(1233,20737630312),(1234,9150490364358582894712),(1235,1139548161054335135),(1237,1139536613296578748),(1238,1387164214124494853),(1243,1139548161054711981),(1251,74961702814827057291436184),(1257,75263897389754469116870825),(1265,226501543010326),(1269,127557309161648),(1278,31133049971394929437704217),(1282,8302007721203017785480),(1293,74357424381469331744735432),(1294,8486403092793753395252),(1296,129757875667113),(1298,9335160492370966266014),(1300,122407650373614628820762655),(1302,8412616104406569263134),(1304,8412616117600708796470),(1305,139104127238318),(1306,139102650900663),(1308,1116972980930379896),(1310,8412670170691841892436),(1317,1139548161054195869),(1332,5030612050569196355788775116439688),(1338,16980435151),(1347,2072807),(1351,26297272829391227653955609),(1353,76473819464163364680597673),(1355,16980557935),(1356,1540282755446382614),(1357,12953575596),(1358,3416421),(1359,1265563178176659478),(1360,28412966809682178847457288),(1361,169328817659957),(1362,118761685926086),(1363,3383639),(1364,1139534415213011077),(1365,3383607),(1366,1261048029516054535),(1367,1265545583842967574),(1368,2287643992258695602198),(1369,3416445),(1370,15101264079),(1371,153940822007830),(1372,1261055728110796825),(1373,8412616116501197168692),(1374,1400686560898859058),(1375,3468379745756368805910),(1376,1265563178176757782),(1377,1540282755446104086),(1378,1396149973036736534),(1379,11437373172956055117855),(1380,9335151509362980856004),(1381,16980476117),(1382,1531292599292977237),(1383,118761685926038),(1384,118211795476633),(1385,1139529467276435661),(1386,136901345738776),(1387,1013428127551529110),(1388,7969952822025367494789),(1389,1387144422915194909),(1390,1387154319325175837),(1391,126456656355462),(1392,10268639296),(1393,16980582636),(1394,1126020317460258973),(1395,1067469668241670228),(1396,134702322122872),(1397,139104798802156),(1398,9297884160865784561694),(1399,10268180532),(1400,13208364209916567396422),(1401,8006751685094735937600),(1402,977347095474798616),(1403,977347096280104984),(1404,8006697660041149349940),(1405,16980541628),(1406,972894631594729625),(1407,136901278507060),(1408,98966315139124),(1409,9150310206077084893214),(1410,227799103071384261606997467148),(1411,8560320698775009566884),(1412,981897982156111924),(1413,92367299051604),(1414,136352395108472),(1415,15101264073),(1416,977373488384573524),(1417,16980082869),(1418,16980123829),(1419,70126147083295687033012360),(1421,1139547611433074904),(1422,1121531562716569813),(1423,123709555220639),(1424,12147957880),(1425,1013428127148458119),(1426,136905574113496),(1427,977365238222061640),(1428,977365238222078024),(1429,137455463833759),(1430,37782510914158511813500950),(1431,1076475223330054278),(1432,139102919237789),(1433,134704872775837),(1434,1139542110183596189),(1435,12102005421855090458632),(1436,3416405),(1437,16510189727),(1438,9335151507164830122180),(1439,8006751703236677795904),(1440,73753182891143743537709225),(1441,564555063265756738309625143321),(1442,12953264182),(1443,1112516666678870180),(1444,37782068178780599597047837),(1445,4295409688),(1446,11400380605617169367072),(1447,229251731570724),(1448,75264155684704446714396840),(1449,8053587992),(1450,2793757),(1451,227806659927749087301925576716),(1452,864777998263328798),(1453,9002984002601856114889),(1454,10268639284),(1455,139104597409980),(1456,8412724170455587283040),(1457,15237433991081509568534),(1458,139103724708033),(1459,106113476534302),(1460,123709555286176),(1461,12483698857),(1462,169328482099236),(1463,136905640345652),(1464,16980418748),(1465,139104663273524),(1466,262470492037476332793191841836),(1467,16040542380),(1468,76473782561670217097289904),(1469,968384434159108228),(1470,139104999710901),(1471,139104999874621),(1472,9076901584935490994326),(1473,3088693),(1474,29319587441478195374104605),(1475,139104999612573),(1476,1139529467276443796),(1478,28412966877254317213392927),(1479,574473094970082794893887996036),(1480,3416373),(1481,92919001186358),(1482,16980222140),(1483,154485410668594),(1484,2793781),(1485,3136315825087154921508),(1486,2072825),(1487,136900472389656),(1488,12819292332),(1489,139104932921560),(1490,6641553030194527731764),(1491,7895931627206777421888),(1492,725163659088871452),(1493,16980082797),(1494,9298185943824139755625),(1495,123709353615513),(1496,3383655),(1497,139102919475354),(1498,186922681532467),(1499,16980287676),(1500,1013428677374107801),(1501,1071984268623323333),(1502,16510787774),(1503,279253417023799318),(1504,3121461),(1505,136903560208470),(1506,1121512861085368344),(1507,74357940935341591244529842),(1508,136899398647832),(1509,169330361204789),(1510,9187586568371679437001),(1511,711652310518341665),(1512,16980558062),(1513,1121531562515243209),(1514,136902151143476),(1515,15503556767),(1516,12618036865012607426579),(1517,1126020317460029597),(1518,1396149973036736550),(1519,139100905914525),(1520,75566866777478066511241399),(1521,3514711),(1522,139103590424767),(1523,76473634987712128990462130),(1524,1531277205324840989),(1525,16510787822),(1526,8412616123095850721344),(1527,136903560536150),(1528,869299193499615293),(1529,7221141998022214130081459254108258),(1530,1400671166997774358),(1531,9298230997419579539660),(1532,16845750444),(1533,26297162157928486757777430),(1534,75566940623001156505297083),(1535,12544240884268099321929),(1536,586846752337617685906125824068),(1537,1697907642758242340),(1538,9334921792243591536797),(1539,2535563671855448907461402672087084),(1540,136902151045174),(1541,842261101920100502),(1542,8412616116498780954676),(1543,8412616117598292582454),(1544,16980582593),(1545,6936818032816711508108),(1546,9076897086833086128275),(1547,7084401004151520624668),(1548,120410617405597),(1549,16510730459),(1550,267426484283635819374929559620),(1551,1481701871268839432),(1552,31435023117832310411698184),(1553,756683907134595081),(1554,4612077867332788461599),(1555,864776896871931929),(1556,8560320698774204096645),(1557,1108005919353659527),(1558,3210116313280386695193),(1559,881501563393400308432514744324),(1560,136902150914072),(1561,3394583760613008416790),(1562,139103792062657),(1563,31435797993673398306619428),(1564,1062977069368320165),(1565,139104731644094),(1566,9187455929888497270838),(1568,6715326459403781218327),(1569,1261048029985841157),(1570,12101951365465422479368),(1571,8560320698775009263749),(1572,1540278906014556182),(1573,1031443076219117701),(1574,135255903658143),(1575,1108004270019092630),(1576,7084252354570109820981),(1577,1400667318371532822),(1578,1121515617717125216),(1579,170978085085234),(1580,9335174021313602404500),(1581,9002984003701568995476),(1582,13134568226422339821604),(1583,130857454641328),(1584,124825649627337670324174870),(1585,1531292598621872157),(1586,1531292598487629853),(1587,15101173920),(1588,15348159487672958091272),(1589,1108005919353659590),(1590,972895730301067411),(1591,16778797239),(1592,137453383458999),(1593,423388948346871830),(1594,1013428677374386321),(1595,169876224393224),(1596,1540281106178498585),(1597,13208620918393929523298),(1598,3394592769464886411286),(1599,3800443658184346378262),(1600,2924825),(1601,123709555335328),(1602,1121524414547656776),(1603,9150598488138068525208),(1604,1013416030306050078),(1605,1139538264443338948),(1606,1697908742404227094),(1607,619028357324096065914090545309),(1608,1108009217821417622),(1609,8264843959344669401113),(1610,135255903985854),(1611,139104597057710),(1612,15973408927),(1613,134706147893431),(1614,108202919607636519171989542),(1615,7010550965916021211281),(1616,62871706577752443885592712),(1617,1071984269764190384),(1618,1139547061609234532),(1619,8301827554674377588872),(1620,16980041887),(1621,13208332683068834390054),(1622,31133234447846165530992665),(1623,9335178535359932571845),(1624,16510337196),(1625,16980582588),(1626,9297978755151536250903),(1627,135251608567967),(1628,11437373174605322436639),(1629,3210012724991399206943),(1630,3210026235790281318431),(1631,1040457420756091049),(1632,108202919607636519910301769),(1633,981897982156275784),(1634,9187514494833447780552),(1635,154487558414404),(1636,3394583752916427022344),(1637,1878047778421571637),(1638,16980558014),(1639,14647012062339038109700),(1640,9261373529272213880982),(1642,1126020317795573917),(1643,1139531116677685405),(1644,968373436358566035),(1645,9150454357554480742416),(1647,1396149973036507155),(1648,16980304062),(1649,9335178535360133603501),(1650,136352395337848),(1651,106115690315806),(1652,1261025489930362899),(1653,13909236883231651323929),(1654,27808430076882417256488985),(1655,139104597016763),(1656,7010483411371250819207),(1657,139102650900639),(1658,1035920281392980069),(1659,972895731106570441),(1660,981897982156210240),(1661,1139538264443338916),(1662,53199119357155448965939336),(1663,11437260579116744433689),(1664,869298093987192865),(1665,139104597016749),(1666,869298093987979421),(1667,37480722203628425615786021),(1668,127008023158985),(1669,1108003720128962710),(1671,126456790458470),(1672,9298127387684947132540),(1673,1261055728110739464),(1674,13208337187768711176199),(1675,841831266974935055394060419076),(1676,108202698242201286787850313),(1677,207260089524232),(1678,4464580457792821968904),(1679,1026940575633997924),(1680,139102650818719),(1681,127558852673712),(1682,13134568226422474448964),(1683,9335151503865019818162),(1684,107598235323386772811522116),(1685,1892542),(1686,134702322122836),(1687,127008761372873),(1688,138550613057660),(1690,139103724642409),(1691,99135754568056224505602065),(1692,12617996332616565071891),(1693,36573843245363280944029721),(1694,138551350992993),(1695,9298285048309339881502),(1696,11437229051169768464409),(1697,16980558031),(1698,626467784697230043641052463134),(1699,8043748802220925706372),(1700,1107991623957446816),(1701,1139520661719793694),(1704,981902380337037398),(1705,70126147096801536703266948),(1706,8560302678878136615108),(1707,262472306053458110236139733022),(1708,1108003720128938134),(1709,16510361772),(1710,2109610781212800197153784948989960),(1711,135255903707313),(1712,99135754586070623149162501),(1714,869299194304913553),(1715,12618036865013211799574),(1716,14316060564863114977284),(1717,5030428807029197617494281119072281),(1718,7563957791726800871560),(1719,1117012568382709880),(1720,1013420430231675033),(1721,139102650802335),(1722,1108005919286411414),(1723,123709018349725),(1724,1108003719121911955),(1725,8412697195593711812805),(1726,9261373541367982907558),(1727,9335169500119574053016),(1728,1108016365787996358),(1730,1107989424329973917),(1731,19647073881740212246355976),(1732,136903627808916),(1733,12953534641),(1734,869283249305419806),(1735,139101174489269),(1736,120410953269398),(1737,1108003719926571031),(1738,9297978721614351212598),(1739,626467784697176009796003594294),(1740,1396163716931960851),(1741,154485410668580),(1742,8560262142083443769477),(1743,139103590424749),(1744,73752444949314404689027219),(1745,972895730502393991),(1746,65289927286993155009855620),(1748,137455463809199),(1749,16980287693),(1750,136903627808903),(1751,137455463686303),(1752,53198639737299335484866695),(1753,136905574121688),(1754,76473782561659220706082997),(1755,7895918079571503816727),(1756,11437274089915626545177),(1757,1067478469435760772),(1758,4706088535477877643381044008779910),(1759,11437445232199360462895),(1760,11437445226701466550279),(1761,3456759802610970293228846808983953707041439748),(1762,201218077605927),(1763,1062977070912110768),(1764,15385039467770274086965),(1765,1108012517094400198),(1766,1531279404817883141),(1767,11364333897565130383413),(1768,16980590821),(1769,14020088505352483135548),(1770,15503728817),(1771,2924853),(1772,1044961021591658672),(1773,1013398437381013534),(1774,98964368818228),(1775,138549740380257),(1776,9076770979996205768857),(1777,136350717157473),(1778,1035937876733272169),(1779,604183655802242451499356684420),(1780,9003056068993060610221),(1782,138549740183617),(1783,1531279404817883209),(1784,123709353623705),(1785,1098997070630109253),(1786,1139529467276443844),(1787,16980582590),(1788,129757942775983),(1791,1062977070509400240),(1792,123709488177312),(1794,12617964804669589348377),(1795,8560320698224448217257),(1796,3088695),(1797,23958855784),(1798,2213848007115335213078),(1799,19647258416744839222861846),(1800,1139534415213011140),(1801,1098997070630109317),(1802,1121515068766961797),(1803,1139547610493419735),(1804,15101263905),(1805,3394583752916427022358),(1806,3579051193653321211926),(1807,123709555220633),(1809,1261061226339966998),(1811,16711950537),(1812,1531277205324726301),(1813,586853704731496090487578239174),(1814,187470759501874),(1816,1556655),(1817,1581231),(1821,1013427028241064089),(1823,981901280825409620),(1824,3210102802479961022486),(1825,169328817692725),(1826,6715326496793754263686),(1827,15101255881),(1829,591805464962424588981524570308),(1830,972894630990553221),(1831,7416428880081804624008),(1832,4464598511778850947140),(1833,1071984270166999238),(1834,123709555220637),(1835,2287643992258695651353),(1836,15100805265),(1837,127558852591782),(1839,138003206561927),(1841,124808865546388),(1843,2048231),(1844,1013416031648350367),(1845,981897982155882520),(1846,1695934),(1847,139102919516314),(1848,1728702),(1849,1387177409069375541),(1850,1013429776953188487),(1851,169337474687026),(1852,1067452079008948356),(1853,139104060186781),(1854,292764215905869849),(1855,10330469432297236119560),(1857,103374594981762692249214998),(1858,1121530463204942039),(1860,10330568530181138620424),(1861,15237433991081979469849),(1862,136905573990601),(1863,139102516682909),(1865,8486529194685113376822),(1868,4949482416688578056024804088381572),(1869,9076770979996205637767),(1870,123709554942109),(1871,2040039),(1873,262463237744553761983627837444),(1874,1139548161054335150),(1875,9335025395928627650713),(1876,626472924513715980811563065492),(1877,1139541011276013700),(1878,10330505461644010897425),(1879,1261024940040331286),(1880,120411020517574),(1881,1139528917520195737),(1882,8560262141533687939208),(1884,16980582638),(1888,136904768757973),(1889,544992731664162838),(1890,3468379745757912367129),(1891,1008926177124515936),(1892,107598235323386772274618404),(1893,954875284611965093),(1894,9298203975272059240620),(1896,15101239497),(1897,16980303935),(1898,1139538264174731440),(1899,1261023840260202504),(1900,16980082861),(1901,16980435134),(1902,1026932878649892999),(1903,1556591),(1905,7121298999746992775313),(1907,123708548309145),(1908,229251865813028),(1909,93698872323617310477033496),(1910,1031441426750709908),(1911,118761685704851),(1912,1013427027637182621),(1915,136904768659657),(1916,227056332455986),(1917,1013428127618572441),(1918,1013427028107010208),(1919,123709353959584),(1920,71939646596761015184359593),(1921,3468379745758583447577),(1922,864795044384989340),(1923,8560329705974398263431),(1926,117111478493317),(1927,11437373172956055117849),(1928,127007083511974),(1929,16778715295),(1931,1261024939771830280),(1932,1261038134381240345),(1933,10330316306611169271816),(1936,1035941177416278183),(1937,137454927274174),(1938,32040297616812779986280454),(1939,604186074354943536044875022504),(1940,12617996332616565317651),(1941,15504023750),(1942,119687567270473414545522717),(1944,1387199398966370354),(1945,1139536613296603300),(1947,15237474523479968129046),(1948,59485062437019034444379789088444694532),(1949,1108020213004820630),(1950,1387247788820561973),(1951,1035941177416278159),(1952,68009198643308840133836824),(1953,851246857006260274),(1954,1480779323962796200050553404915721),(1955,105561438584896),(1956,4464607518978239930438),(1959,1139536056761712694),(1963,1261055726500159513),(1965,9113790580479540109508),(1967,1099008066954502340),(1969,783720903834050715),(1971,137455463751852),(1972,1013409982454349840),(1973,1135026966690889852),(1975,1035947774888738918),(1976,1134990677102043160),(1977,1135006070264832052),(1982,9003056068993060544681),(1983,1044961020786090148),(1984,125907236135081),(1985,13909236878833135034399),(1988,123708548587673),(1989,137455463661727),(1990,1433759),(1991,139100905971871),(1993,1139534412461113501),(1994,14905446628856040955950),(1995,756690507694350397),(1996,1013420430365892761),(1998,139104261480629),(1999,1139538264443093156),(2001,1013419878059147280),(2002,15101141145),(2004,13134550211474074664996),(2008,1062973220607885481),(2010,9335061412629206269980),(2012,16980025503),(2015,864791192402862134),(2016,864790092891234356),(2017,864774699728445464),(2018,84121029124148),(2021,53199193144132843315757192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c2af882d0f11 0x187e7c684648b87 0x3e2c5e884ff1159 0x197c3ab861f0dfa) (w 0x25b454682a50ba6 0x16c44ff8a77170a 0x7429f89e50102 0x140433183f28b63)) (q (w 0xa942e989e50eae 0x17dc00e8a8d0102 0x12f454045018b62 0x107c2d881fb0a02) (w 0x35c225ec01d054a 0xd4e29f8f9906a6 0x2e341528b93083d 0x12f44c78a770bda))) (q (q (w 0x140600e808113ca 0x2e341ce811101bd 0x17dc5c98cbd022e 0x12f409f898f0a02) (w 0x1d8c4f282a5083e 0x20400e8a37151a 0xa9633f8b3c8223 0x27604e8c9f0495)) (q (w 0x1c9c57d8f9d0235 0x1d5c4398c728497 0x4444cc89ff022e 0x2c844a5441f803a) (w 0x12f64cc89ff021a 0x29da280cfb90221 0x3c0c20f894b06a6 0x27245268501131e)))) (q (q (q (w 0x2a3a1a9c01d0102 0xd8c4a588630f7e 0x2e1c337896d1502 0x17c41ed85ed14ee) (w 0xd4c280898f0bde 0x14fc3b18a4d097a 0x26644ff8757146e 0x2a3404089c90222)) (q (w 0x198c10d4111803a 0x174c0888e671512 0x20400e8a8d1392 0x77c0a1401d8eae) (w 0x86e3db87d28223 0x24a21a9c60914ed 0x133a20fc1e503d6 0x140676d84bd8592))) (q (q (w 0x182a2d8c1f70c15 0xb1c37645d38a4a 0xe0420046379d4a 0xd4a328cf05199a) (w 0x33d44e0435395ee 0x26e433389c08cb3 0x454386588cd3 0x2e82336c1bd003a)) (q (w 0xec21bbcedb06ee 0x277a337cb6b050a 0x29c233cc9dd0cc2 0x43ca869796c2) (w 0x1b4e543801d0102 0x1cc629988ad0871 0x197c3338661148e 0x1cec336801d0002))))) (q (q (q (q (w 0x19943988a448ea3 0x197c39d875114f6 0x1cc600e80010cda 0x7dc4a2885f12d1) (w 0x291c299860b03f6 0x204333866113f2 0x1d46654801d0002 0x4345a188850649)) (q (w 0x250a192c30314fa 0x199452283251dce 0xc3a88a7b13ee 0x454386791952) (w 0xc96369801d0102 0x1cc63698a870e61 0x87c5c88adb12d1 0x39f45638945104a))) (q (q (w 0x291c4c483db0606 0x4333866113f2 0x2e3210fc01d0102 0x261c4fb811701be) (w 0x1cc4001821f14fa 0x19e436985f7064a 0x2040008763150e 0x98c51040df803a)) (q (w 0x1ab439182f9099e 0x37e0de80de843f 0xc964a186611289 0x37e2398c66112cd) (w 0xf1c35680010cbe 0x1c3c43683b516d6 0x37c00e82331116 0x37a369c66d0da6)))) (q (q (q (w 0xa2a3a8c66d0696 0x1d8639383c719de 0x1dee3338661148d 0x1dec522866514f5) (w 0x1ba639886e88ef7 0x29a47dc80790425 0x30b42168457190e 0x2e1c37481df151e)) (q (w 0x15543b185710eae 0x19b4201865f0e86 0x1dec04086d301be 0x2a1c19287511d26) (w 0x19b41b1801d0002 0x2c215408181be 0x15ca369c00f0022 0x19b406f80810466))) (q (q (w 0x1da40838ac08103 0x15ce04089ba81bf 0x151c0808ac10285 0x19b654f81428203) (w 0xe3c1938227011d 0x3842a68b888dd3 0x16ee2dd8afa8e63 0x113c623802d0acd)) (q (w 0x1d5c4db8aca8ea3 0xb1c14547a98e4a 0x1ede7528eda8f5b 0x1efe30b8235188d) (w 0x114a3efcf950dd1 0x384472482d89ca 0x21860708a389093 0x141416a8f630389)))))) (q (q (q (q (q (w 0x218e2698b74838b 0x46419b80410af5 0x21ce3928a4a8233 0x3962440cddb12b1) (w 0x44212488b8412 0x22de227844b001e 0x35ec00884290ad9 0x2a8245cc00f0016)) (q (w 0x42e085805708be 0x117e3ac854b17b5 0x42474c1e71d59 0xf2c5ca48ef82c6) (w 0x24e60868c4091f3 0x2f24b5c5471e51 0xe744b2409f813e 0x37d2072c0e51546))) (q (q (w 0x32f44ff445388a6 0xa2c1c181c29353 0x1ea43be8ea5023e 0x3e343ab87251e1a) (w 0x47c4d4898e823f 0x53c2a58568823f 0x157c56586b311e6 0x1e224d4c68d0e4a)) (q (w 0x85c1fb8acb0db6 0xbf41728b6b10e6 0x100c08f87571352 0x272408fc75716fe) (w 0xfde1ab89c8842f 0x26a6392854b0ac9 0xf7c40583a50641 0x1f4c5c88e8b07c2)))) (q (q (q (w 0x202e1818f570faa 0x1cec57d83eb04d1 0x202e2f6880a936f 0x202c1f183790641) (w 0x2aac78783370572 0x50c3ea87d31722 0x26dc4ff810d0606 0x20c4586894b03c2)) (q (w 0x1e644b688fb1202 0x1c943b184031d1e 0x1f4c3b44799951a 0xf6c418ce8b1017) (w 0x43470749018bda 0x187c4b649e18606 0x1c94480898f13c2 0x2b72480c75716fe))) (q (q (w 0x3d5c06f87d51722 0x32a41e5898f12da 0x24044ff8afb101a 0x293206fca170e4a) (w 0x2f8c2bd845d042e 0x17b408b8915104e 0x85e181832f0bee 0x23cc36589a70f11)) (q (w 0x17dc392811f0986 0x85c4c7832f0eae 0x172c479411f9b56 0x33343c4870b0d96) (w 0x252a10bcdab0eae 0x285c54480df023e 0x3a9208fc9c90f32 0x27fa406c7250eae))))) (q (q (q (q (w 0x252c08f83f787ee 0x203206fc79901be 0x37a08fc9ff07f6 0x1e046a240df950e) (w 0x2a8c19b83910c7e 0x19945c88aab154e 0x1f543e9865f0cc2 0xc0c0f081431d86)) (q (w 0x3b0a1fdc32f1272 0xe4443689670cc2 0x1dac0a147998eae 0x253c0eb87990ed7) (w 0xcbc49c8e8f07f6 0x4641f08f2487f7 0x3a2c5b183a5072e 0x1f4c3b58aab154e))) (q (q (w 0x25a42f681d11eae 0x24e41818a851312 0x46674783fb065e 0x23642bd863f0e89) (w 0x205c5c88aa716c6 0xfec28c8bb687f7 0x24ac2f68117128a 0x1b3464b41198232)) (q (w 0x1e661f887890e4a 0xfec2be41198232 0x2d9c39285ed022e 0x46608c87991a1e) (w 0x283c43683910ed5 0x45c0eb8ec30cc2 0x189c2ee8d069203 0x144450786010c46)))) (q (q (q (w 0x12ac0e8842d088a 0x1ec34689590952 0x14f42a28a071d4e 0x115c231845d0c82) (w 0x2d8c44b857b0aee 0x235c4708a9d154e 0xc3b1874511b2 0x12ae08b85ed065e)) (q (w 0x14f63308dcf141d 0x24d429e84ab1365 0x17b408b83fb1202 0x1df40b583cc87f7) (w 0x33e438585cb0f52 0x21cc3928e6d0f0e 0x12ae3ab8dab1f1a 0x25e429ecf8d1d4a))) (q (q (w 0x1c9408c8a1107f6 0x255a08cc7570636 0xfee1a88b4b0522 0x19940658d971161) (w 0xfec17d865f0cc2 0x2b0c49c89328197 0x22c43668e770236 0x2a9c47187b50782)) (q (w 0x1c943a28afb11ae 0xfec3308b0a87f7 0x2043b185ed0196 0x9a457d40cb9d1e) (w 0x32c67389770e76 0x27e2065cb450e4a 0x46439280cb136e 0x1d8c11d40cb8f32))))))) (q (q (q (q (q (q (w 0x41c0eb8ec28477 0x1cec3ab82ec87f7 0x24d41ab89b285db 0x28444bc823b07f6) (w 0x8ee08c80cb13d2 0x27a411d83fd0955 0x399c18d81190196 0x32e3ab80df0f2a)) (q (w 0x2e445538ac30641 0x272206fc7d50fa6 0x37c0a1411986a2 0x46608c89fe81bf) (w 0x1d1211dc10701bd 0x2a6c71843fb9f06 0x1c9457d83c11162 0x177664687448957))) (q (q (w 0x3c141764627822e 0x199431389e90796 0xc6c3928a1108ba 0x199c1fd42ed92f2) (w 0xddc1e98a0f13d2 0x25e41768edb043e 0x41c0eb80de843f 0x26cc10f8b3f126a)) (q (w 0x25e42f680810722 0x14f43ab87250efa 0x32c18d87250f2a 0x245206fc4ab0eae) (w 0x87e181811717ea 0xf2c782880d1999 0x117410f89ff0e76 0x263c50b831b1512)))) (q (q (q (w 0x115c4ca89c885db 0x285c197821f0802 0x47c76d8737131e 0x2bd208fcedb0702) (w 0x20408f82ed0476 0x1df44c7875716fe 0x1c944c785ed03b6 0x85a08fc757142e)) (q (w 0x1ea4752828b0706 0x3e340edc7570e4a 0x12ac06f811f176e 0x11742ee40cb8196) (w 0x3b0c49840df822e 0x45c33c80df15f2 0x9a439d89cd037a 0x277c54d85ed03a2))) (q (q (w 0xef41e0897512aa 0x2bec5438e8f0102 0x10b4728411f8e4a 0x159433c86130d46) (w 0x1c2c0de8ddd1596 0xf044ef8a9b04d2 0x1c945438763077a 0x32c392811f15f6)) (q (w 0x85e7618934823f 0x2bf410b421f967e 0x30ec06f870b043e 0x198436681170102) (w 0x3a0a06fc3c712f2 0x238c46b8829154e 0x10dc3d142178e8a 0x37c1e98216843f))))) (q (q (q (q (w 0x25640e885ed0cc2 0x273c4bc811701de 0x2bf206fc7631e8e 0x50c333817d167e) (w 0x1f6c46b89cf0e8a 0x1c542bd8883154e 0x19d4780865708ae 0x14041648a0f1366)) (q (w 0x37c50887371db6 0x2041da83c70d9a 0x25640e885ed0d86 0x25e408b89cf01de) (w 0x27a206fc9cf1626 0x273c36180df0496 0x37e3ca80cb023e 0x3ee44e7411f8f32))) (q (q (w 0x32c3ca80df023e 0x2aac55384ca81bf 0x249402e8a4c823f 0x2d74418894a82fb) (w 0x285c4cc89ff07b6 0x33944f2898f0bda 0x85e06f80cb13ca 0x2792050c0470141)) (q (w 0x85c06580df1f72 0x2ff206fcc110197 0x2c0078a250852 0x33343ab87250022) (w 0x85c3658eb8842f 0x1a2433e84c30c32 0x169c1e88b2506b6 0x85e6d5872f0e4a)))) (q (q (q (w 0x349a125cdbb0ad9 0xf2c33d42698626 0x1d5c397821706e2 0xedc51242178e4a) (w 0xd641e8c65105db 0x1c943be872f042e 0x37e06f80cb0eae 0x85e08b810d1255)) (q (w 0x10de14082830801 0x37da265c6711965 0x20ac3ab87251d4a 0x37c06585018e5e) (w 0x10a4079856c81bf 0x22dc008800b001e 0x269a29ec7250d72 0x36ec2b245a78eae))) (q (q (w 0x177639287791c2a 0x522313c6891799 0x2d8c4f146519b36 0x1c2c3a385dc8cf7) (w 0x307c24946b98e0e 0xe745cb8e228e8f 0x1d6445b47998606 0x3742406cdd1082e)) (q (w 0x43433648318eb2 0x25ca480c45d112f 0x1d5c48085ed1f16 0x3bc61386c30e5e) (w 0x189c4dc8ad506c2 0x270a480c7250e5e 0x37c1ff89011d3e 0x32c06f83650196)))))) (q (q (q (q (q (w 0x26fc2d08d7e8197 0xdd436c811a81bf 0x10544df8df10c1e 0x1c943d48acb15f6) (w 0x105477f8dba87ff 0x1de43be8df51c26 0x240639287070e16 0x37c206fc0df07fd)) (q (w 0x32c06f43ff841e 0x253e06589be81bf 0x57a4cac4150c11 0xf6c1fd415f8e76) (w 0x62c09d824d1362 0x16840bc83cb08be 0x3b441c184c3079a 0x15c43b189b30b92))) (q (q (w 0x399c32c413b8a96 0x4ee35a87770276 0x1cdc3c486910c6d 0x2ad46a186cb0b3a) (w 0xdfc126c5230e4a 0x2b2c3bb86b30276 0x27244d7894f01be 0x37e0de872515f6)) (q (w 0x5bc00480e30495 0xdfc2a585c91da2 0x36ac5658fb9049a 0xed407787250eae) (w 0x37c4a7872515f6 0x2043b18b0a81bf 0x27d206fc0df0c36 0xe4408d82750606)))) (q (q (q (w 0x2a1c57d86cd0d2e 0x27d209dcc970502 0x4ec4ed424b86a2 0x4ee1ae872514ee) (w 0x37a126c3f11cd9 0x2fca09dc0cb0276 0x29c476386130a96 0x26142d38edb1cda)) (q (w 0x1ed454e891501ca 0x1d1447188d91052 0x2b2c3518dab0e4a 0xb2472740e58606) (w 0x3c3475283810482 0x1a5c5218edb00f6 0x1df43d48a6f0cce 0x27d407287250eae))) (q (q (w 0x283453789db02be 0xdca072c3630f52 0x1262120c7a902be 0x290c1d884730e2a) (w 0x197c33386971e02 0x46c4fa810d1d86 0xed44b286cd03be 0x1df412080ef0ec2)) (q (w 0x1d5c53787250f52 0x39453b8a0d1282 0x32c53b80df0276 0x2dac4ad828a81cb) (w 0x1ab4387875b0bce 0xe045b5413b8d02 0x1b2c37286e701ae 0x1a04406813b10da))))) (q (q (q (q (w 0x37c072813b8d5a 0x9061f7878881cb 0x1c942b786b31171 0x1d5c3db445f8986) (w 0x2e4446c87450ef6 0x2edc1c88f051546 0x12663928df1040a 0xa2c48a8f8d1255)) (q (w 0x172447183831052 0x199c73587450a96 0x24ec6d58afb0f52 0x1c9424c89351286) (w 0x172224cced10606 0x2c241e6854b0706 0x8146d58afb0f52 0x126439289311be2))) (q (q (w 0x130c6d581f88933 0x1ea40af41f98b42 0x3b440fc456f9266 0x13120fcc4990ade) (w 0x1b3447187891052 0xe0c3bd828b0e8a 0x12662a585c91cce 0x347c661866704e9)) (q (w 0x12661c883030932 0x28741e6818b0595 0x2384733838310a6 0x2c243a2854b0b92) (w 0x1ea424c8abb13aa 0x1c943ab8dab15f6 0x17474442cb9da2 0x21144f78f690fb6)))) (q (q (q (w 0xf2c0c588e312ee 0xf343a28f8d02f2 0x399c1c1877b0516 0x2bec3ab854b0b92) (w 0x3ca24cc7a90e4a 0x2c45c80110796 0x2bec24c872500ee 0x7e409f87251b56)) (q (w 0x7e60fc82cb1da2 0x5bc00480e31bcd 0x234a165c54b0b92 0x3a4333897d0d3e) (w 0x2c45c800f0022 0xb2c67c8d1f1986 0x3bc3928dab1f72 0x3a63618761050e))) (q (q (w 0x20ba24cc10d1d85 0x1d8417280e90d9a 0x15b2074c1f90d86 0x143c0c9847f1dba) (w 0x87475282cf0ce2 0x1ea438587370f12 0x1d5c57d8d430d96 0x15c429184bf0e4a)) (q (w 0x143c050847e83f3 0x1e2410e8213059e 0x148c26484bf1f72 0x19d436187610d9e) (w 0x1d8417286cf0dda 0x1b0c29185710143 0x13160fc80ef06c6 0x13142b7c59d1569)))))))) (q (q (q (q (q (q (q (w 0x1c947098452898b 0x3a626280e888a7 0x46c1b980ef0595 0xe0c2d086cd1f1a) (w 0x152c2e484c303b6 0x36ac57d87a911e6 0x37c07280e90e4a 0x3a60728ed10956)) (q (w 0x76e07284ab03f2 0x3bc36183630141 0x12ac06f857103b6 0x3b4407280e90a46) (w 0x28606f813b01ca 0x90206fc30304e9 0xf4c76f40e58daa 0x43446b8ceb18c2))) (q (q (w 0x3be2a5893681d3 0x3c3a09dc0cd01e5 0xdac4df41db98ae 0x1df20fcc0cb0142) (w 0x1cbc280836507a2 0x28419787250eae 0x26fa0fcc1f9129e 0x7e4120c9f506b2)) (q (w 0xca2065c0cb0142 0x37445b8899d0e1e 0x36d20fcc67d0d5a 0x1a3c5d142cb8e4a) (w 0x1acc38884528653 0x1c944ca877f0efa 0x32c2cf89b307a3 0x1c446fa44ab8142)))) (q (q (q (w 0x1dfc3be8dbb098b 0x117a280c32b01e2 0xdc46f8814f1a86 0x167c20186b9065e) (w 0x12ac05080cb173e 0x1ea45d08df68bcf 0x179c09f83710142 0x117a255c4ab0806)) (q (w 0x1c94280445f956a 0x32c2cf84ab08be 0x1ae43a7868b0142 0x284065859f0e4a) (w 0x12ae3838b1c88bf 0x167c3928ea918b1 0x167c0a786088a03 0x284065845f0a02))) (q (q (w 0x18de2cf8db28bcf 0x32bc4d446918e4a 0x131234fc7250eb2 0x1c943bf877d0c56) (w 0x167c3488995098b 0x22dc29e8ac88c57 0x18ac4d9453d8e4a 0x102c00784288c57)) (q (w 0x37d43988c4b0e22 0x3ae2205c8b70a7a 0x1a7c20586050a0a 0x100c1b887350e9e) (w 0x167c39285e70c56 0x14f605080cb08be 0x1c943be84c50955 0x1a146d944ab8b3e))))) (q (q (q (q (w 0x1404255832b0a7a 0x32c2cf872508be 0x197c6d9432b8142 0x24040a7837088bf) (w 0x1cd462c82cb1dfe 0x189c2cf87070e16 0x28406587250656 0x32c2cf87250666)) (q (w 0x2f4a165c32b0142 0xcac16589370e16 0x15cc050c0a10196 0xb2e074893c8197) (w 0x32c333874506d2 0x28245438a5708ba 0xcae05080810f2a 0x32c195835113e1))) (q (q (w 0x28404087951412 0x2ec454b870c8657 0x19d461a433391ae 0x274c5d144ab94ae) (w 0xcac52e85710d16 0x28451f8a5514a6 0x1232195c0cb0102 0x346427b896b043e)) (q (w 0x32ac14482bd0d56 0x12ac22e86130e1a 0x23845538bb110a6 0x23ec3a2884311ae) (w 0x1d8c201879b11fa 0x199c04080a1143e 0x1e2437e85a6843f 0x1be46b3428997a2)))) (q (q (q (w 0xa244c08117122a 0x284040870d0d82 0xa247338a568513 0x235c4148aa71762) (w 0x87c504874511c6 0x17dc05080810eae 0xccc3a2421f8cce 0x199c39d837714ae)) (q (w 0x284040821f13e2 0x295451f8a5d0196 0x87e19580810142 0x87a144c6c30ec1) (w 0x1a045bc421f973a 0x282457382fb0eae 0x1c8c30d87630f2a 0xcac1b58a5c8657))) (q (q (w 0x87e0de821e8657 0x2e3a199c3690195 0x15413d84b70062 0x3d0c20c81cb028e) (w 0xcdc22b83d30486 0x16cc08680e91e1e 0x20a43ed8333127a 0xc0c330874511c6)) (q (w 0x2d944eb89f114ae 0xd741a8868d05f6 0x32c10f857114ba 0xdac04080a114aa) (w 0x204529832b0196 0x3cc2018c0cb0142 0x128408f827b102e 0x30ec37689810592)))))) (q (q (q (q (q (w 0x2f7c5b586cd1056 0xc0c3978391076e 0x4345d1879912c2 0xd644f8836f127a) (w 0x120c642836513ae 0x28243ca8a5d043e 0x20452980cb0062 0x1fa43ab877d0142)) (q (w 0x294c0188a090f2a 0x1812018c0a10102 0x14cc2fb8483164e 0x12640e58c86823f) (w 0x1d0c2b8811f127a 0x284040821f0062 0x47c0af89f0823f 0x14cc45680a10102))) (q (q (w 0x32c10f868d0062 0x29545438a570cc2 0x2fa08fc0a10102 0x20408f8a5d0d1e) (w 0x32c018821f0142 0xbac0104031837a 0x19cc20940218502 0xf041de8f268143)) (q (w 0x1ab46e88b710e1e 0x32e0f08ab8817f 0x47e22285a50ac9 0x1f7a010c0a30041) (w 0x1a6a0afc7ab1b7e 0x1c3454241138226 0xaf4462421f8d2a 0x87c3868cab100e)))) (q (q (q (w 0xbae34685c2843f 0x1ffa195c45d01d1 0x111425343339096 0x16403243b78d0e) (w 0x104e3438b0680b3 0x128627384e50c5d 0x2a9c5b1863f0af5 0x28443308a0e8957)) (q (w 0x14060058428898b 0x14f64ef866513a9 0x1c5c3848265068d 0x4be097842a8ae7) (w 0x354a2e1cc891365 0x169c73840e781ce 0x179e2a58c188b4f 0x18ae25680470945))) (q (q (w 0x2a347ca1d01d1 0x3582348c5210a56 0x151c69c469580b6 0x11745ec8f388d37) (w 0x318419886488d3f 0x310c3d143319762 0x14c23d46498ffa 0x1a7a367c6550cae)) (q (w 0x15fa34fcaa71762 0xa1414546d58b26 0x1d743af873f0caa 0x1b146ea8f230e1e) (w 0xd043c3473187d6 0x15fa3adc7410e6b 0x1d123b0c5490b16 0x10cc34947779a36))))) (q (q (q (q (w 0x1ede36388dc8f37 0x50a3efc7030afd 0x10920d3c1a7035a 0x2f2c2ad41ad9b3a) (w 0x159c07385648ffb 0x1386270808281cf 0x15d226dc4db0d51 0x15d627b84f50dea)) (q (w 0x195c32a805304b9 0xc845e0877484bb 0x862354c3a90bca 0x14fc3ec887717c6) (w 0x1ffe7168c648433 0x34c1c1818b02dd 0x14cc2614807836a 0x3072421ca5d101b))) (q (q (w 0x10cc33186130d46 0x115c54087791512 0x16046e886fd0e7a 0x2c3c0da8a4d1226) (w 0x210c0408a6b1cde 0x182430285110eb2 0x349464082509087 0x299453184330cc6)) (q (w 0x282c520891b127e 0x2c946e886e11c2e 0x1d6438d87790d46 0x385c2618a50908b) (w 0x1de429988450dc2 0xc4261c7590e36 0x7ec10086051086 0x1dda421c60903fe)))) (q (q (q (w 0x2904531805d0cce 0xb541454845927e 0x244c2c0873d1e42 0x211448d484b8992) (w 0x1b8c36c884b1173 0x6e40db8b0f1ba2 0x210c018816b036a 0x18240ff81cb03f6)) (q (w 0x1de43be82ad0c0a 0x169c2e541b78eb2 0x21120dbc759036e 0x6d42c1891b0a66) (w 0x1bf438187230b96 0x7fc4218031036e 0x72c302875903f6 0x41476141b78c12))) (q (q (w 0x1604006847c8373 0x169e1c1880702de 0x286a421c16708f9 0x169e2d3877d0dfa) (w 0x153c73788459cce 0x13243048205036e 0x9ba425cb0f0eb2 0x382c69248c5873a)) (q (w 0x37445318e6714ca 0x276439387790d46 0x298c3338433118a 0x212c5058a4112c6) (w 0x1d6470f82051ba2 0x212e58780810c12 0x4dc23e873f0515 0x1b84489857f02ce))))))) (q (q (q (q (q (q (w 0x1df43bf86fd0d6a 0x39bc0b2818b101e 0x181430484c90a9e 0x1cfe3ac8163036e) (w 0x22e246ec05d0eed 0x72c109873f0102 0x212c58781b70c12 0x181429c87591ba2)) (q (w 0x4dc1a8892e8427 0x1cf4489816701a6 0x24fc2a78e6f0b4e 0x2c3c04081b70992) (w 0x1824109820b0eb2 0xd0c32b48b99096 0x203c3bf86e10db2 0x59c0698807026e))) (q (q (w 0x39bc2d3873d1226 0xd0e3ac84c90a9e 0x182410581b70c0a 0x199c2198c208dc3) (w 0x246c5318a4100ba 0x14e410988b90dc2 0x18240e587591ba2 0x212c04086050a22)) (q (w 0xd0c3044213961e 0xd0e39f81b70c0a 0x1df429c84150985 0xd0c53587590e36) (w 0x84c04086050c12 0x29aa261c6050a66 0x52c48946e19786 0x153c73785a70e7a)))) (q (q (q (w 0x130c1028b0f0dc2 0x1d6426480810426 0x2112109c1b70c12 0x153c7378343040a) (w 0x6dc30487590992 0xd0e0188a50836f 0x6dc1098605101a 0x124a0dbc6050a66)) (q (w 0x1f6c42981471b26 0x1d14109c8e311c2 0x14cc6438a3f00ba 0x1d0c0db85110c06) (w 0x130e49e891903a6 0x24f40e9823f147d 0x27c211fc8e30fb6 0x164c52884991ece))) (q (q (w 0x24f40e98745047e 0x182c0c5877f0d6a 0x24643ac81b70986 0x39bc1a1423f8b8e) (w 0x1ce41a1423f847e 0x8fe4c0888b047e 0x8fe11f8cd70685 0x12663308dd114a9)) (q (w 0x164c261cdd11479 0x6dc11f803114a2 0x27c266423f8eb2 0x26f4227891b05c6) (w 0x1254531805500ba 0x238454e88531a4a 0x2994332874511b2 0x15b4288842d016e))))) (q (q (q (q (w 0x63c0c886a30c16 0x172c43983830316 0x290449f877d0ef2 0x1c942ce854b0b16) (w 0x1d640b1823f0062 0xd444de409f836e 0x15b46e88dba816f 0x63e6e88a628317)) (q (w 0x2dc4f941918cce 0x64413a8303047f 0xe441c182ad079a 0x1df43bc8a410b96) (w 0x2764392859d0a96 0x27c0db875914a2 0x3e3c3be41918062 0x38c0c542e38eb2))) (q (q (w 0x172c171816f0012 0xc4528859d0a96 0x34b43be8779076a 0x6dc3ac87630322) (w 0xad4374418b813e 0x2ec40a48035081a 0x3b0c42087db0f6a 0x1d145b988e311ae)) (q (w 0x2f4452b82d11d4a 0x1ce46708e6714aa 0x287c52c8ed31ba2 0x2dcc3be41918986) (w 0x6460c88391073a 0x2cac4f881b91301 0xb8e3be86fd18e2 0x23c19382970301)))) (q (q (q (w 0xd402d87b50fd6 0x1d14761877711c6 0xb8c1c888b10566 0x6445048b7d13ae) (w 0x130c50f8a59147e 0x64639c8b2a8303 0x7340ef89811412 0x54c49e89610302)) (q (w 0x62c2c98e6f0b16 0x27e0db8759013e 0x27c2d085970685 0x754483409f836e) (w 0x74c488418183ce 0xd1a0c0c18112f2 0xf043bf418b80a6 0x27621a1c6b505c7))) (q (q (w 0x1fa21c1c9d70102 0x26f200eca6b003a 0x11a42bf43b58062 0x1d8477781708783) (w 0x1d042a4858b1552 0xd4401889bb137a 0xf36326861882e3 0x298a261c4331a49)) (q (w 0x2044de45a78d5a 0x5c61a881710b8f 0x10a21e0c5930781 0xf046d18eef1b3a) (w 0x1d042c9851f08d2 0x5c651a81708783 0x26ba326cc231371 0x26ea39fc3510692)))))) (q (q (q (q (q (w 0x20471f48078b8e 0x38245ee480d9aa2 0x211639c8bd0901f 0x2baa425c20f1259) (w 0x1bf43ef48738dfa 0x1b5639c86d48fbf 0x1de245cc70719a1 0x22e645c88731702)) (q (w 0x1b4636884751ca5 0x240609a812d0849 0x1892483c3a91545 0xbdc0634225844a) (w 0x9c13d494f8a6e 0x3124adc2350c6a 0x14c267496b8422 0x22dc2b240539e56))) (q (q (w 0x19d454949778e52 0xd400d8420932b 0x50c0a485610ab6 0xdc01c8646933b) (w 0x15fa01bc837028e 0x297a01cc4270852 0x170410f49a78f26 0x2a9c5d884311ace)) (q (w 0x1f543e984f5153a 0x18ec55081470e8e 0x13d622e86630c26 0x76a09cc0cd0271) (w 0x2b746b341db8606 0x1f543e98b91154e 0x3a6c0d645c18222 0x1cf4247859b0946)))) (q (q (q (w 0xc44ec41ad88de 0x18d473c87a6891f 0x22423d3c67d0e3a 0x116c24648918d1a) (w 0x150c2ad44f789ee 0x26de23e85889353 0x1e1c3c487110d96 0x140c23e49d38e72)) (q (w 0x2a7462e89ac93c3 0x38124f1c2271722 0x804306487190e2 0x160c2bf813713c2) (w 0x27ee1818d3a93db 0x27b428483eb0f11 0x188a4f6c73908fa 0x28561c886f51756))) (q (q (w 0x4cc04e4a2f86fa 0x1ccc2ca857e813b 0xca62cc8328946b 0x50a51ec72d0ac9) (w 0xa9c09b4a4b83ae 0x1c7c2b24a5b99e6 0x1d7c3378e5294d3 0x1b1433a870f0eba)) (q (w 0xc454a466f9cce 0x2a3e29c8c7494ff 0x1684594843314a1 0x2ed456d4a938bee) (w 0x103254bcb391722 0x2104309869d056a 0x2a7e46b8bb111c6 0x4f6322813d1001))))) (q (q (q (q (w 0x191629f88711545 0x1a7a3ffc3a90ffd 0x1eda34fc05b00ae 0x1abc31747b788ea) (w 0x86c0a348018cfa 0x2082438c057048e 0x14242c0482187c2 0x15343968da09543)) (q (w 0x17e0f8805e9583 0x2a746658a150ab9 0x10b479e4a159672 0x1be425d4ac38aba) (w 0x1bc435444bb8de6 0x385a354c4bb0ffe 0x3292379c5990d12 0x3442134ac98e36))) (q (q (w 0x1adc24340d1805a 0x1abc34086ee95ab 0x2bae090858495bb 0x2be66a384690015) (w 0x2aa342c685135d 0x48447242d385a6 0x59c4cb847c95fb 0x1c0c3a487df1cce)) (q (w 0x2bf2585c7330dfe 0x1ec4d74afd824e 0x36642a38abc961b 0x1a143294b198616) (w 0x3acc21b84ca8d0b 0x132e4f3835b15a2 0x1d5c1b883290bb9 0x1a142a4858f13ce)))) (q (q (q (w 0xf342c243298996 0xcf619e83410e32 0xcf419487a91535 0x194c3ab872f16de) (w 0x1a142a4858f13ce 0x279c24789e71bee 0xcf6168828a8653 0xe0c14388c11449)) (q (w 0x3a944f3872f0652 0xd644f3875716de 0xe0c6708bd5135e 0x3ca194c32913ce) (w 0x14b45844383800e 0x1c7458543cd8a46 0x193c51a44cb9d0a 0xcf22eec7111cbe))) (q (q (w 0xe0437786ed055a 0x11862308490867b 0x1062248cbd513c9 0x1c7c313464f875e) (w 0x1a1633e874e8c4f 0x3642460c1611611 0x14ac6ec4ad188ae 0xba445882989617)) (q (w 0x15a406685828533 0xba639e87290a92 0x3d7a3dbc73d0f6d 0xba44724b218d5e) (w 0x185c4d78f070f7e 0xba6268865f0a7a 0xba455d8d090cf1 0x3df460a83b085d3))))))))) (q (q (q (q (q (q (q (q (w 0x26bc78387bf11ca 0x2aec39e86170e52 0x1524174858d0a7a 0x30ac23e42e98cbe) (w 0x1622268ceb10763 0xb4a3dfc1330e82 0x15c3d242d38a1a 0x44eb450d80b6)) (q (w 0x2c962cb85a113b2 0x2bba209c2350825 0x3782577c9db0f2a 0x11ea593c59b0e82) (w 0x2aec594cf2b00a6 0x1e444f34abb8a7a 0x2a960608aa49657 0x1a1259ec5050a06))) (q (q (w 0x15242bf46858e3a 0x370259fc7330b1e 0x22c44d54b439a2a 0x2d1609588e49357) (w 0x1562202c7390809 0x14d4067434d869a 0x1a603980688a6b 0x1ce2478e4713b5)) (q (w 0x1ca2acc795139d 0x1d8c19489e50f2a 0x356c2078ed880e7 0x1cc4e78b4b8e72) (w 0x2ccc5194073891e 0x2e5458484650efe 0xbfc771446597be 0x2d8636588449467)))) (q (q (q (w 0x18123dbc66b0f6d 0x279459281b7079a 0x1562592c7630652 0x1acc2acc77f081e) (w 0xa2c35a855896cb 0x1c0c39c8bb3071a 0x21143668ce11d4a 0xca44f28757091e)) (q (w 0x2d9458445598ec6 0x279424787390ab2 0x2bba2acc7630652 0x1cc4ea8667164a) (w 0x1d8c19489e513ba 0x2760f9809c95df 0x2d962b8848f1ee5 0x340a5b3c7391ab5))) (q (q (w 0x2de639c8b67081e 0x243409883f119e1 0x72c0eb81e912ea 0x1ac23683b696fb) (w 0x1534070856c876f 0x27522b6c729088a 0x1e4c4ed4b0d961a 0x2c067e28b0096ff)) (q (w 0x2c044f387251c25 0x2b3c57e85910a92 0x21222c8c5490b22 0x334213484981da) (w 0x2c0659f8dad0846 0xe0a59fc1311689 0x7a47564383801a 0x70c05288c0968b))))) (q (q (q (q (w 0xefc0cf41c7838e 0x25540e383e50112 0x75c0f089cf12ea 0x304a0e3c1cb03d6) (w 0xb9e17382f3075e 0x239405e806d135d 0x65c1d7815d0146 0x1822051c849033e)) (q (w 0xb9c051415d8b16 0x276c0eb897516fa 0x164449881cb02ba 0x21c59f81c68147) (w 0x75c4ba80a30116 0x5744ed8b7d1092 0x25542c889310396 0x276c0f4890d03c2))) (q (q (w 0x164449881cb02ba 0x275402e8746810f 0x243428884571262 0x3ec30282110a66) (w 0x162c56787610c12 0xba439c85910a92 0x58a043c0870922 0x1d5c401408b8eba)) (q (w 0x36220cbc7250147 0x15242c78e151602 0x71e5bb878c833f 0x2fa2055c2cf0155) (w 0x2ce444d87b51796 0xe243d642e9912a 0x2ec441b86e885e7 0x235c54f8ec30f6a)))) (q (q (q (w 0xe443a2893d11c6 0x182c3bf85970396 0x2dcc29686b30c0a 0x12640518e3f14aa) (w 0x2d8439c809f037a 0x294c018875714a2 0x29643c8879514be 0xdc7514499943e)) (q (w 0x114201bc613056a 0x272a015c02b09d6 0x1d7c5b5442f885e 0x15d2275c6ed0f06) (w 0xa843d644f389e6 0x19340a242a18702 0x87e31d821e8aeb 0x3f607e81030f49))) (q (q (w 0x37a2081c78f137d 0x153c5f345918e56 0x78e3af81e28c9b 0x1ba649e8081127d) (w 0xc7c4758c511431 0x200e29f87fe8f5b 0x29aa26cc4d90f09 0x13ba41bca5d0102)) (q (w 0xccc00240298052 0x1af4171400588ce 0xcce33789b285c7 0x119e3258dc515e1) (w 0x348c73382c717f1 0x212631f83388d7b 0xdf2460c7391921 0x16c3fa879f0a86)))))) (q (q (q (q (q (w 0x314c19c48e580ae 0x7250fc53f021a 0xa74270401d8e36 0x47e394811e89c3) (w 0x31ba54fc59d16b5 0x167c5344b3f8eba 0x200638e880094d3 0x2a4a585c67f1615)) (q (w 0x15445754a938b2e 0x7e638e81f895d7 0x2652398c73b0e61 0xa8419e49958e0e) (w 0x78e38781e2867b 0xb9a002c0410009 0x43433d4041840e 0x39e39480e685cf))) (q (q (w 0x21c20e2c5070389 0x107403045078212 0x10764f6847e80c3 0x2a2a01bc661006d) (w 0x2a0a33dca4f0cca 0x348a438ca8b0cc2 0x19944fc49ed8a66 0x13e40024b5b93de)) (q (w 0x14fc43e8e051532 0x1dc42ad4005821a 0x145c88b391546 0xc0c4428337066a) (w 0x15e2002c10d0a7e 0x197c29f81450456 0x8ae43e87d50002 0xa635780290f79)))) (q (q (q (w 0x8242ec2f510b9 0x359458583ad0776 0x1104590402185fe 0x2c2138f2a8777) (w 0x11ac54cc011001e 0x11ae30b80010cbe 0xa2590c3030ffd 0x11ac22083bb0e56)) (q (w 0x399a1ddc66f0a66 0x12ec3ff446b8eba 0xeee23583ba8977 0x1dc420c81cb1865) (w 0xd744aa87e30722 0xbec37786b11536 0x432f853f12a6 0x355a5b5c10d0a66))) (q (q (w 0x61413e876f10ae 0x5c0ad851d07c6 0x1a843ee886b106a 0x10b4446888f1126) (w 0x17cc19c8d990ea6 0x13e431f863d094e 0x344c702805508ae 0x20a43ed87eb154e)) (q (w 0x21bc43a81dd039a 0x318c6398c3310f2 0x14fc2fb8b6b0bca 0x14cc24180010cbe) (w 0x820c2c791021a 0x73448f898907e2 0x277c61981cb03ba 0x2a144b480050bca))))) (q (q (q (q (w 0x120c29f8d77030a 0x16e41dd861b0a66 0x1e1a002c10d0006 0xf4c119842d168e) (w 0x2ce419c89cf0aba 0x1dc43ea863f0fc6 0x22146198ab9185a 0x43430d865f0a7e)) (q (w 0x1e4400089b31426 0x284430581cb0043 0xeec2998791000a 0x273a002c75d0006) (w 0x80c4d983631642 0xd744984203926a 0xbec37786a30976 0x3e246bb8929125e))) (q (q (w 0x80a13ec5330cbe 0x17dc002827d0f22 0x16241853f0002 0xd7450c84090285) (w 0xce419b830313ce 0x1f6c5538e050c7e 0x272c43c886f1052 0x8cc5a3427d821a)) (q (w 0xf4c181878713ce 0x30b21f1c339066e 0x182c0e583e30c7e 0x9f4442855d085a) (w 0x272c7d2894d021a 0x2040028a911516 0x14cc000865f0a7e 0x1d7400183bb0c36)))) (q (q (q (w 0x1a8c25d89cc800b 0xbec4ab86ef06ba 0x14fc3c889e91aee 0x280429980010cbe) (w 0x1600289b10102 0x37fc17887d11365 0x1d743c38ba10d62 0x204002873b167e)) (q (w 0x10e2002c0010cbe 0x1b2c7b584411f02 0x197c299873b09d6 0x20400089cb000a) (w 0xf4c4248c2c84fb 0xbf43c482eb0302 0x197c2af86cb05f6 0x101c78743e3821a))) (q (q (w 0xbec4f38a190fc6 0x3dac3de8b0b0466 0x2534086888507c6 0x272c13e8a011f4a) (w 0x2045488a3b1516 0x141dd861b0002 0x1ed45b689ce84fb 0x14fc70288830f22)) (q (w 0x129c22b8fbf1f86 0x432f82fb04e2 0x1ef411982210882 0xf8e2af8e6a84e3) (w 0x1f8c11587710f61 0x434212835d1612 0x44005800f19f2 0x1429f855f00ee))))))) (q (q (q (q (q (q (w 0x14cc000865f1616 0x2c2c1f1827d0f22 0x1de00280010cbe 0x2fe417581810041) (w 0x24d467c89e91422 0xc00283bb0f22 0xbf417882e505f6 0x1dc299827d04e2)) (q (w 0x6142998d768043 0xeec4e187911366 0x14fc63e407784fa 0x9f403b85d1021a) (w 0x15458b837e8303 0x1f6c4b98d13049a 0x156c63988790bde 0x1dc2e8818108ae))) (q (q (w 0x24bc08687911366 0x197c29f80211362 0x9f400285330002 0x1ef41bf40218006) (w 0x37fc36582f1053e 0x122429986b10546 0x8400280778cbe 0x1dc4f440218002)) (q (w 0x120c2fb8f890406 0x429f8791027e 0x16010827d000a 0x82c010c0db0831) (w 0x1aa41ae89de80ef 0x1adc54d807712d2 0x1bbc351808110e2 0x197c002865905f6)))) (q (q (q (w 0x25a203bc5330002 0x24e44c48d77087e 0x1afc15683511cd2 0x204438853f00ee) (w 0x197c3778f89064a 0x432c82fb0a66 0xd7433c4077800a 0x1a8c04088710d52)) (q (w 0x1432c82fb0dde 0x60600085330cbe 0x1f8c44288650669 0x3a4c4ee810d0606) (w 0x259c105835106ba 0x198453e8a2b0302 0x3e2417d832500ee 0x1de00280010cb2))) (q (q (w 0x21c403b87910989 0x1de00280810002 0x1e446918dd51365 0x2fda0c0c65f1396) (w 0x6046b886c51776 0x348a0c2c5330cbe 0x1e4449a82039baa 0x197c0408185129a)) (q (w 0x1dc00285330002 0x2043378180800b 0x1de03b85330002 0x1c3c5fc82c50cad) (w 0x199c68f41818e6e 0x148c2968cc31532 0x197c362846b0546 0x2b7c1a28786830b))))) (q (q (q (q (w 0x9c3ae827b04c2 0x14b422880070016 0x3e0411886ef0a46 0x37943bd82f10d62) (w 0x61632f8281030a 0x155400080770912 0x19a425e8bf88457 0x1b143378e670f12)) (q (w 0x1abc1318e9884e3 0x18d2131c6e50dda 0x98c296845104ca 0x1c3c186fd0e12) (w 0x1554164826117f2 0x45c5ac42638f12 0x8cc29e8bbf196a 0x1d743c18b470442))) (q (q (w 0x148c296800f08a2 0x1dec6f2865f0102 0xf4c115827116b6 0x6143c485af1536) (w 0x1c2aa800100ee 0x2b1c5ac8cb484fb 0x1eb440b8aab066a 0x182c2da8205053f)) (q (w 0xc0c2e4800f156a 0x18d411082330a7a 0xbcc37e870908a2 0x1b9437684eb0d5e) (w 0x2042b8800704fa 0x1dec6f2865f0e86 0x304115827116b6 0x1e242d78a9b07a6)))) (q (q (q (w 0x15540008077030a 0x3dbc3328cc284fb 0xb3c17e80a6855b 0x29e291850f0dda) (w 0x23bc1818081053d 0x8cc11a853d099a 0x2d6c3bd8de50442 0xa7e0008077055a)) (q (w 0x11444ad82f30b91 0x1bf4384829f0c6a 0x29c156875d0f06 0x98c13e847f1336) (w 0x3041e98a9b0b5e 0x379432f85710f12 0x15540c282710ef6 0x29e00080770456))) (q (q (w 0x98e4af866512d1 0x23ac3c88cbd1321 0x1ffc50c427d8102 0x204000826304fa) (w 0x67213ec3030a7e 0x1c5401786350056 0xe041c48b330b92 0xbc38a85c8858b)) (q (w 0x9f429e872b065a 0x2d6c3bd865f058a 0x9c436582ad0456 0xe041c485af1536) (w 0x29c366828b070e 0x403b8555030a 0x67410280f6805f 0x9f444580950336)))))) (q (q (q (q (q (w 0x8d414f853d001a 0xe241c0802f0466 0x37941e98a9b0b5e 0xa2c1158b5b0ef6) (w 0x29c36586cd17f2 0x1dc2aa818504e2 0x83c2da402f8002 0x594305860504fa)) (q (w 0x15542b8874302d6 0x18bc36c85c900ee 0x8cc11a853d08a2 0x2d6c3bd8de50cbe) (w 0xab4366828b0456 0x1bf413880a70d96 0xbc658870b0e12 0x403b8555030a))) (q (q (w 0x1b6c0038dbc812b 0x2d1c3188451004e 0x32c437e8709012a 0x3794115865f005e) (w 0x15540c282710ef6 0x29c36680770002 0x7ec13e853c805f 0x18142da8363040a)) (q (w 0x2d6c2b887430c16 0x14b456e82fb0456 0x9c46f2802f0ef6 0x1dc0008555030a) (w 0x1de17d8668805f 0x25629685231a3d 0x29e531808114a9 0x1d04006812d136d)))) (q (q (q (w 0x28240178a0a81ef 0xea41904165942e 0xdec1bc8334833b 0x9c639c81668457) (w 0x3a12070c0e10c51 0xc4532427d8cfa 0x397c23e8a34853f 0x139c29487790e22)) (q (w 0xab625f85950e36 0xa7c162c5950c09 0xab459e8f6e859f 0xa7c2ca81b7059e) (w 0x3dbc59e8604855b 0xb3e14f81b712f6 0xbae296821d1edd 0x1f52179c29f19ae))) (q (q (w 0x9442198345942a 0x277c6e88a7b0ef6 0x291c17587591662 0x295c2cb89450c16) (w 0xb3c14f85930b16 0x222c48f82ad1512 0x34745b8877a85d7 0x5c41e189f9020a)) (q (w 0x26240e982eb1422 0x291c02e860b05e6 0xa7c2c98597128a 0x247c1568a89059e) (w 0x1ab419d42eb9116 0x197c3bd8de507ba 0xbcc0e588dc85e7 0x247c2cb89450c06))))) (q (q (q (q (w 0xb3c2c98a471116 0xbac1568a89053e 0x39543ad8436855b 0x34c168816f0516) (w 0x1e0c3c381b5071a 0x244c2a7875d0b92 0x181459e87331ed6 0x1654302852d0b2a)) (q (w 0x1182167c5950c12 0x13dc42d84210a1a 0x1f7a175c5410a86 0xdac50c42f39086) (w 0xde629f837c8677 0x26444b780b5149d 0xec73e885f0cc6 0xdac1ac8a191402))) (q (q (w 0x2dbc4e58a91085e 0x1c7c52f871d1506 0x21ba1bdc2cf14da 0x8641bc882708b2) (w 0x2a44527836f129a 0x2a0c38086fd1476 0x297c29f87490e3a 0x29b45b783030e3e)) (q (w 0x39f474e8990870f 0xcec217885f12de 0xd6450083870b52 0xb3c536837b1516) (w 0x29b21bdcb6f1396 0xd64500810d12a2 0x3ec38189cb085e 0x122c0a2437b86f6)))) (q (q (q (w 0x220c3ed894d0e96 0x293c52f853f1ace 0xeee3458e84870f 0x297a1f1c05d124d) (w 0x272c345837b0c6e 0xdec2d48e8c880f 0xe1c3378a8a86f7 0x101c2aa803b06f6)) (q (w 0x28041678a6d021a 0xdbc1b583591432 0xee54889cb085e 0x1972167c52d1ed5) (w 0x16a429a437b8e1e 0x101e0f48926870f 0x2a5221bc1e11d85 0x30ca21cc03b005e))) (q (q (w 0x10fe29f8abf0bf2 0x116650083511395 0x29e469e843f021a 0xeba21fca950872) (w 0xfc46b284619f1a 0x7ac50c81e9124e 0x75c4c881e112de 0x10fe21c8a79087e)) (q (w 0x10e453c83691a79 0x10fe21f894d152a 0x2a6a23fcd3d14f1 0xbec5108cbf0d62) (w 0x10fe21f89ca8917 0x10fa25dc75d0f0d 0xe6c76244bd885e 0x7ac29f810d1572)))))))) (q (q (q (q (q (q (w 0x29e451d8a911112 0x12f44e5843f0872 0xcee4e5843f0676 0x272c19d83650651) (w 0x152c71d439b887e 0x15042a181ee8873 0x2b3a0f7c5610ab6 0x10fe2cb81210aa2)) (q (w 0x15841be84df0841 0x13b435f44bd8866 0x14f45ae44df855e 0x2caa275c63b0906) (w 0xa8c35e44ed891e 0x1b142358789079a 0x275c586861489f3 0x2bf42148ace8a1f))) (q (q (w 0x3e644ec8471087e 0x143c2d589af005e 0x14f433c84eb096a 0x279432f84f913be) (w 0x74c4ba443f95fe 0x2a9c624833488e3 0x1a2c76044b59556 0x38ac13b8fb089d7)) (q (w 0x16a45e98533140a 0x13ac345863b143a 0x19bc4ef427788ae 0x243213bc72f04ee) (w 0x255443f88e91cb2 0x12444e7832918c6 0x2ce43ed810d0e86 0x9dc702888310fa)))) (q (q (q (w 0x24c427589d70a7e 0x30b227cc9cd15fe 0x13e44ea85a91c32 0x2bfc49889cd04ee) (w 0x9de1ac84eb13ae 0x26ba275c6dd0c09 0xb144ec427784ee 0x1c7413e42c584ee)) (q (w 0xbce38182f284fb 0xd642e581b51c89 0x30ac2a783bb0dfe 0xf344d786091226) (w 0x16543998aff058a 0x4da0dac27713b2 0x2c042b442778012 0x6d45bf42c58a92))) (q (q (w 0x1d0c24889cf0652 0x239437a8c2e836b 0xca60a4837d00b6 0xd444e783771655) (w 0x2f821bbc1b513ca 0x26ba248c28b17f2 0x2a74194437786ee 0x238c46c87db1672)) (q (w 0x7544eb8c0d0e8a 0x37744988197037a 0x1cec4ea853d164a 0x279c0e089db00e6) (w 0xcbc4e887910f2a 0x7060da89e506ee 0x13621bbc02b0561 0x190c32386c10486))))) (q (q (q (q (w 0x70416144d98e76 0x41c2bd41c1935e 0x13e607d8ec28587 0x276a287c3d90f99) (w 0x14760da89e516ca 0x1e3c4f38b610ab1 0x27644ed81b513ca 0x19d4691451d8a3a)) (q (w 0x37c428e453585f6 0xbc49689d88a83 0x6d44f2854113ae 0x2c944f345418a3a) (w 0x6d44f2843f0f22 0x123a21fc9cf0a3a 0x77c194448f908a 0x275c4aa8c0d0653))) (q (q (w 0x119430d866113aa 0x279c6ee8073032e 0x6d44f289cf13a2 0x1b2c366843f1262) (w 0x2ce447187db0e72 0x2792039c8d9153a 0x277c03981b51f82 0x19843c88ddc80e7)) (q (w 0x1cc0da89e50e8a 0x2792039c9df139e 0x273c03981b509da 0x10fe2478b2a80e7) (w 0x6d44f289cf00e6 0x1cc362843e80e7 0x1ce0da89e5139e 0x6d44f2853d0d1d)))) (q (q (q (w 0x10fe4ef81c1139a 0x174109819108e1 0xf34486854f0eba 0x147403985110a72) (w 0x21c28e41918e72 0x197c43d8d1c810f 0x1bb44ea81cb0422 0x1b2c2b7860b1abe)) (q (w 0x279428e80730a46 0x19bc4d743cd836a 0x276428e8ed1087e 0x27943a28073010e) (w 0x2aec4f24465836a 0xf342328ed1036a 0x27344ec810d0a3a 0xf3603980870382))) (q (q (w 0x279429e89370cf1 0x10fa232c51d036a 0x147423287451da2 0x1c2c39b81b513ca) (w 0x1cc04389d9079a 0x6147038678810f 0x19bc0398b670cbe 0x27944eb802f13b2)) (q (w 0x25d21e6c51d036a 0x72c1008ec3020a 0x391c4ea81910c16 0x27644d783cd0e8a) (w 0x1cc04389d7005e 0x27340da89e50a3a 0x14b456e40878382 0x6d60848aac8323)))))) (q (q (q (q (w 0x21c4988ba50a81 0x14742fb80730806 0x1740e98d1c80e7 0x7062858f3e810f) (w 0x20321e6c3691379 0x25e45a81b7012e 0xf4c1f88cff1305 0x1d0c2aa818c887f)) (q (w 0x1cc1c880de831b 0x29443928b1515f6 0xf340b889f3031a 0x30d433a89bc831b) (w 0x2a6c5f8446594ca 0x1cc456830304ea 0x26f41ae868d05f6 0x5c44f9818d0a66))) (q (q (w 0x290405d89aa831b 0x19843328a63137a 0x63a0c6c465031a 0x2bba0c7c7570cc2) (w 0x1c9c1c884331996 0x1de43bf8a510b6a 0x14b43598dab0c1e 0x298c52087571aa2)) (q (w 0x13fc54b896288e3 0x21cc3938bd100e6 0x10cc26186a30ef2 0x874238809f0c16) (w 0x213452087570e86 0x298c3a288d9153a 0xa843754471831e 0x354429686b30efe)))) (q (q (q (w 0x3b6c23586c514ea 0x282c0de847114ca 0xd7c039418d831a 0x106436e80da86bf) (w 0x241c21f89630f12 0x10845ff44718606 0x13dc52882270eda 0x2a4c2d08fa91a4a)) (q (w 0x10c45a18471127e 0x2ce454e8bb110a6 0x235c47088290f6a 0xc0c3a288e311b2) (w 0x299c1ae82fb00e6 0x282c59f89f30c12 0x184c0c68a6d0f22 0x298c2358a650cc2))) (q (q (w 0x354430585331482 0x11c64de8c67043a 0x106435483af12c5 0x1cc6ff8a9b0d46) (w 0xd7417d80bb1c0e 0x106205dc67f137a 0x238c1c88829087e 0x1994181874504ea)) (w 0xd7417d8a6500e6 0x2ec52089bd0916 0x177 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,1491011),(2,8301940123220692344856),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,99135754514013029111234565),(14,139104664338552),(16,70126110122245297188110493),(20,69218677941820621109756072),(21,116561655931021),(23,123703179010133),(24,2072663),(27,267912981744197853446667490079932874035512915261538308),(28,9076770979991910400132),(29,138555177050236),(31,4665511347147453021144332090482857),(32,7121240437007643189388),(37,569520426900938313425690534038),(41,15504023687),(44,17614360255194815450199046304487841801),(47,87421711753363),(48,762601289891228060355339108358),(50,262474421489161483201370275844),(52,950370032562618505),(55,5030552625516973389041000359534712),(57,1474612),(59,8412616123651780976745),(64,16979255381),(66,12952993816),(67,36573843294889681027776529),(69,14698127507),(71,6247244621162532862840330510188548),(74,1026944424730042468),(75,76472860098353646083317920),(78,7932924204995587580049),(79,1139534415480692820),(80,127007486189744),(81,16980558068),(83,1139536064413335652),(84,62265583384414002768642182),(85,927846537203146886),(86,1013398437112578076),(90,1121520015763562653),(91,117660697682006),(93,311736036977874631689643203078326896222233),(95,9335151507164829851816),(96,1949907),(97,137455665160351),(101,10330613578273650876441),(103,1013428677374107793),(104,896314743211597958),(106,100067639189659),(107,14027448510),(109,8560316177031829520541),(110,1031441426146336915),(111,544992733543456821),(112,1098997070629675155),(114,13893116079),(115,574473397201542199400822276249),(116,113945095885364726375833625),(119,1031448024424554697),(122,954862087519273109),(123,69521167673662057521537171),(124,127007351972033),(126,14647012049144898576388),(128,423386195876323347),(129,123156577624185),(133,3468379739159299039239),(136,1261043631738003478),(137,14647106643980540108804),(138,3800421137435417001991),(140,136352394838070),(141,139104194322604),(142,212945636025492529259076435972),(143,1031441426750709913),(145,9076843046387410395302),(151,8375646055617254277252),(156,7895918115861831000198),(157,6641530511650326749316),(158,2231322579063310801896093310566414),(168,307041168638452088749129244700),(174,123709488275616),(175,28320028682343657189770627135904773739536898375684),(177,137453651599507),(178,9150598488138068787264),(179,1108004270019068039),(184,139103321989303),(185,584377824689800799288105926788),(190,9150485859658302169097),(191,315820256148460409418912161107197832716433),(192,9261337509272361509036),(194,8301989706253074374761),(196,837758051981418645),(197,74356280566225577106915463),(198,9335065928871674060886),(199,9335016338144791158870),(200,1031448023484727465),(203,16980558037),(204,11363757359288130379812),(206,1387177408264028189),(207,16711868629),(211,1261060126694170649),(214,574474001627545014367587459225),(218,1261048031529345031),(219,139103322202328),(220,4464580470437675524121),(222,2072805),(224,126457260597391),(226,4239536171769933726358021428469917),(227,137451437220012),(236,711654512695975969),(237,3210012724991399206937),(241,1130530513351966886),(247,102762605791365006472323078),(252,139104932896936),(257,127558852673729),(262,14905446628856175190060),(265,62644859306504348157042580413921566728),(267,711652309847171095),(268,1062184593451192378466970574870),(269,1265541735216627734),(270,15101190304),(271,7261357684284088551168453196193858),(274,107598382910851810972770309),(276,1315079681447600132),(277,1396149423549374486),(285,28412966764657727915679769),(287,117660696887350),(288,136904230830134),(292,886453928013460644046087569431),(293,1008912430745255990),(294,13893116063),(296,1261048032200433681),(299,307041168638452088749129302044),(301,135252883529885),(302,609138438975003871658447847592),(305,8486403079601895841820),(308,9335151503865019850935),(310,9187491964187369340992),(311,4464580486932766097461),(312,118761685926023),(314,544992733543440434),(315,6715326495144419573893),(316,972895730300870809),(318,136904567431383),(319,1806001728584532012),(322,8781695134059420057773),(324,16980025518),(325,12483674284),(328,4464580488029794443289),(332,139103590424753),(333,13134550210374361653293),(335,139103657705574),(336,12819341489),(337,130857454665901),(338,9335151505515361149124),(339,16980123831),(342,1139537164662710374),(346,13208337187768912715823),(347,3088741),(349,1396146124410445839),(351,972894631259349140),(353,12617996332615759814681),(354,9187577545778121056388),(357,7646993353096355283106507201757239),(359,9298172442926567243900),(361,131402243891334),(368,106115355779241),(369,139101979812013),(371,3468379729264097099801),(372,13023838211936069525533),(373,267917366081851534907446259885672749303423917843750916),(374,76473634753504604918628509),(377,74357977846842487905829064),(380,1099008066954502308),(390,1139516270989172894),(396,71333560125763489279221905),(398,136902083084342),(402,8486529178192438960152),(404,32522202938429873100096173426273447123889749729305),(405,113945095885364726577160217),(408,1022571721747150195295640870967),(409,15503720512),(413,1134975281657454645),(414,127557309030589),(417,16980123821),(418,84936373348858888844771381),(422,6896593732291355463455466140115026),(425,9150305702477457588248),(431,12953264180),(443,584371778990724007074964283556),(444,1531279404482338889),(445,9261373541367915528231),(446,1531279404348096585),(447,119860593524904),(449,810733705035423879),(451,1121520015763562641),(453,1639378441399271468),(454,16510312603),(455,1387164214929825837),(461,138546787311701),(469,137455463948487),(470,106115557138606),(471,106115557081245),(472,609136020643681736443536408775),(473,815247201609703581),(474,16980295848),(475,69218862422775455957721223),(477,1121530462735098025),(480,8560302678328783478967),(483,139100905971886),(485,139100905988253),(486,117660697436246),(487,1135012671898681500),(488,76472970819351584565690561),(491,11437373174605322559519),(494,139103590269085),(497,9297807599670575439881),(498,106115691282591),(505,137455597453414),(507,136349710483510),(508,9224480048821309071494),(509,36573843357957120254713887),(511,123709353894041),(514,139103590604993),(515,9297807599672186118169),(517,626466878925328667387899576472),(519,139104731275453),(521,8449626716386238996613),(523,139103590449321),(525,13208945174268498165830),(526,38219868955830725928237839825434198150),(527,702645111263600673),(528,32039670540121858879045636),(529,136903627808918),(530,108311694327940),(531,109411205955716),(532,116008275722372),(533,124804368744580),(535,138555176222744),(536,107599010100150317097787465),(539,4464580493527218331670),(540,1013430326977274009),(542,855784546461073558),(545,70125667467949770584162437),(547,7969952820925856006277),(552,954875284611965060),(553,76472970778817538450620616),(554,4706083592785844875715963922743428),(556,138551418126390),(559,136905573990505),(560,106115556958365),(562,1139528366421753942),(563,906280312082334367367880622150),(565,1892571),(568,8412728725186196480086),(571,9076766473647597731975),(573,963883583378350214),(574,1035941177416278150),(575,1135030264285593721),(576,1035945575865442438),(579,1062977069167222960),(580,1499308),(581,127008962519209),(584,73752998410183410258919596),(588,954829648368926785),(592,9003056068993060839629),(594,11364509455475548790788),(597,124825465155388385798840342),(600,1071986467646464175),(602,15237402456538739040278),(603,7969898772232433639560),(604,1031441426146566297),(605,16510574782),(606,6896289168210393001981410084438020),(608,112709740839044),(609,107598382910852910686052425),(610,8486529200182671515712),(611,113809252466820),(613,76171514159229168468549832),(614,120406322233476),(615,15504023718),(616,74357424394980680718205128),(620,886422498856947899816890613830),(621,1639370194458026028),(623,138554371768461),(624,1207024624592855044),(625,130567973429475023482552332),(629,131407277727960),(633,108211478896886720404004943),(634,20771276772418671401920975528800731144),(635,886464203882927368394676707396),(636,680110071166009369),(638,307041169819187842248950194204),(640,8043730788922128744582),(643,31132533327436932286980103),(646,14647043593583743614985),(647,117571946960034927953240108),(652,169337474703413),(653,16980541645),(666,127007553233065),(681,1062977069368484009),(687,127557242003632),(691,118761551593620),(694,1031441426146369683),(697,8375677594009993519254),(698,10331077493571463618582),(702,1387247789826039861),(704,118761685827734),(707,972895730502197383),(712,1044961022799421613),(723,1139541012214743126),(728,123709018071197),(733,139104597369025),(736,255041944922882352690147565590),(737,1013402285940146206),(739,139102583586901),(740,14698561690),(745,123708950970513),(750,621521164172125038321384218824),(755,120410818732189),(765,954875284611965063),(771,15385134050509878386741),(780,15436906723),(782,12544240888116390019109),(783,139104596779165),(787,136905708183753),(789,8560262142083443753095),(793,1062977070777794724),(796,30225580658762184805892100),(802,26297272838395678129823769),(804,730469250679269276163577626630),(805,13208413748962578186278),(806,76473634987712128990503090),(807,7121298993149788815517),(808,2213847999418753818632),(809,136904768676053),(812,1035953269896061033),(813,1071984270166769830),(820,1026930677478531177),(822,3468379737510031597590),(823,1892521),(824,7084410015749225414812),(827,1139523418150256797),(829,9298194951023394496617),(834,136905708314840),(840,119860794826885),(841,1603340298196131908),(842,99135754586070623149301765),(843,8486529217774857560160),(844,27808503967456348474703897),(845,1540282755445891091),(846,13208337187768711503919),(847,68623504908040331697814292930874253321),(848,8296352310013454361379438493581316),(852,563009332753899549),(853,201218077605934),(860,9335174033409236967624),(863,1135037413527748780),(865,16980025517),(871,609138438975003871660595593416),(872,1044962122311327951),(873,124809201172684),(874,1013428127752855750),(880,117658012811350),(884,1139528367697231896),(889,139104932782281),(893,1139548161054728383),(902,13208364209366677250121),(920,127558852550839),(922,137455463751831),(927,12953509940),(931,257515709381291294091886379016),(933,3800421139085892550678),(936,8560320698775210991749),(937,15237573608719084118071),(938,13208413752811003355174),(944,1108009217821417670),(948,1261055728781877273),(949,2213857015963857395734),(955,544992731664162824),(957,1035953272043544681),(959,16980476092),(960,12618009843414641926169),(964,1949886),(965,9298185943824139460677),(966,137454926880940),(972,29318849450111458238210070),(973,13134563722822712729673),(975,1751936540138848260),(976,1139548161054253230),(977,1769950938648330244),(978,1787965337157812228),(979,75264081897717705106325636),(980,16980287661),(981,1823994134176776196),(983,113945243463828613737652292),(985,3514653),(986,3547445),(987,127008962699471),(988,21763099804354644795244548),(989,123709554925713),(990,125907840344228),(991,968389381894627487),(994,3481873),(995,3800484190580992712726),(996,15384953880132746133523),(997,139104999612590),(998,1751958533056086060),(999,1769972931565568044),(1004,3514649),(1005,3547417),(1007,134704671678662),(1010,3416349),(1012,139104663568468),(1013,3547421),(1014,3383583),(1015,3514655),(1016,1130534363924660398),(1017,123157584019520),(1020,27918278760),(1021,3210003715043231006745),(1022,12545173129390964834357),(1023,4612068869479248314397),(1024,1121522216464916676),(1025,4612077878327770497053),(1026,1783483730447679532),(1027,139102583947432),(1028,1819512527466643500),(1029,1855530879594782745),(1030,9335034403677772824780),(1031,1697891148070559782),(1036,2531609),(1037,3449141),(1040,2068969206700267029874852973559812),(1041,62870636653085369849487502),(1044,3547447),(1045,139104731127967),(1046,1026935627428962436),(1047,1071980419862626473),(1048,16980418779),(1049,32038895686789422534418462),(1051,1139547059529613432),(1056,3547457),(1058,16980492503),(1059,136904768790744),(1061,123709488111769),(1062,15101141152),(1064,3481929),(1065,3514697),(1068,106115489849489),(1069,14610298737421724516418),(1070,1044961021591560365),(1072,74961259836229473207877752),(1073,507587455961990950708201242668),(1074,869291495843684413),(1075,309517048717031858147919454238),(1076,9298203973619302129836),(1078,139105000005820),(1080,9298194966416557285481),(1081,16980566252),(1083,3514709),(1088,8301899612812734611484),(1090,770030744659466993303550107670),(1091,123155570753600),(1093,15100780689),(1096,1049449223894909060),(1099,3468379737511575158809),(1100,3219821),(1102,1026900988382969956),(1103,900800198816596040),(1104,954843394345042004),(1106,136352394838068),(1107,3481957),(1112,139101174472878),(1113,3088743),(1114,1013428677173125280),(1115,1031444175731146949),(1116,9335115469570778382486),(1118,864771401797632064),(1120,123709488275606),(1121,1134987379439861884),(1122,36573843348953220205944861),(1124,963850593599782998),(1126,819735405523927094),(1127,1860053722890649650),(1128,1035908187637710950),(1129,684627416702812184),(1130,1008886589873487968),(1133,3449209),(1134,4464580480333280124945),(1135,24093073512),(1139,657604719426961424),(1140,10330505479785952755729),(1142,8449581680390435315848),(1144,3121473),(1145,1117012568181407864),(1146,228700566265864),(1148,139101979730077),(1152,968382234062151812),(1154,118211594469526),(1155,1387177408398270493),(1156,123709554950289),(1161,1108005919353659542),(1162,11437373174605322534943),(1169,1387144423049437213),(1174,123709487841433),(1180,819741999438700567),(1188,15100797073),(1191,7416370328337436999816),(1192,1121520016703504534),(1198,123709555318944),(1205,68009752068149049088393352),(1208,1044962122512392367),(1211,8449590689239293116622),(1213,15101264077),(1214,711649014467035166),(1222,53803323994527478711566364),(1225,1139534415213011092),(1226,1139548709937578153),(1227,1135034664748851407),(1228,16980041909),(1229,1071984270032773325),(1230,6896712543703496560642099014533145),(1231,118211795820679),(1232,1117003217701371920),(1233,20737630312),(1234,9150490364358582894712),(1235,1135023660840157249),(1236,186923151433747),(1238,1387164214124494853),(1243,609136020496080757307890385030),(1251,74961702814827057291436184),(1257,8486470657790193090694),(1264,1035942826683719814),(1265,15385071003414905135109),(1269,127557309161648),(1270,1044962122244104368),(1277,36573843245363281145356313),(1278,31133049971394929437704217),(1290,126039851215756280784781365),(1293,74357424381469331744735432),(1295,26297272838396777641328665),(1296,129757875667113),(1298,9335160492370966266014),(1300,122407650373614628820762655),(1302,8412616104406569263134),(1303,7221379694595104197815076257300541),(1304,8412616117600708796470),(1305,869299194304897169),(1308,1116972980930379896),(1310,972894631594852533),(1317,1261061224058265622),(1325,76472491059855291508211846),(1332,1121520016569286852),(1343,136347764326487),(1347,2072807),(1351,123709555220625),(1355,15384967400829850394653),(1357,12953575596),(1358,3416421),(1359,9003024534998502449353),(1360,1076479072627450006),(1361,169328817659957),(1362,130856380981446),(1363,3383639),(1364,1139534415213011077),(1365,3383607),(1367,1265545583842967574),(1368,2287643992258695602198),(1369,3416445),(1370,15101264079),(1371,153940822007830),(1372,1261055728110796825),(1374,1400686560898859058),(1376,972894630655205523),(1377,102770059001129490444861493),(1378,1396149973036736534),(1379,11437373172956055117855),(1380,139104663568484),(1381,16980476117),(1382,1531292599292977237),(1383,118761685926038),(1384,120410952876103),(1385,1139529467276435661),(1386,1044947826982125741),(1387,1013428127551529110),(1388,7969952822025367494789),(1389,1387144422915194909),(1390,1031438677635891369),(1392,10268639296),(1393,16980582636),(1394,1126020317460258973),(1395,1067469668241670228),(1396,134702322122872),(1397,9076770979995400216723),(1398,9297884160865784561694),(1400,13208364209916567396422),(1401,8006751685094735937600),(1402,977347095474798616),(1403,977347096280104984),(1404,981902929958609095),(1405,16980541628),(1409,9150310206077084893214),(1410,227799103071384261606997467148),(1411,8560320698775009566884),(1413,125907840344240),(1415,15101264073),(1416,977373488384573524),(1417,16980082869),(1418,16980123829),(1420,4501446954581060010003),(1421,1139547611433074904),(1422,1121531562716569813),(1423,123709555220639),(1425,1013428127148458119),(1427,968389382095954073),(1428,1040457422366949576),(1430,37782510914158511813500950),(1431,1076475223330054278),(1433,134704872775837),(1434,1139542110183596189),(1435,12102005421855090458632),(1436,3416405),(1437,16510189727),(1438,118761685917903),(1439,14698422455),(1440,73753182891143743537709225),(1441,886458763716739102561779728391),(1442,10330613570575056158737),(1444,37782068178780599597047837),(1445,16980304065),(1446,11400380605617169367072),(1447,229251731570724),(1448,75264155684704446714396840),(1449,8053587992),(1450,2793757),(1451,227806659927749087301925576716),(1453,8486403093895547002934),(1454,10268639284),(1455,139104597409980),(1456,16980304079),(1457,15237433991081509568534),(1459,14429986988),(1460,123709555286176),(1462,169328482099236),(1464,16980418748),(1466,262470492037476332793191841836),(1468,139104597237953),(1469,968384434159108228),(1473,3088693),(1476,1139529467276443796),(1480,3416373),(1482,16980222140),(1484,2793781),(1485,3136315825087154921508),(1486,2072825),(1488,12819292332),(1489,139104932921560),(1491,7895931627206777421888),(1492,725163659088871452),(1494,9298185943824139755625),(1495,123709353615513),(1496,3383655),(1498,186922681532467),(1499,16980287676),(1500,1013428677374107801),(1502,16510787774),(1506,1121512861085368344),(1507,74357940935341591244529842),(1508,136899398647832),(1511,711652310518341665),(1512,16980558062),(1515,15503556767),(1516,12618036865012607426579),(1518,1396149973036736550),(1519,139100905914525),(1522,139103590424767),(1525,16510787822),(1526,8412616123095850721344),(1527,136903560536150),(1532,16845750444),(1533,26297162157928486757777430),(1536,586846752337617685906125824068),(1537,1697907642758242340),(1538,9334921792243591536797),(1539,2535563671855448907461402672087084),(1540,136902151045174),(1541,842261101920100502),(1543,8412616117598292582454),(1544,16980582593),(1547,7084401004151520624668),(1548,120410617405597),(1549,16510730459),(1550,267426484283635819374929559620),(1553,756683907134595081),(1554,4612077867332788461599),(1555,864776896871931929),(1556,8560320698774204096645),(1557,1108005919353659527),(1558,3210116313280386695193),(1559,881501563393400308432514744324),(1560,136902150914072),(1561,3394583760613008416790),(1562,139103792062657),(1563,31435797993673398306619428),(1564,1062977069368320165),(1565,139104731644094),(1566,9187455929888497270838),(1570,12101951365465422479368),(1573,1031443076219117701),(1574,135255903658143),(1575,1108004270019092630),(1578,1121515617717125216),(1581,9002984003701568995476),(1583,130857454641328),(1584,124825649627337670324174870),(1585,1531292598621872157),(1586,1531292598487629853),(1587,15101173920),(1588,15348159487672958091272),(1589,1108005919353659590),(1590,972895730301067411),(1591,16778797239),(1595,169876224393224),(1596,1540281106178498585),(1597,13208620918393929523298),(1599,3800443658184346378262),(1601,123709555335328),(1603,9150598488138068525208),(1605,1139538264443338948),(1607,619028357324096065914090545309),(1608,1108009217821417622),(1609,8264843959344669401113),(1610,135255903985854),(1611,139104597057710),(1612,15973408927),(1613,134706147893431),(1614,108202919607636519171989542),(1616,62871706577752443885592712),(1617,1071984269764190384),(1619,8301827554674377588872),(1620,16980041887),(1622,31133234447846165530992665),(1624,16510337196),(1627,135251608567967),(1628,11437373174605322436639),(1629,3210012724991399206943),(1630,3210026235790281318431),(1632,108202919607636519910301769),(1633,981897982156275784),(1634,9187514494833447780552),(1635,154487558414404),(1636,3394583752916427022344),(1637,1878047778421571637),(1638,16980558014),(1639,14647012062339038109700),(1642,1126020317795573917),(1643,1139531116677685405),(1644,968373436358566035),(1645,9150454357554480742416),(1647,1396149973036507155),(1648,16980304062),(1649,9335178535360133603501),(1651,106115690315806),(1652,1261025489930362899),(1653,13909236883231651323929),(1654,27808430076882417256488985),(1657,139102650900639),(1659,972895731106570441),(1660,981897982156210240),(1661,1139538264443338916),(1662,53199119357155448965939336),(1663,11437260579116744433689),(1664,869298093987192865),(1666,869298093987979421),(1667,37480722203628425615786021),(1669,1108003720128962710),(1672,9298127387684947132540),(1675,841831266974935055394060419076),(1678,4464580457792821968904),(1679,1026940575633997924),(1680,139102650818719),(1681,127558852673712),(1682,13134568226422474448964),(1684,107598235323386772811522116),(1685,1892542),(1687,127008761372873),(1688,138550613057660),(1690,139103724642409),(1691,99135754568056224505602065),(1693,36573843245363280944029721),(1694,138551350992993),(1695,9298285048309339881502),(1696,11437229051169768464409),(1697,16980558031),(1700,1107991623957446816),(1701,1139520661719793694),(1704,981902380337037398),(1705,70126147096801536703266948),(1706,8560302678878136615108),(1708,1108003720128938134),(1709,16510361772),(1710,2109610781212800197153784948989960),(1711,135255903707313),(1715,12618036865013211799574),(1716,14316060564863114977284),(1717,5030428807029197617494281119072281),(1718,7563957791726800871560),(1719,1117012568382709880),(1721,139102650802335),(1722,1108005919286411414),(1723,123709018349725),(1724,1108003719121911955),(1726,9261373541367982907558),(1728,1108016365787996358),(1730,1107989424329973917),(1731,19647073881740212246355976),(1732,136903627808916),(1733,12953534641),(1734,869283249305419806),(1735,139101174489269),(1736,120410953269398),(1738,9297978721614351212598),(1743,139103590424749),(1746,65289927286993155009855620),(1748,137455463809199),(1749,16980287693),(1750,136903627808903),(1751,137455463686303),(1752,53198639737299335484866695),(1753,136905574121688),(1755,7895918079571503816727),(1756,11437274089915626545177),(1757,1067478469435760772),(1759,11437445232199360462895),(1761,3456759802610970293228846808983953707041439748),(1763,1062977070912110768),(1764,15385039467770274086965),(1765,1108012517094400198),(1766,1531279404817883141),(1768,16980590821),(1769,14020088505352483135548),(1770,15503728817),(1771,2924853),(1775,138549740380257),(1777,136350717157473),(1778,1035937876733272169),(1782,138549740183617),(1783,1531279404817883209),(1785,1098997070630109253),(1787,16980582590),(1791,1062977070509400240),(1792,123709488177312),(1794,12617964804669589348377),(1795,8560320698224448217257),(1798,2213848007115335213078),(1800,1139534415213011140),(1801,1098997070630109317),(1802,1121515068766961797),(1804,15101263905),(1805,3394583752916427022358),(1806,3579051193653321211926),(1811,16711950537),(1812,1531277205324726301),(1816,1556655),(1817,1581231),(1823,981901280825409620),(1824,3210102802479961022486),(1825,169328817692725),(1827,15101255881),(1829,591805464962424588981524570308),(1830,972894630990553221),(1834,123709555220637),(1835,2287643992258695651353),(1836,15100805265),(1837,127558852591782),(1841,124808865546388),(1843,2048231),(1845,981897982155882520),(1846,1695934),(1847,139102919516314),(1849,1387177409069375541),(1850,1013429776953188487),(1851,169337474687026),(1853,139104060186781),(1854,292764215905869849),(1855,10330469432297236119560),(1858,1121530463204942039),(1860,10330568530181138620424),(1862,136905573990601),(1863,139102516682909),(1869,9076770979996205637767),(1870,123709554942109),(1871,2040039),(1874,1139548161054335150),(1877,1139541011276013700),(1879,1261024940040331286),(1880,120411020517574),(1882,8560262141533687939208),(1888,136904768757973),(1889,544992731664162838),(1890,3468379745757912367129),(1891,1008926177124515936),(1892,107598235323386772274618404),(1893,954875284611965093),(1894,9298203975272059240620),(1896,15101239497),(1897,16980303935),(1898,1139538264174731440),(1899,1261023840260202504),(1900,16980082861),(1901,16980435134),(1907,123708548309145),(1908,229251865813028),(1909,93698872323617310477033496),(1910,1031441426750709908),(1912,1013427027637182621),(1915,136904768659657),(1916,227056332455986),(1917,1013428127618572441),(1918,1013427028107010208),(1919,123709353959584),(1927,11437373172956055117849),(1928,127007083511974),(1929,16778715295),(1931,1261024939771830280),(1932,1261038134381240345),(1933,10330316306611169271816),(1937,137454927274174),(1941,15504023750),(1942,119687567270473414545522717),(1945,1139536613296603300),(1947,15237474523479968129046),(1949,1108020213004820630),(1952,68009198643308840133836824),(1954,1480779323962796200050553404915721),(1956,4464607518978239930438),(1959,1139536056761712694),(1963,1261055726500159513),(1965,9113790580479540109508),(1973,1135026966690889852),(1975,1035947774888738918),(1976,1134990677102043160),(1983,1044961020786090148),(1984,125907236135081),(1988,123708548587673),(1989,137455463661727),(1990,1433759),(1993,1139534412461113501),(1995,756690507694350397),(1999,1139538264443093156),(2001,1013419878059147280),(2004,13134550211474074664996),(2010,9335061412629206269980),(2012,16980025503),(2021,53199193144132843315757192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1430b866b04b9 0xf3449f425d8e6e 0x294205dc23f0176 0x282c23880bb07fe) (w 0xf360c68a6d0f22 0x9d21d6c3ad00e5 0xe440778a410cca 0x10644f983031aa2)) (q (w 0xbec1a880730322 0x294436589bd06ba 0x1e246958a650176 0x1994043891a8177) (w 0x29943778a410a72 0x26f424586811c0e 0x260c6c586b1020a 0xfc41f38a9b13e6))) (q (q (w 0xf3449f80bb07d6 0x29b43c88a0b08e2 0x198469d40bb831a 0xda4510893f14ca) (w 0x362c1f8898307a6 0x1ad45f28a6307ce 0x363c03983031536 0x3be4de83eb13e6)) (q (w 0x1b9a0c6c80f0e89 0x9d432f86610b4e 0xc0c1c888b10d9a 0xbec03989f30832) (w 0x29944de835d06a2 0x282c53680ef1db6 0x2ec53087950f1e 0x1cc1ae89bc8177)))) (q (q (q (w 0x3b0c0c7846481df 0x8044c181050396 0x27cc05d820f127e 0x37c4f9419182e2) (w 0x29941c8811b0cc2 0x325c2dd8afb0d9a 0x298c03987250f52 0x1ca1e6cb15037a)) (q (w 0x392a1f3cb150afa 0x10b41b4868d0b66 0x26f42618d251482 0x29921ffca510c76) (w 0x1e1436c83ff1db6 0x1dfc35186b51536 0x2a741f386fd081e 0x1d1447188d90f6a))) (q (q (w 0x6f453187570e86 0x198461a8a6487cf 0x2dc4f983e70cbe 0x6440de8a63079a) (w 0x2e4448380ee816f 0x80a077c1430faa 0x1ca0c8c5330ce6 0x72c077420386ba)) (q (w 0x260c082820b12c6 0x2e9c49f8a610402 0x29b405d84030f1e 0x14cc01f40ef816e) (w 0x3be077823e807f 0x1e2466686db10e5 0x1bf436d8bd0847f 0xb1c3ab8ea50efe))))) (q (q (q (q (w 0x2d3419042c78542 0x8fa1aec303073a 0x282c3c88a6d058e 0x236c3a2423f81de) (w 0x2edc1c8840d107a 0x2a1c532818f0396 0x282c3c88a6d0176 0x2a7426142c781de)) (q (w 0x20bc2068a411076 0x1de436683910d46 0x298c3ab82890efa 0xb1c5288727037a) (w 0x29940c781cb137a 0xf6c11f80bb150e 0x1e545308fb91306 0x3bc505879114da))) (q (q (w 0x1d1415b84c2858f 0x1a8c4178a41056f 0x1d5c14487790d9a 0x29940c781bd14c6) (w 0x8fc3ca8a61150e 0x282c3c88a6d0e4e 0x43c3d5423f81de 0x1f3418483351686)) (q (w 0x7c11487f50fee 0x2ec43128623051e 0x236446b8829153a 0xacc3a2861311c6) (w 0x294456582890d46 0x298c5118a67047e 0x2a1c532818f037a 0x29b47dc898307b6)))) (q (q (q (w 0xb1c0778a0b0f22 0x1e82114c9bd00e6 0x8a44f9811b0d9a 0x1d5c03987270d86) (w 0x3bc505879114da 0x332c2198a408237 0xcf446c89bd0d1a 0x6f453186030e8a)) (q (w 0x2ec5438a65031e 0x1e54530879114da 0x46c1c880ef1416 0x18142968d508453) (w 0x1ad43bf8229036e 0x29446a18489199a 0x298439d80a30e4a 0x282c3c88a6d0f2a))) (q (q (w 0x268c56d422981de 0x29b45438a65031e 0xc0c0778a0b0f22 0x39f44c1418f8236) (w 0x258c10281f7127e 0x282c3ca8a61031e 0x27cc08d80bb01de 0xef403940bb8452)) (q (w 0x185c33585908237 0x8a62ec8a5e831f 0x1061d780411f95 0x297a11fc0311481) (w 0x1ca147ca6d0736 0x69c41942c786c2 0xe9c19b85771df2 0xc0c551810d1e1e)))))) (q (q (q (q (q (w 0x1ed43ed88290a7e 0x2b344378aa710f2 0xf3620189b1077b 0x26f21f3c4db0ac1) (w 0xf361aa836b079a 0xdac1e68807051d 0x3bda1e6c36b1376 0xb1c1e683ff8d12)) (q (w 0x1c1437f8c8e879b 0x2a8c1d38dc2887f 0x1f543e98b911556 0xf841ef85430876) (w 0x33b46198e1b0286 0x175c18181d7020a 0x1194061897288cb 0x26ec4e089c31396))) (q (q (w 0x1c045a889c51362 0x194c3a786850dfe 0xf3439985990de6 0x1a241b583550006) (w 0xdac4dc43cd858e 0xdac1e689b888e3 0x26ec32989bc879b 0xdb41e68c30891f)) (q (w 0xdac5b489be879b 0xf34238836b18aa 0x136e1648260879b 0x1df2276c6f30b8d) (w 0x26ec31384150e0e 0x26ea276c71b09da 0x26fc4de89b1077a 0x1bfc208878689ff)))) (q (q (q (w 0x1a2439985990e9e 0x1ffc10589528a17 0x100c4de853f09fe 0x142c4d883031376) (w 0xf3423884ed1396 0x1f5437c8b4e879b 0xf32276c143165a 0x11c43448ef706aa)) (q (w 0xb1c1b68c3106d6 0x1d740b18b7a879b 0x8ac15c815088e3 0x2a92115c337066a) (w 0x1ce448942b99542 0x11b623684a289ff 0x26ea285c2f515a9 0x14f64de851d805e))) (q (q (w 0x1649e8005127d 0x391c29ec3510a79 0x111c07c84808a83 0x14cc25f85410b3a) (w 0x2a25fce47000e 0x12fc1f58b3f1cda 0x258c0178960897f 0x35440178e3e8a83)) (q (w 0x15661f58b3f1cda 0x644212803f06fd 0x2cfc736800f0022 0x12fc2ac859d07d6) (w 0x240421384a2807f 0x128a2acc135025a 0x2be40078011084a 0x164c1e085591226))))) (q (q (q (q (w 0x244c57c43c18e82 0x1d042c9812d18da 0x30ac56b800e8947 0x15663a08593026a) (w 0x14cc1e084a31121 0xfe25f803f0ab2 0x2b3a09ac1351645 0x130409685510b26)) (q (w 0x167415f412d826a 0x29940178a56826b 0x83c1a4813a8783 0x167477888b5026a) (w 0x156617f896a8947 0x326a251c4a30a79 0x10f454f825f059a 0xc542a6835101f2))) (q (q (w 0xfac1a480f30706 0x3bc445a8135041e 0x4b4251853d0b3a 0x26e201fc4bf007e) (w 0x253201fc03f06a2 0x177c4b0412d9a62 0xc405b42cd8bae 0xc560188a60816f)) (q (w 0x6da1a4c9710921 0x1134005443d8b2a 0x124601d8a78889b 0x196a11fc23f149d) (w 0xef223ac6c708ea 0xd9403943bd8f26 0xc44071832c8947 0x12fe3da819c8623)))) (q (q (q (w 0xc8229ecc1912f1 0x207c787833710ce 0x15be181810d104e 0x18222bbc7931299) (w 0x10cc4dd40ad815a 0x4346db457b9372 0x147c73a85008afb 0x3e5c4e5451f8a52)) (q (w 0x3042b445299366 0x16be0828e7e8b4f 0x16d650480811415 0x282a2dcc70f1ccd) (w 0x14022e3ca0d0b2a 0x163c11f4501801e 0xf6c676423f8b46 0x17e61b589ba8be7))) (q (q (w 0x16c0a488191359 0x185624183cc8c07 0x189e4dd86451379 0x2822314c5950c11) (w 0x31dc0ce45f98bf2 0xea40e6876a8c63 0x18f64b089810c6f 0xe7c3c383d303b5)) (q (w 0x2e8c6d9803b0dfe 0x2c7451f8a090b52 0xf34397836500e6 0x76c204876a8c8f) (w 0x2041cd810d073e 0x19e67138a068cbb 0x1cc1e686470cba 0x1654265436586ca))))))) (q (q (q (q (q (q (w 0xd943b18e271482 0x3a142d48a408997 0xea323c71b1746 0xee1b286470996) (w 0xd964f78c3d161d 0xee1ac85f70076 0xec57b8b0f1275 0xee1b785f70e86)) (q (w 0x1cbc3c385dd0f11 0xeac17944cb8b2a 0xea1d5c6ff0fbe 0x72c307403b8d16) (w 0x154409585828bbb 0x143e1ea850e8257 0x117a307c73318d5 0xff478984d90dfe))) (q (q (w 0x3ec0838bb112e6 0x1ffc63f886f0dee 0x124429f85e518c6 0x270c22e85f70102) (w 0x1c4c789445f9d3e 0x3ec08389730096 0x1eec2ba404b9d3e 0x12c2bc88830fb6)) (q (w 0x120c29f845f12a6 0x117e74f89c308ba 0x1f6c241888b0ae9 0x14fc02585791106) (w 0x24bc74f89c308ba 0x254c70e89be8097 0x96c26589bb0af6 0x3a7c12683f1198a)))) (q (q (q (w 0x19f44e086890e66 0x242c6118d5c89b3 0xf4c55880728af3 0xefc2bc8a3306c2) (w 0xf3470e81d712a6 0x74c29c890a8af3 0xf4c2088ab10c1a 0x16541b084cb00e6)) (q (w 0x197c2198579137e 0x19f44e083cd0d12 0x1ccc6ad84d912e6 0xb146d682768af3) (w 0x26ec38f858f0846 0x136409f832f0af2 0x96c25f895284ef 0x11946f7897310f2))) (q (q (w 0x175c18189c5136a 0x200427286ee858b 0x356c1bf8d8b0d62 0xfc425d870f0ebe) (w 0x108e39780c3049a 0x150c3d583a71011 0x386c00f83e107be 0x2ac459685070ed6)) (q (w 0x25cc08281d709da 0x175c16289c10846 0x3a7c4e189c5136a 0xd840398303079a) (w 0xb162b8848f0e5e 0x3a7c2ca83ab1d09 0xb1460444238e5e 0xdb44978c111396))))) (q (q (q (q (w 0xf342418423137e 0x207c3e68d68858b 0x864122857b086a 0xe641d38bfb0e96) (w 0x201c313853f0676 0x120c4e289b51376 0x26f422e810d0606 0x1e0412d89728677)) (q (w 0x28cc1df8d5a891f 0xb1c3978f0f07a6 0x20a43ed8b451216 0x1174397848f1106) (w 0x4341e68e9f1386 0x272a247c9bf137a 0x17b41e98df70ade 0x2ae43368ab10fb2))) (q (q (w 0x254c0f0836100e6 0x100c4e289bf091e 0xf3474f89c308ba 0x2422247c9bd021a) (w 0x18c43b58c230396 0x19f41e889cb0752 0xc0c19d8b1d0b3e 0x1cbc2418e9f1386)) (q (w 0x123c4de810d079a 0x167c72a42c7858e 0x254c1b080730676 0x3a7c4e1848f058e) (w 0x100c5a98c09079a 0x1d342c142c78e86 0x4144b980c30e22 0xd544d8827701f6)))) (q (q (q (w 0xb1c1b682c5125e 0x3cec3a740c38e5e 0x7e41e842778e66 0x7e61e684830b3e) (w 0xb164ae8c8306fd 0xb1e20185c30c11 0x129219dc3f9088d 0x30da1aac7ab0fee)) (q (w 0x28a1b0c43b044e 0xc439289bd0e72 0xf4606189c91bbe 0x30c4e480811bbd) (w 0x111e0618de287f3 0x270c32c84571e91 0x2de473386c10fbe 0x270406189c917a2))) (q (q (w 0x1ce4207875710da 0x129661a8658891f 0x26f4223848f1395 0xfe61e889bb07f2) (w 0x30c4e488071bbd 0x33cc6ef44478aaa 0x123e22380c31392 0x272c6cf8def1381)) (q (w 0x27245b385d90f1e 0x236459c84470186 0x166c78c892e897f 0x238c3ed84bf1372) (w 0x123c4b981d1088e 0x272c6cf84a483a3 0x7443a2865f0f1e 0x30c4e4844716ce)))))) (q (q (q (q (q (w 0x7441e889ba83a3 0x1ad45b341d187f2 0x3a3c1e188070efe 0x81c17f8ca08787) (w 0x254c1e18dde87a3 0x74606189c903a2 0xf0e32f87311bc9 0x27243c782a71395)) (q (w 0x15aa153c9b10186 0xa9a1fcc6ff0e22 0x41c04341d183a2 0x182c22e8b36854f) (w 0x170c1f88d2b1386 0x238442982a712e6 0x162c4de84030e8a 0x242c06189c9137e))) (q (q (w 0x744588892f1846 0xb2469544478aaa 0xf0c267825d091f 0x182a1e1cde50cd2) (w 0x111c108c5390422 0x26fc06189c90786 0x26fa223c9b903a2 0x21a252c1d1151e)) (q (w 0x26c46f284bf820a 0x242c1638b3f08d6 0x1824107892f094a 0x26e40e889bf088e) (w 0xa9a26cc0c31392 0x242c16389bd0786 0x1824107892f094a 0x26e40e889bf088e)))) (q (q (q (w 0xa12153c0c31392 0x21c32f8de50d8a 0x15fc5b380fb05ea 0xa9c39c88c10a92) (w 0x1824107892f09b2 0x111c16384a51216 0x7444df80c31392 0x74c3bb42a79372)) (q (w 0x2d9c0c289b900ba 0x27244dd802f137a 0x7444df82a70186 0xb1c108890a858f) (w 0xdfa108c1d1137e 0xfc412684bb18ce 0x100c10889730b86 0x26ec01789bd0e72))) (q (q (w 0x26fc06189c9054e 0x2784758421183a2 0x14b41bf846b1856 0x165c1078efb1906) (w 0x26f439c8211125e 0x272415389bb005e 0x8460e889bf0186 0xa9e0e889bf1f12)) (q (w 0x26ec0178e011379 0x1962163c5331dfa 0x6e45b3865f10ba 0x14cc0c8802f137a) (w 0x24bc241803f1362 0x100c2e181cb054e 0x30c4e48211058e 0x26ea0c8c1d1137e))))) (q (q (q (q (w 0x26fc10881911da2 0x11a413c419183a2 0x1bd430e832283a3 0x2ce447187b50dee) (w 0x11c4f0421191b2 0x7040448823017a 0x167428e89c8817b 0x111407342798b52)) (q (w 0x19cc4f640e78b4a 0x30432f841a854f 0x1604567827708ae 0x270419a861301f6) (w 0x205c13e8aab1762 0xc0c65e8aa3137a 0x16b44e1836700e6 0x1e444df89c91d3e))) (q (q (w 0x1822163c3db0f26 0xdc20a5c5ad0296 0x26f403983c388be 0x30c6d984230e42) (w 0x26fc58789b9125e 0x30c18d83c28837 0x4343a543c3925e 0xf0c039834f1362)) (q (w 0x10cc4978e9f1386 0x111e10486288787 0x332454e876d0985 0x15d461181e70faa) (w 0x26cc74f89c31216 0x117e4dc84330186 0x25cc0ef85e519d9 0x111c29c80cf12a6)))) (q (q (q (w 0x26c4587892f08be 0x1e4c4df8073069e 0x302067c0c31366 0x33c07d8acf09d6) (w 0xf4c33e89c10cbe 0x1e4c4df8b0f0996 0x2bc2067c0c31366 0x2b3c22b80c10d82)) (q (w 0xdc445783410b02 0x33c18d839f1996 0x10cc1e189bd0996 0x106c32f867d1382) (w 0x26e474f89c31376 0x26cc3c989bf161e 0x67c4dd40cf8186 0x1c6c39980a28683))) (q (q (w 0x33e06789ca86e3 0x16541a0855506e2 0x26f401880ce8683 0xf6c25a880a819f) (w 0x308c0ff89730787 0x26cc4da810d09ea 0x272c0e5845d0186 0x1e2220dce9f1386)) (q (w 0x308a223c3fd09d6 0x170427a89530412 0x1cc2238973020e 0x270420d89b1069e) (w 0x2c74304867d0396 0x24bc58789b9019e 0x1cbc74f89c3136a 0x26cc4de80311396)))))))) (q (q (q (q (q (q (q (w 0x32f44b940cf8186 0x26cc1cf860903f6 0x26c43a18b5d0186 0xc44e580cf06b6) (w 0x1f6c3b440cf937a 0x14fc22e8e051106 0xd3c2d88972869f 0x319448589530a72)) (q (w 0x21f43ed8b3911d2 0x26cc0868e051106 0x3a7c4e1845d0186 0xd3e4de89bb0a7e) (w 0xbdc29c81ff018d 0x32dc485805500fa 0x9440a481871f1a 0x41c3ed87eb12e6))) (q (q (w 0x17946318c7f10f2 0x12c4a9852903be 0x26ec497834f1362 0x9e42cf85ad1372) (w 0xc44e5872f019e 0x26cc74f89c3137a 0xb1c4b9404b8186 0x3044d886dd1772)) (q (w 0x52c567835b04ee 0x1cc06189b3073e 0x12c2ca834106ce 0x1e7c47d879680fb) (w 0x2ec419a8b43021e 0x2b6c1b088171556 0x184c4b9895307b6 0xb144e081fb040a)))) (q (q (q (w 0x1d0c2fb89b504fa 0x197c21e80c31366 0xc0c74f89c31636 0x1f44e5835b1362) (w 0x1ccc1a0836700e6 0x2e22067c04b0b2a 0x33c0a789bb0a92 0x1f44e5843d058a)) (q (w 0x12e02585950682 0x6dc5b0897b06fd 0x12c4e487911396 0x33e0c889b280fb) (w 0x15ec50a407d80fa 0x6f43e589c100e6 0x1d1446c87571376 0x338416886c51bca))) (q (q (w 0x1f42c58593108a 0x33a03ec04b1392 0x1f44de410f8f22 0x272408789cb0062) (w 0x1e54067404b8096 0x1e1203ec04b137e 0x26f2067c6cd0962 0x1f44e4803106e2)) (q (w 0x272406189b31bda 0x12e02589bf00fa 0x12ea03ec4c909a1 0x2cf477d40c387fa) (w 0x52e1e28072821f 0x1ca0a7c23700e5 0xee40394191845a 0x8de1968072845b))))) (q (q (q (q (w 0x1ca079c31b01e5 0x38c03940eb81d6 0x3c6078807281c7 0x1ca13cc72700e5) (w 0x1cac03942c58e5a 0xbde1b18072858f 0x1ca196c34b00e5 0x8cc039430f861e)) (q (w 0x8e611c80728467 0xdca1a0c31b06e9 0xc6c11e434b8636 0xd3e18d83ce847b) (w 0x1ca1adc3c900e5 0x305c039436395d2 0x35618d80d486cf 0x1ca1b8c3c700e5))) (q (q (w 0x2664039437399b2 0xdfe361807286eb 0x1ca1dccd7300e5 0x2b6403943c59626) (w 0xf2658a8072878f 0x1ca1e7cd8500e5 0xc6c6a9441b8972 0x3d618d80f4887b)) (q (w 0x1ca186c30d00e5 0x30a403943b38766 0x117e18d8670888f 0x1ca205c31b0815) (w 0xc6c3d342898512 0x4ee18d813a88d3 0x1ca252ca3d00e5 0xc6c01444b19582)))) (q (q (q (w 0x12e62c880728053 0x1ca1c1c31b0705 0x4b403944398872 0xc461888072825b) (w 0x39a039c18f00e5 0x2ed44d640e78636 0x1be4191418f8876 0xc6e00d80190aba)) (q (w 0x295a21dc0bb14d5 0x1f2265ca5d1d3e 0x6fc05544d18b2e 0x6fe02e8ed68157) (w 0x1abc37784e50c65 0x1c6c35c874e89b3 0x195c62f86d289cb 0x252c01d892e89d7))) (q (q (w 0x204532451d8906 0xea465d44cb8996 0x15ae3b48a168a53 0x285a2bac7391ab1) (w 0x3934430411b8236 0x15ee0fb8c668af3 0xcda2c1c7391835 0x3aac70845918606)) (q (w 0x16b6723877f1552 0x25b21cdc0810735 0x21dc2b045418a82 0x249466d8cfc8b87) (w 0x2ce43fe460d8506 0x6a45ee461d9722 0x68c0d283348c4f 0xc0c31383368347)))))) (q (q (q (q (q (w 0x23dc6e9855a834b 0xcde40f87b510ee 0x1104357867f0c5d 0x1a1c11986328883) (w 0x18a63c98a608c4f 0x1b9a323c8a71f51 0x632150cc3b0542 0xdf215ec2bd0582)) (q (w 0x2fbc53542c18842 0x196650580bb0caf 0x37403485a511d9 0x39c34189c88cd3) (w 0x152c1b78d6e81cf 0x272a073c0e70cd2 0x3742a5851f0206 0x1402073c0e70cd2))) (q (q (w 0x2d0425484e70a06 0x169422287290d0e 0x374034854b0e2a 0x15241da40698cd2) (w 0x47c20d806901ce 0x15343a880f280d3 0x1ca42b285670e2a 0x37633f8069088a)) (q (w 0x11040358eb5001d 0x1c542a5843d0852 0x1ca42b28c4b01c2 0x37606e867f088a) (w 0x10f42148521076d 0x19fc222854d0a02 0x3c290846c81c3 0x12c421484a481cf)))) (q (q (q (w 0x18aa081c44501ba 0xf1a073c0e70a56 0x40a08fc4470e2a 0x37408f844501ce) (w 0x37425240e78cfe 0x376073854b088a 0x39e49c857d13e5 0x1e246ad86d91eb5)) (q (w 0x33e429e89588207 0xed6203894c823f 0x2864081ca9b0205 0x1ca405d87950062) (w 0x11140258f810cfe 0xede06e858d0f1e 0x14021e3c0310175 0x2832203c54d0a96))) (q (q (w 0x1ca47c087910206 0xc5453c867f088a 0x3742ce83b70b1a 0x16741db89be8207) (w 0x92a081c10301ba 0x92e50682030ff6 0x73448e817f1309 0xea412581cb03ba)) (q (w 0x163453080691282 0x19fc17d82030a6a 0x3742ce8a0d088a 0x5fc572896482ff) (w 0xbec37686cd0516 0x19fc3c8875d141a 0x163418a8a790206 0x11147c080dd0b3a))))) (q (q (q (q (w 0x283417d855e82ff 0xc5453c867f0f22 0x92e06e859d0b1a 0x1e442af8d5f1419) (w 0x154c50643b78d96 0x92c76386af0f22 0x29e4081867f02fe 0x3742ce858d062a)) (q (w 0x104c070823282ff 0x1c542a58b070882 0x5fe33f872902fe 0x129c0228043068d) (w 0x16740bf89be808b 0x1440c5417f81ba 0x1ac411c863280a3 0x92e3848c948317))) (q (q (w 0x104e06e858d0175 0x34f2125c6cb0495 0x3e043c380311536 0x1c24387817f0096) (w 0x38220dc413088a 0x17f425540e18a96 0x1f6446c81430e8a 0x2db440b881f1722)) (q (w 0x1e3c69e85351516 0xc40bf8103021a 0x2c1c11982210826 0x3dc420d804b0cfe) (w 0x5fc03484130062 0x3742c683c68827 0x1e3c50043c79a7a 0x3742c689f30062)))) (q (q (q (w 0x5fa209c41302fe 0x12ec7b5441b8f1e 0x1cec0de841b1cda 0x71a20dc41307fa) (w 0x71e3ae85cb02d6 0xa42b980cd025d 0x1ca420d84410f7a 0x104c1fe8103088a)) (q (w 0x2c1c125800a8053 0x71c014802d0f7a 0xff406e85630cfe 0x30e431940298826) (w 0x40c33f84450d62 0x112014c029019b 0x134253404580a2 0xb94127806b05aa))) (q (q (w 0x2c1c145823d0d9a 0x111402287170626 0x2e8439d81030cfe 0xd1a022c413019a) (w 0x9cc13284a701a2 0x40c33f8445047a 0x104c0668ba10e76 0x163401480450272)) (q (w 0x1202028c06901ba 0x36a412f40d18496 0xd1c06884a704d6 0x144583870f0e2e) (w 0x1a422280450272 0x40c06e858d0cfe 0x3345d080290e76 0x34425340298826))))))) (q (q (q (q (q (q (w 0x1c0168023160e 0x163433f84450052 0x3345d0810301ba 0x185c1a440238826) (w 0x19fc39480cd0046 0x8e06e85630826 0x9425385090f19 0x1c4420380e10d62)) (q (w 0x3bb4583862f0882 0x111439480231cc6 0x8e20981030cfe 0x104c011873f078d) (w 0x168c452402382fe 0x2bca012c02301ba 0x120c01280298f26 0x8c2ce8a770aaa))) (q (q (w 0xa2012c0dd0b46 0x8c53b85550906 0xa606e859d0b46 0x2a5435686271391) (w 0x168c0118445004a 0xc4535402581ba 0x7841d487fa805b 0x29ac0148a7e808b)) (q (w 0x3742c685a30046 0x14620b80be8053 0x24944c781950081 0xf4c4b680550832) (w 0x5140e581e903ae 0x1f643fd81db0196 0x1060868327103e 0x1f647878d010285)))) (q (q (q (w 0xe4440b881f1556 0x43418180410646 0x384776835113fe 0x15542418af51616) (w 0x1634535859d14ee 0x3742d180230442 0xa417d8235004a 0x3742d180231392)) (q (w 0xbfc2b6806e8083 0x24944c7896d0a6e 0x2bd40f481d703c2 0x8c53b85550906) (w 0x1a606e859d0b46 0x3742d180231391 0x86a05fc35100df 0x269413d81430486))) (q (q (w 0xea44b6856d01da 0x27fc08683030ff6 0x2bd401482fb017e 0x29ac01285550906) (w 0x8c7998a950b1a 0x2c1c73180dd0b46 0x1bc222867f0082 0x7ac0348a16804b)) (q (w 0x8c57a8a77004a 0x120c06e85a30b3a 0x1bf417940258aaa 0x52c0a782368053) (w 0x1ed40cc8c028083 0xec4307406991c6 0x2b0a037c7330b2a 0x1ba05fcadb0df2))))) (q (q (q (q (w 0x2b12037ce9f0992 0x267201ecbdd007a 0x2f7a065c56109aa 0x14ac3598b95019e) (w 0x338459a877e819b 0x2ce42b040cf908a 0x3763b9856081a3 0x179429f81df0d31)) (q (w 0x9e405140e18736 0x2e0c5b640ed8e72 0x20a411541038e8a 0x6e413a88e3039a) (w 0xc0c08287450206 0x153419d8428825f 0x4d454f83830e16 0x6dc07288f315a6))) (q (q (w 0x3a3c1e485bb1162 0x1d5c41b8bb70b3a 0x7609f8615003a 0x72072c08101dd) (w 0x25a00ece47016e 0x25e49e85ab041e 0xc449f8ba71dfd 0x100c2fb80e5012e)) (q (w 0xd4a09ac51d012f 0x25c09a820f06da 0x7424185f71c8e 0x167c2c5802c803b) (w 0x2ad42c580b7156a 0x4d61b4804a812f 0x1ba209cc84b016d 0x52e04b813916c2)))) (q (q (q (w 0x53e2198a2f1545 0x12a042c14b0109 0x33cc4c7414b86d6 0x8720bfc097106e) (w 0x33841e98ab10396 0x25c41b817f020a 0x2da0bfc14b010a 0x25c4c0817f19e6)) (q (w 0x100c3b18667025e 0x25c52c817f010a 0x1bbc3408340816f 0x1d8c57385230532) (w 0x8042e9419594aa 0xd0417081c48333 0x1aec14383ed180a 0x71673d83dd0c16))) (q (q (w 0x25c19780b70329 0x5fc0428743027e 0x2dc20280e4816f 0x6d425e419582fe) (w 0x1f6c59c8a9d0c46 0x238c46c8211044e 0x28b421987450206 0xb020dac98b130e)) (q (w 0x89c06886931a52 0x2a7459c84330422 0x33cc0da41c791b2 0x742788085032a) (w 0x6560bf80b701ca 0x1dec03b86c71945 0x740dac4050cbe 0x2de0bf80b701ca)))))) (q (q (q (q (q (w 0x6e449081cb0ba5 0x65405b812f097e 0x5fc04284030ec6 0x13f42de8606816f) (w 0x89c68b86230aae 0x4243518a450422 0x257c1158e7b038a 0x4fc27885f7065e)) (q (w 0x40c18182750e86 0x2a7459c88e31052 0x25fc100874511b2 0x28fc0bf8a49025e) (w 0x1d8c2018085012e 0x245a0cac01d016e 0x4bc4bf81dd0332 0x1d8c20180851492))) (q (q (w 0x65405b801d02fe 0x18e47968d168333 0xd418d80ff199e 0x6540cc87771d86) (w 0x236414a87b51672 0x1d1413a810311c6 0x13c4181832f0006 0x2dc51f817f1492)) (q (w 0x6d40428097003a 0x5fc05b8a3f01ca 0x2a6a042c01d012e 0x29042aa8ce1030a) (w 0x3a1204bc01d0102 0x293205bc65f0e36 0x20452080b7012e 0x1dc76a4097803a)))) (q (q (q (w 0x162c0db89771986 0x197c0188a410a92 0x293401d81f880ef 0x25c51f403b80ee) (w 0xee042801d0076 0x34d43bd88311edd 0x21400e82fb1daa 0xec02586650cbe)) (q (w 0x2a244ca804a80ef 0x36ec17186630ef2 0x6dc20588f31502 0x3844554858b0ca6) (w 0x25e425865f0e4a 0x2de4798e9f1edd 0x2dc037875907e5 0x21401d80770cc6))) (q (q (w 0x197c17d8ed5003a 0x2b247428a8081cb 0x5fc072804a82ff 0x1142072c0770cbe) (w 0x1443ac8ed5089a 0x1c8c35687790532 0x1dc04b865f01ca 0xee00e80850076)) (q (w 0x1dc01d836b0059 0xc432b403b8096 0x14643bf40519696 0x238c3da80778d66) (w 0x25e028803b0e8a 0x188a04fc09f1c7d 0x25fc4c384330422 0x29f2072c8d9153a))))) (q (q (q (q (w 0x3940978a490f36 0x1d8c3bf8b710d46 0x236454e801d0806 0x238c3da8aa30722) (w 0x396028803b0e8a 0x182c37183e50831 0x39410083430efe 0x238c3da8aa30722)) (q (w 0x396028803b0e8a 0x1d646e8814f1285 0x74072893b1cd6 0x2ce447187b5010a) (w 0xec3a288d9153a 0x21404b809f00a2 0x76028813900a2 0x3bc2d6841502b9))) (q (q (w 0x76028801d0062 0x7401dc2030095 0x128c018843a803b 0x16c2f182ea80a3) (w 0x21dc0a48def06fa 0x22a43ed8bb110a6 0x184c33188ab1146 0x1a2c27240858866)) (q (w 0x16d450b80978b3e 0x25c535409f8906 0x246a04bc4830062 0x1f54072c2511292) (w 0x10cc73e8983142a 0x1ba40188a510cc6 0x20dc74f84cb06de 0x7404f8097014e)))) (q (q (q (w 0x13dc0e3405180a2 0x214c3da843316da 0x238c4148b4311c2 0x235c5d883030c26) (w 0xc405d8050812f 0xf7c56340518096 0x15fc0a68588813f 0x198c3238874814f)) (q (w 0x12a077cdef0866 0x1a04025412f8462 0x1994011893a8273 0x12a011c63b064a) (w 0x94c025414f865a 0x656337804a82ff 0x1e7a0ccc6630985 0x27c20dac0ff0212))) (q (q (w 0x8a44b741c59b2a 0xbc4f941c7859a 0x30ca0e6c9f513e2 0xd6402541e98df2) (w 0x12a101c9f303f3 0x834206421b8946 0x10b42e1881e841b 0x187446c42279546)) (q (w 0x8c65ce843a8453 0x12a11ac6750095 0x64402542378d1a 0x19e033804a8323) (w 0x12a11ec2550095 0xdbc02542338466 0x93e3c788d48497 0x94e02582fb15b9))))))))) (q (q (q (q (q (q (q (q (w 0x9562128427096d 0x2ca46ea85030dd9 0x97e3358f2b0d8a 0x3b1c132c5b90da1) (w 0x288429a867509ce 0x12c36285831baa 0x399c1bd833884d7 0x238c675882908ae)) (q (w 0xfec1af89410e8a 0x29dc39b86c50cce 0x261408b83d31d3e 0x27d41358a6107e2) (w 0x11ac763426b87d6 0x290c07c8dd50142 0x4d44a040a184d6 0x29bc245825c84d7))) (q (q (w 0x2861f783eb0142 0x317c69180d71d8d 0x2843c2875d1baa 0x2d8a050c6c50e6e) (w 0x8d405040d7822e 0x45e1a8804a8143 0x95c19186f70535 0x1acc763425782a2)) (q (w 0x9ce17a82b084bb 0x338a087c597021d 0x9a414542878d6a 0x1acc3668619080e) (w 0x2862134c7251db6 0x250214ac96f0222 0xa665e7898503aa 0xa6e20f8c931281)))) (q (q (q (w 0x246c492802f1231 0x240c0f5891c8583 0x79c0f68940859b 0x263c0ea894a83db) (w 0x25b40ef894a85ab 0x28c412f8b5a85c3 0x255c445890e85c7 0x41c148808705d7)) (q (w 0x167417189f313de 0x27fc0e685a11266 0x322a043c5f70296 0x166c12a42f38d02) (w 0x1c8c152425580f6 0x5c400e88cc854b 0x9ee13d804a85eb 0x22f217fc68b0095))) (q (q (w 0xc963c983138296 0x9a433081b91199 0x30ec5b88b5f113a 0x33cc39c897d081e) (w 0x52c51c80311192 0xa1c0098a9b03c2 0x16ec3ab8e8f11a2 0xbd446a8725098e)) (q (w 0x4d473542699186 0x130426684c704d2 0xa1e3ca8a3884d3 0xa1a196c0311185) (w 0x22f470888d5033e 0x2324461842504d2 0x9540254269865a 0x13042668269101a))))) (q (q (q (q (w 0x6e212ac8c3098e 0x25f4466828783ae 0x22f40258cf306a2 0x10a436a88d50f2a) (w 0xa9444e8661084e 0x234412a88d3084a 0x1bcc51c842b1a5e 0x1304266880d1986)) (q (w 0x95613488c3098e 0x1614152c117026d 0x1e5445e873919e6 0x13344068429084e) (w 0x16dc26384c11186 0x9542418269027e 0x2272196c7430bee 0x10ac333804b05e6))) (q (q (w 0x4d445e4339884a 0xcb473587950677 0xcb626384c1099a 0x72c0ef8f930025) (w 0x1b342cb88d31d86 0x2414422803901f6 0x203421484270e72 0x9a426384c1099a)) (q (w 0xbd445e82550672 0xe6461832d11aa 0x133401c824b11e5 0x50a17ac4c70982) (w 0xcb60f58433068a 0x235419680fb0b11 0x109c331804b0776 0x1ccc38d80b70852)))) (q (q (q (w 0x1334406803911e6 0x95426384c11186 0xbd446982691142 0xbce179846884ab) (w 0xbcc44e82550625 0x1094215803911e6 0x131c26088c3099a 0x12602480aa8073)) (q (w 0x742055c2c50621 0x318c1cd41d18b36 0x30e39d80c284ab 0x15620f6c1ed0599) (w 0x1ce403e42cd8a72 0xbce29883d080fb 0x3da17ac3ef1b51 0x1ce426840f78aa2))) (q (q (w 0xc4e39c8b3a8623 0xe6a196c7390755 0x198423343398a52 0xd0e0fa843e8683) (w 0x12a177c2ef0095 0x8bc02542f185e2 0xbee17d804a845f 0x12a17ec2fd0095)) (q (w 0x99c02542e585ca 0x1e603c804a84cf 0x12a03dc07b0095 0x1b4025407180e2) (w 0x18e031804a80db 0x12a035c06b0095 0x1d4025434586ae 0x12e17b804a80eb)))))) (q (q (q (q (q (w 0x3b2162c2c50b4d 0x131c266880d0072 0xe613488c30982 0x18d2076c5931aa9) (w 0xe2134c2c70466 0xf941a142f78f1e 0x22f431a86330d62 0xea41cf82210026)) (q (w 0xc0c13a81030722 0x10ac13487bf119a 0x10a42138039084a 0x23421a1c97d0272) (w 0x3b444f86651e56 0x4e4213842511aa 0xd0e1a180390f1e 0x3b1c1a4c3250071))) (q (q (w 0x130426384cd04fa 0x4da1a1c3431472 0x1224482857f0b2e 0xc9451c41378e72) (w 0x3dfa192c0390f1e 0x109409b8351825e 0x68409c8429084e 0x4de19288d50686)) (q (w 0x133407682f71d8d 0x227c11b84c1098e 0x24f2076c425084e 0x1e4401c40238046) (w 0xd0e3c88a38864b 0x23521a9c7371b95 0x1e4419d435785ee 0x4e4134433b8072)))) (q (q (q (w 0xcec1258a3884d3 0x227433380ec8677 0xd6609b874501db 0x10cc0cc80dd1b91) (w 0x9ba1b4ca9d1672 0x2ce4034862101ba 0x391c44f406991b2 0x188c3c7843311aa)) (q (w 0x23641088a9d00d2 0x227401c80ed06b2 0x38647064069826e 0xe7c181895101f6) (w 0x52c0fc88bd119a 0x23542ca8e850e06 0xcec46980390692 0x1a451c80dd85fe))) (q (q (w 0x37417b8a3880d3 0x3741928a3881db 0x395409d83f8826f 0xcec2128acf1cce) (w 0x1a4450858b0a92 0x3b446a8137117a 0x1ce420e87608423 0x8442c58e470a92)) (q (w 0x3b446a8137117a 0x1a619d80691142 0x3b638582ff0e9d 0x109472a80f30acd) (w 0x3b453440f38676 0x22f41a184250e3e 0x2332076c03901e6 0x2332079caa3022e))))) (q (q (q (q (w 0x234c1e983e91e1e 0x4de03488c90676 0x3cc1c882fb0831 0x80441481370f6a) (w 0x167c51c8325117a 0x34ac46840f381da 0x238c3a2866507e2 0x28e419288bd01e6)) (q (w 0x3b42ce889f0b3e 0x234412f889c81e7 0x227c3a286650cce 0x4e435f413780d2) (w 0xb4c04486ed0dd6 0xbec29c82cd018e 0x74c02a88e705e6 0x50c0a280130396))) (q (q (w 0x4dc47187db1eae 0x22f4079897d020e 0x232401c8763064a 0x167c51c859d00d2) (w 0x4e19d88d301da 0x52c51c40ed86ae 0xe43c988bd01da 0x227a009c01311aa)) (q (w 0x79c22e88e7070e 0x39f43fd864512fa 0x1a44648e9f11a2 0x22843c988d5073e) (w 0xe419d88d30026 0x3b40fc88cc81db 0x93a076c14b117a 0x1a44648039005e)))) (q (q (q (w 0x28e2009c0131142 0x86c009c01301da 0xec45e40699472 0x1a401c80130f22) (w 0xfc469589d28073 0x151435088ca80d3 0x11745d8821f0682 0x329a076caa717b2)) (q (w 0x1d52079c2fd0412 0x4de54187451166 0x8460bf823504f5 0x87e178812f04f5) (w 0x1ddc4b78485152d 0x249c46c81cb0412 0x1d1447187db04a2 0x230c2a889048413))) (q (q (w 0x93e031806d1a22 0xb362928d751ed5 0xc1c02b86490491 0x77c56d87770dee) (w 0x1f6c51d8a19052a 0x235c5d888e30f6a 0x11fa02bc1790e8a 0x17449381171116)) (q (w 0x14bc16642498eee 0x22405e824f018e 0x29e4099809d05de 0x72c0ea81eb1322) (w 0x15c3a0896f0492 0x18ec2aa828f1402 0x286412889270906 0x15e3a288e30fb6))))))) (q (q (q (q (q (q (w 0x238c3da831b0029 0x238442988d91672 0x2760ee8776802b 0x1c4c37f80eb0081) (w 0x3ae4d487aa8083 0xd6c55183cb13fd 0x17d2099c7b50722 0x2ce444a86010356)) (q (w 0x3243d18e29111a 0x60c00b84d709ba 0xe4425985d5030e 0xee2124c0350102) (w 0x2044c7811d1546 0x5c3da8555106e 0x1fac0c180c9030e 0xd44b685d90722))) (q (q (w 0x1f6c09981430292 0x9262578248823b 0x2c4458840d142d 0xe4440480830566) (w 0x46a041c017151a 0xa4c14b840d064e 0x6a40ab82490106 0x1e7c3d587c1023a)) (q (w 0x61c0c180170192 0x5240a180350bb2 0x1ed43f5813312da 0x20e1c888410fb6) (w 0x5c16f8ccf1029 0xc0c0a480b11b7e 0x2a2441287d506ba 0x18744ff83d3051a)))) (q (q (q (w 0x32a46708f8b1cce 0x285c1dc87390eae 0x17642aa8837146e 0x1be45ab40b1931e) (w 0x6400d8017160a 0x662e2815a802f 0x6e54683cd1425 0x286450586f3140d)) (q (w 0x2e646e640c9879a 0xa2a08dc303135a 0xb0a08ec2f105ca 0x4ce5268a6b08ba) (w 0x1dd43f0829d04fd 0x61c37885430032 0x2a541d18c650306 0xf6c1ea898f0772))) (q (q (w 0x2a340f4833507b2 0x1f4c5558ab30fca 0x9545358b911246 0xb840a187d51672) (w 0x2ad200cc96d027e 0x112c319415b8b2a 0x43408c41a98d5e 0x926296825283d3)) (q (w 0x27d2127c0311299 0x1e443f94253822e 0x39342388eb0852b 0x1e440508a0c852f) (w 0x29e43c88886853b 0x1b7c2c142b3862a 0x2be415c8ec68587 0x8f432d42b989fe))))) (q (q (q (q (w 0x3a6c13042cd88e6 0xbbe709813a85a7 0x316a17bc5431b85 0x375c764431b889e) (w 0x29bc18f86130cc6 0x644097839f0606 0xe6472141918442 0x92c1598a76863f)) (q (w 0x36c2192c5710567 0x88c312406380c6 0x94521433b8d4e 0xd0653886970cca) (w 0xd0e35982a10efd 0xd2614e8a8714f1 0x1bbc24b849d0afd 0x2d9c09786b10c66))) (q (q (w 0xbec5858ec70a9e 0x29e43c883b7141a 0x1a5c32f8739037a 0xd2453886651486) (w 0x90c442859086af 0x29cc513827b0076 0xd661928941021a 0xd641108b9b0465)) (q (w 0xd6e29f842d093e 0x1c243c486d90c5d 0xd446ad8a9b0dfa 0x1d7463789f506b6) (w 0xbec2af8b0b1d8e 0xe40b685ca86a3 0x356c1ac870b00d6 0x1ac4316828b0892)))) (q (q (q (w 0x1bb437786cd1c96 0x294c63789f506a2 0x1d0c53083250b66 0x157c5858ec70eba) (w 0x1a5c1a0866105f6 0xc453c829d14e2 0x2ea0b6c65f0ae2 0x5b6506816d06ae)) (q (w 0x1e4453c83570629 0x2ac401d416d82da 0x19941a48a70853b 0x9d20b6c16d1486) (w 0x3abc1ef83e104ae 0x20a40828303158a 0x2a7447187b50fb6 0x29bc01d874511b2))) (q (q (w 0x1ce44c2840f10da 0x5b4539875719e6 0x94c18a87630806 0x1ce4207425784d6) (w 0xd2671983ae8683 0x1ed401d890712ca 0x45c4fa874511c6 0x6e46c6435194f2)) (q (w 0xf4c17d84190396 0x6744b28829158a 0xc0c3a288e30f6a 0x41412d898486af) (w 0x1ce40ce896506ae 0x1d1447187b50606 0x96e39c825a86b3 0x94c01d835904d5)))))) (q (q (q (q (q (w 0xea129ca7906a2 0x45c4fa810d06ae 0xeb2135c3251282 0x2594483822d10d2) (w 0x9417d823701b6 0x3a43da845d1486 0x284538874511c6 0xc944a0800114a6)) (q (w 0x27d2000ca7904d6 0x94c5308001052a 0x612b816d14f2 0x3382050c2790a35) (w 0x2ccc05140e99f6a 0x8b639c8cd7144a 0x27d411680771d8d 0x1ed45b0896501d2))) (q (q (w 0x29e418a874511c6 0x3a639c819680ef 0x94e326825d0ef1 0xf4c4a080370819) (w 0x26146708b27039e 0x290c12987031952 0xc041838305071e 0x63c54b8adb0866)) (q (w 0x1dc1ce892313ea 0x29cc5138a6f0c32 0x294c39c8b610eae 0x1ed43ed884101d2) (w 0x2ec446c8b3911c6 0x2a1c538874511ae 0xde5068a79062a 0xa844b286cd17bd)))) (q (q (q (w 0x1ab45b880bf0272 0x23643da8b39006e 0x1ce4506874511c6 0x29e418a80e914a6) (w 0xe045b88618806f 0xdd41868a250e32 0x284763854f19c2 0x2a1c01b83b904f2)) (q (w 0xc543ab8b610e72 0x4506879114f2 0x1b342c1400182da 0x2d84050837119f2) (w 0x4846c840378682 0x1de03e847d0b6e 0x364422b88df0c85 0x12b205fcc2709f2))) (q (q (w 0x5b6575847d00f6 0x4840b6859b136d 0x31ec1a341218aa2 0x235c4f483891762) (w 0x1d140dc84f901b2 0x764090893501ea 0x1b04189831712f2 0x1b94178811d05fa)) (q (w 0x18ec2a887390dde 0x36650786130cc2 0x8d42c1834319f1 0x3d65b087390d8a) (w 0xe406c842d04dd 0x28241c88a0f0cc2 0x4865f6826e81b3 0x1b345ef80d90a56))))) (q (q (q (q (w 0x283c3308b610542 0x1ce405086b31422 0x3661c88dab1412 0xe4406c82370241) (w 0x1acc0508a090efe 0x3d450886611b56 0x2c9c49a40d9941e 0xe340b480bf0802)) (q (w 0x172c36086cd00ee 0x160c0b18ce1032e 0x198430980d919f2 0x1d5c3a180f51422) (w 0xe42a88b610e72 0x2e5203bc1bd141e 0x126c6c840bf8682 0x2d2c03b40d989fe))) (q (q (w 0x131409a8a5a80ef 0x2b1455588d70e8a 0x3ec0048ce107a6 0x48601880bb0f2a) (w 0xbec0b1c22f04f5 0x5a603a823716ce 0x16020b6c7430696 0x5b423e85750b6e)) (q (w 0x2d843a18ce109b6 0x162438180a282db 0x63e5b0873908fa 0x244c00586910885) (w 0x1c40c7859b046e 0x341a0c7cb610e72 0x184c0cc8fa909ee 0x4840c7816c832f)))) (q (q (q (w 0xc405d8077037a 0x296a090c0010f2a 0x1ce423e8d91014e 0x2fc00581690a9e) (w 0x4844f482f504c2 0x245b087390eae 0x1e5401880bb00ee 0x2b4457840a78002)) (q (w 0x235c7618bb101f6 0x3642090c74503ae 0x153c593812908fa 0x4a409089348253) (w 0x1b0450884c512f2 0x160c0618c6f1e9e 0x30e1978b610eae 0xe44090c2290e89))) (q (q (w 0x24411782f10562 0x25642ec86b30912 0x13146d58a0911f2 0x2fc5b080c30016) (w 0x2d8405380c30016 0xc405d8077037a 0xc32048c0010f2a 0x284005864d16ce)) (q (w 0x2441dc827906fe 0x6f45b087390c32 0x1e5401880bb00ee 0xd043bf40918002) (w 0x2c053c6b301ea 0x1dc04886c50b06 0x1e5401880bb16c2 0x29c00740778002)))))))) (q (q (q (q (q (q (w 0x2465b086c50b06 0x29e0188b4b0175 0xf2c4ac85d90241 0xe4406f839113d2) (w 0x24604884c50efe 0x122451283890b95 0xc4c007854f19c2 0x1d5c04886b50d66)) (q (w 0x4f2048cb610e72 0xaf415a82450d3a 0xe5c3d288050576 0x2ce430e8bb11352) (w 0x236446b82231052 0x1d14081836111c6 0x24205fc6130606 0xdc1e24091837a))) (q (q (w 0x29c0748a090122 0x1e5401880bb00ee 0x3ba43ea40378002 0x50c1ef83e102a2) (w 0x75c0828ced1c1a 0x28041818135129a 0x26440bc8a91022e 0x1de2aa828f04b6)) (q (w 0x2534048c1b908b1 0x1554147825b1322 0x1e5403b85ff026a 0x280203bc78f1a7a) (w 0x4b439f81d70372 0x2644377865f00ee 0x34f42aa828f04b6 0x12fc50040a78f1e)))) (q (q (q (w 0x19ec03b812d0e7e 0x1554147825b1322 0x30e3c78a4f1a7a 0x30c36282350dcd) (w 0x29c2958531124e 0x49c2db40c38f1e 0x2cf429080c10b12 0x160c375800f0a06)) (q (w 0x1dc1af40df8e72 0x1b1469e867b0b6e 0x1b2c00787391856 0xa3c061874301be) (w 0x43c780370aaa 0xed407d829c81eb 0x166c29b80d9129a 0x31bc1e98a0101ea))) (q (q (w 0x3c3ae87871856 0x30c06f86cb014e 0xa3c39c8d3d0e86 0x43c780370aaa) (w 0x10c3588454814f 0x2dec0078d9116ce 0x1b6436b800d000e 0x13a403584a68087)) (q (w 0x2dec36b86d90086 0x342aa828f000e 0x3c11b8c5e8087 0xa3c02180c38b06) (w 0x10e3c78d3d0aaa 0x1b1407c8583001d 0x19ec03b803a81b3 0x3c8a03bc78f1a7a))))) (q (q (q (q (w 0x3c35b8a9b17f2 0x10c03b86c50b06 0x1e3c2aa828f1a7a 0x5dc208819a81bf) (w 0x1e245b3875f055e 0x3426486cb0f06 0x78a07ac25b0e72 0xa0417a825908f2)) (q (w 0x3d402180df00ee 0x15541478739014e 0x43c780371a7a 0xdc0008d3d05f6) (w 0x401b8d3d0692 0xe9421a86388087 0x2ce430e85611352 0x2fc3a2810311b2))) (q (q (w 0x28ec545867b0076 0x25bc0e380331522 0x155408b8a01149e 0x160c23a84ea80ef) (w 0x1dc3628235047a 0x1554147873905f6 0x3c0278d9080ef 0x2a0c1108b0b04f6)) (q (w 0x2a4451d80bf0206 0xa3c0038b7b0066 0x157c035800d0aaa 0x13c10f4033846e) (w 0x2c2c0078d9116ce 0x2a2c01d803310e2 0x45c2af8a0101b2 0x2dec17d823700d6)))) (q (q (q (w 0x10c0e3896f00ee 0x34f43c78555051e 0x1c0068001006e 0x9ec1108b6c8067) (w 0x196408988c68087 0xaf427d80c30d56 0x4dc2c8864b0d82 0x2ec44d680430486)) (q (w 0x238c46b88290f6a 0x1ac51d83030e8a 0x198417d82370abe 0x4d44a6404f9506) (w 0x45c0278a0080d7 0x8dc36282cc809f 0x2a2c027803a80ef 0x722027c02500ee))) (q (q (w 0x1d7c2ba8175009a 0xfc412d84bb0262 0x1ce400689911a7e 0x280419580bb050e) (w 0x4d408b8745129a 0x34f40278a4f0cca 0x1e3c52f878f0f2a 0xaa4023827a801b)) (q (w 0x8f476686e71cb6 0x2a2c3628053046a 0x34f43c782fb001a 0x3600080370066) (w 0x2cf2019c0691321 0x317c7b5855f0b6e 0x1b1411a8d230b06 0x1bb2026c28f05f6)))))) (q (q (q (w 0x2a0a027c6cb167a 0x293c35186af056e 0x249c1da88dc80d3 0x3dac03486ef0a62) (w 0x19ec2db807d009e 0x2a2c14782fb149e 0x1d0c09f8555009a 0x26440eb8090809f)) (q (w 0x2c2c56a88710626 0x75c72b406985f6 0x1e1c69f8a0107a6 0xa3c39c875d18de) (w 0x1a47b540778aaa 0x157c2aa828f00ee 0x134027803b05f6 0x13e3a1813f0aaa))) (q (q (w 0xec3a2809708b1 0x4e411b8a83149e 0x134545804f0cbe 0x13609f87430aaa) (w 0x96c07d843712dd 0x2ec14389910066 0x293c3a28d3d0656 0x8dc54584590f1e)) (w 0x34f43c7865f046a 0x9f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033376864),(1,1491011),(2,68009973514660070887989272),(5,119860593524869),(6,15033491577),(7,119860593524871),(8,119860593524883),(9,80273342496821),(10,113945095804292236501753861),(11,227806659116024778670930468869),(12,5030423855269040475974830789959702),(13,65977878904896),(14,139103321989175),(16,70126110122245297188110493),(17,5608355191693888880664),(18,15369674953),(20,9039940542793661399240),(21,116561655931021),(22,139104865665144),(23,123703179010133),(24,2072663),(25,623986766942202851551567904798),(27,16980377721),(28,9798992004),(29,1581108),(30,1396149973036736519),(31,1013416031312355400),(32,1130498624762978356),(33,93095848192301450693894197),(34,37782510923150869070585881),(36,113262516691087),(37,1253428),(38,623989486766731803115586756633),(39,9298208425538191368217),(40,9335079445721493610551),(41,15504023687),(43,2810155252478142160324339403671975869710508057),(44,17614360255194815450199046304487841801),(47,87421711753363),(48,762601289891228060355339108358),(49,6493974577307047788679),(50,262474421489161483201370275844),(51,10268778631),(53,138551418126360),(54,9731907717),(55,1121520016971981000),(56,10268778629),(57,127008962355252),(58,13490004101),(60,13490069641),(61,13490135177),(62,1035948325315731656),(64,16979255381),(65,71949597335563681151716696958540447769),(66,59318949502366034511406226078980874265),(67,68010084204127316366245919),(69,14698127507),(71,6247244621162532862840330510188548),(74,1026944424730042468),(75,933438225492970897113157656629),(78,4464580456143554486280),(79,11437373171306787676191),(80,16980222004),(81,16980558068),(84,62265583384414002768642182),(85,959370085729984564),(86,1013428673682341916),(88,23112760194056318374187030020315855992343041859597),(90,1121520015763562653),(91,981897982155620454),(93,14362288214),(94,569512871704852527901645709457),(96,1949907),(100,1121464482708127808),(101,6896712543703496560643748416192537),(102,9335178536457564922013),(103,139104060367005),(104,229254349103172),(106,100067571884085),(107,15237433991081509568543),(109,8560316177031829520541),(110,9187446902900583858229),(112,3210116310531607601177),(113,117107988783156),(114,693314431973088860006926262297),(115,963870386418819095),(116,16980304085),(117,122416283436329225825599492),(118,562166576816164867855144833048555854962692),(119,3800484193329771782180),(120,117107988668468),(121,1013396237553074312),(123,8486470661089399333011),(124,127007351972033),(126,14647012049144898576388),(128,423386195876323347),(129,544992733207896100),(133,3468379739159299039239),(135,1013428127551463577),(136,1261043631738003478),(138,3800421137435417001991),(139,1581239),(140,136352394838070),(141,3726656680787983114245),(142,1523889),(143,63476206507166281402400796),(145,9076843046387410395302),(149,1108004270018650259),(151,15369347237),(153,6937198167393267421107041014636569),(154,1581209),(156,1908965),(157,5756068781163868618805),(165,2040001),(167,1499188),(173,136904298913999),(174,123709488275616),(175,28320028682343657189770627135904773739536898375684),(177,8560081978854546145413),(178,9150598488138068787264),(179,1108004270019068039),(184,139103321989303),(185,584377824689800799288105926788),(190,9150485859658302169097),(191,15503646887),(192,9261337509272361509036),(194,8301989706253074374761),(196,837758051981418645),(197,1044961020786090036),(198,4464580474287509905446),(200,37221893147397071876790059923281551415),(202,231),(203,32705069114395361789558216706421112410616195743810),(204,13134568225872584286281),(206,1387177408264028189),(207,16711868629),(209,11437229051169432920091),(210,11437229052819035906075),(211,1261060126694170649),(212,1044961021927202980),(214,574474001627545014367587459225),(218,14351864157159685283844),(219,139103322202328),(220,4464580470437675524121),(222,2072805),(223,1261048029784514577),(224,126457260597391),(226,9298113876332685008950),(227,1135023664799686749),(230,7896161326732369723446),(232,968387732828315801),(237,3210012724991399206937),(244,9150454321264556449815),(246,1008889889078911009),(247,102762605791365006472323078),(252,2039991),(257,136903559659574),(260,2810200175898316094025827003469369913022783513),(262,8194885793539350061414097764057120),(264,1040432131049029768),(265,62644859306504348157042580413921566728),(267,711652309847171095),(268,1062184593451192378466970574870),(269,2039860),(270,15101190304),(271,1044961019242528904),(274,107598382910851810972770309),(275,7268431542940552585269),(277,51510100117918976274520047852777078806),(278,9335038907825813635229),(280,16980295766),(281,15369281588),(282,1908967),(283,1908937),(284,125905692565556),(285,28412966764657727915679769),(287,1121515618522071112),(288,136904230830134),(292,125909182554305),(293,2039961),(294,13893116063),(295,83571205922840),(296,1261048032200433681),(298,186922815889437),(301,118210453299357),(303,1040457422366900417),(305,8486403079601895841820),(306,127558852731087),(307,1450151),(308,125909249589300),(310,9187491964187369340992),(311,4464580486932766097461),(312,118761685926023),(313,8707732500884695056524),(314,544992733543440434),(315,1121523865061351574),(317,1044931881714614408),(318,136904567431383),(319,1806001728584532012),(322,8781695134059420057773),(324,16979968052),(325,12483674284),(327,138552828133500),(328,4464580488029794443289),(331,8080646800016091455645),(332,1008893188150665249),(333,1008892088639037473),(335,139103657705574),(336,9335160517663089557693),(337,130857454665901),(338,7121154864766029807750),(339,127008694149296),(342,1139537164662710374),(345,123159664861280),(348,67707815860245159870644320),(351,972894631259349140),(352,9150598488138068394000),(353,120410953359537),(354,1071975472865378356),(355,16443547700),(357,7646993353096355283106507201757239),(359,9298172442926567243900),(361,609136020532996765651261833383),(362,9150296712871999447073),(368,9150287705672744706081),(369,64684910916306936429092918),(370,1450159),(371,3468379729264097099801),(372,13023838211936069525533),(373,1013409975340597264),(374,76473634753504604918628509),(375,4949442797771027097356962188402741),(376,1450157),(377,923344037020311688),(379,28317776302992226065708179424734441930310205775876),(380,1099008066954502308),(381,1581233),(382,1450129),(383,2040041),(391,12550823988),(392,8486515704233505390745),(393,14429814943),(396,71333560125763489279221905),(397,73752924578173869939130501),(398,136902083084342),(399,169333179768885),(404,32522202938429873100096173426273447123889749729305),(405,113945095885364726577160217),(406,1103508367040241864),(408,1022571721747150195295640870967),(409,15503720512),(411,11400650846885726822460),(412,26297272802364132197392413),(413,107599010100150317097590829),(414,127557309030589),(418,1499289),(422,6896593732291355463455466140115026),(423,1135012671898484789),(425,127008761258182),(426,762601289780502559914660511748),(432,31435797993682744155455493),(433,134698496884788),(434,9187491958685516234806),(435,7084401000295847854108),(436,126035128844769811512238133),(440,139100905914420),(441,968361341596360756),(443,584371778990724007074964283556),(444,1531279404482338889),(449,702645114753835061),(453,1639378441399271468),(454,16510312603),(461,8322211925),(471,106115557081245),(473,783720903834050612),(474,9297843639466133823521),(478,37782510923167361879416857),(480,8486515701484524347494),(481,26296719413552718316511254),(485,139100905988253),(486,16711688264),(487,1107989422853562420),(491,11437373174605322559519),(497,9297807599670575439881),(499,110024793861848718532845612),(507,136349710483510),(509,36573843357957120254713887),(511,16711852233),(515,117112150016204),(519,139104731275453),(528,32039670540121858879045636),(529,1121523865665331400),(535,138555176222744),(536,107599010100150317097787465),(540,1013430326977044532),(545,70125667467949770584162437),(553,76472970778817538450620616),(559,7084410015748688412725),(560,106115556958365),(562,170158797820751664250648349056632969486361),(565,1892571),(571,9076766473647597731975),(573,963883583378350214),(579,1062977069167222960),(580,1499308),(583,15503581351),(584,138555176222816),(588,954829648368926785),(592,9003056068993060839629),(597,124825465155388385798840342),(602,15237402456538739040278),(604,1044961022799355956),(605,16510574782),(615,15504023718),(620,1044961021390094500),(623,138554371768461),(624,1207024624592855044),(625,130567973429475023482552332),(630,309514329408655926586499080214),(633,108211478896886720404004943),(634,20771276772418671401920975528800731144),(635,886464203882927368394676707396),(639,120411020517526),(643,31132533327436932286980103),(645,1044947826982265005),(646,14647043593583743614985),(647,14352044306644888641580),(672,9150598488138068492316),(687,127557242003632),(691,118761551593620),(693,84633957822841707158560793),(695,8681180827412480528035263201656857),(699,1134990675491168280),(700,614083549339026091572433305720),(701,123708816744605),(705,15973703895),(707,972895730502197383),(726,1139534415213011132),(727,10330469445491778330632),(728,123709018071197),(736,255041944922882352690147565590),(739,9187455935386055524416),(740,14698561690),(750,123709555343393),(755,120410818732189),(761,27808430090393216138600473),(764,136903425425472),(765,954875284611965063),(769,30528070408622418444886021),(771,15385134050509878386741),(774,5030515478852723785504544193970192),(782,1878051627853119541),(783,139104596779165),(788,1008923972664475713),(792,37780887443024900887068680),(793,1062977070777794724),(795,37780961243513094387474454),(798,4300262072179287339365259423195158),(802,26297272838395678129823769),(807,7121298993149788815517),(808,2213847999418753818632),(809,136904768676053),(813,1071984270166769830),(814,3210116310531607797785),(822,3468379737510031597590),(827,1139523418150256797),(828,1121520015158870080),(829,9298194951023394496617),(834,136905708314840),(842,99135754586070623149301765),(845,1540282755445891091),(847,68623504908040331697814292930874253321),(852,563009332753899549),(871,609138438975003871660595593416),(880,117658012811350),(889,139104932782281),(893,1139548161054728383),(902,13208364209366677250121),(920,127558852550839),(922,137455463751831),(931,257515709381291294091886379016),(933,3800421139085892550678),(937,15237573608719084118071),(944,1108009217821417670),(949,2213857015963857395734),(957,1035953272043544681),(959,16980476092),(960,12618009843414641926169),(964,1949886),(965,9298185943824139460677),(972,29318849450111458238210070),(978,1787965337157812228),(981,1823994134176776196),(983,113945243463828613737652292),(985,3514653),(986,3547445),(987,127008962699471),(988,21763099804354644795244548),(990,125907840344228),(994,3481873),(995,3800484190580992712726),(996,15384953880132746133523),(998,1751958533056086060),(999,1769972931565568044),(1004,3514649),(1005,3547417),(1012,139104663568468),(1013,3547421),(1014,3383583),(1015,3514655),(1016,1130534363924660398),(1020,27918278760),(1021,3210003715043231006745),(1025,4612077878327770497053),(1026,1783483730447679532),(1028,1819512527466643500),(1037,3449141),(1040,2068969206700267029874852973559812),(1044,3547447),(1045,139104731127967),(1046,1026935627428962436),(1051,1139547059529613432),(1058,16980492503),(1059,136904768790744),(1061,123709488111769),(1062,15101141152),(1064,3481929),(1065,3514697),(1068,106115489849489),(1069,14610298737421724516418),(1073,507587455961990950708201242668),(1074,869291495843684413),(1078,139105000005820),(1080,9298194966416557285481),(1081,16980566252),(1083,3514709),(1088,8301899612812734611484),(1090,770030744659466993303550107670),(1093,15100780689),(1099,3468379737511575158809),(1100,3219821),(1107,3481957),(1115,1031444175731146949),(1116,9335115469570778382486),(1122,36573843348953220205944861),(1127,1860053722890649650),(1140,10330505479785952755729),(1144,3121473),(1145,1117012568181407864),(1146,228700566265864),(1154,118211594469526),(1155,1387177408398270493),(1161,1108005919353659542),(1162,11437373174605322534943),(1169,1387144423049437213),(1174,123709487841433),(1188,15100797073),(1191,7416370328337436999816),(1213,15101264077),(1222,53803323994527478711566364),(1225,1139534415213011092),(1227,1135034664748851407),(1229,1071984270032773325),(1231,118211795820679),(1232,1117003217701371920),(1234,9150490364358582894712),(1235,1135023660840157249),(1251,74961702814827057291436184),(1264,1035942826683719814),(1265,15385071003414905135109),(1269,127557309161648),(1277,36573843245363281145356313),(1278,31133049971394929437704217),(1290,126039851215756280784781365),(1293,74357424381469331744735432),(1295,26297272838396777641328665),(1300,122407650373614628820762655),(1305,869299194304897169),(1308,1116972980930379896),(1317,1261061224058265622),(1343,136347764326487),(1357,12953575596),(1358,3416421),(1361,169328817659957),(1363,3383639),(1365,3383607),(1367,1265545583842967574),(1368,2287643992258695602198),(1370,15101264079),(1371,153940822007830),(1372,1261055728110796825),(1374,1400686560898859058),(1378,1396149973036736534),(1379,11437373172956055117855),(1386,1044947826982125741),(1387,1013428127551529110),(1389,1387144422915194909),(1392,10268639296),(1393,16980582636),(1398,9297884160865784561694),(1400,13208364209916567396422),(1409,9150310206077084893214),(1420,4501446954581060010003),(1422,1121531562716569813),(1423,123709555220639),(1431,1076475223330054278),(1436,3416405),(1441,886458763716739102561779728391),(1442,10330613570575056158737),(1444,37782068178780599597047837),(1445,16980304065),(1449,8053587992),(1450,2793757),(1453,8486403093895547002934),(1456,16980304079),(1459,14429986988),(1460,123709555286176),(1462,169328482099236),(1464,16980418748),(1466,262470492037476332793191841836),(1480,3416373),(1482,16980222140),(1484,2793781),(1486,2072825),(1492,725163659088871452),(1494,9298185943824139755625),(1495,123709353615513),(1496,3383655),(1499,16980287676),(1502,16510787774),(1506,1121512861085368344),(1507,74357940935341591244529842),(1508,136899398647832),(1515,15503556767),(1519,139100905914525),(1525,16510787822),(1526,8412616123095850721344),(1527,136903560536150),(1532,16845750444),(1533,26297162157928486757777430),(1536,586846752337617685906125824068),(1539,2535563671855448907461402672087084),(1541,842261101920100502),(1543,8412616117598292582454),(1548,120410617405597),(1550,267426484283635819374929559620),(1554,4612077867332788461599),(1558,3210116313280386695193),(1559,881501563393400308432514744324),(1561,3394583760613008416790),(1570,12101951365465422479368),(1574,135255903658143),(1575,1108004270019092630),(1583,130857454641328),(1584,124825649627337670324174870),(1587,15101173920),(1588,15348159487672958091272),(1596,1540281106178498585),(1603,9150598488138068525208),(1608,1108009217821417622),(1612,15973408927),(1614,108202919607636519171989542),(1620,16980041887),(1622,31133234447846165530992665),(1624,16510337196),(1627,135251608567967),(1628,11437373174605322436639),(1630,3210026235790281318431),(1632,108202919607636519910301769),(1635,154487558414404),(1636,3394583752916427022344),(1637,1878047778421571637),(1639,14647012062339038109700),(1642,1126020317795573917),(1643,1139531116677685405),(1647,1396149973036507155),(1648,16980304062),(1651,106115690315806),(1652,1261025489930362899),(1654,27808430076882417256488985),(1657,139102650900639),(1659,972895731106570441),(1660,981897982156210240),(1661,1139538264443338916),(1663,11437260579116744433689),(1666,869298093987979421),(1669,1108003720128962710),(1678,4464580457792821968904),(1679,1026940575633997924),(1680,139102650818719),(1681,127558852673712),(1682,13134568226422474448964),(1691,99135754568056224505602065),(1694,138551350992993),(1696,11437229051169768464409),(1697,16980558031),(1700,1107991623957446816),(1701,1139520661719793694),(1709,16510361772),(1715,12618036865013211799574),(1717,5030428807029197617494281119072281),(1718,7563957791726800871560),(1719,1117012568382709880),(1723,123709018349725),(1724,1108003719121911955),(1726,9261373541367982907558),(1728,1108016365787996358),(1731,19647073881740212246355976),(1732,136903627808916),(1736,120410953269398),(1746,65289927286993155009855620),(1749,16980287693),(1751,137455463686303),(1753,136905574121688),(1756,11437274089915626545177),(1759,11437445232199360462895),(1761,3456759802610970293228846808983953707041439748),(1763,1062977070912110768),(1764,15385039467770274086965),(1768,16980590821),(1770,15503728817),(1783,1531279404817883209),(1785,1098997070630109253),(1787,16980582590),(1791,1062977070509400240),(1792,123709488177312),(1798,2213848007115335213078),(1800,1139534415213011140),(1801,1098997070630109317),(1802,1121515068766961797),(1805,3394583752916427022358),(1811,16711950537),(1816,1556655),(1824,3210102802479961022486),(1827,15101255881),(1834,123709555220637),(1835,2287643992258695651353),(1836,15100805265),(1837,127558852591782),(1843,2048231),(1846,1695934),(1847,139102919516314),(1849,1387177409069375541),(1851,169337474687026),(1854,292764215905869849),(1858,1121530463204942039),(1860,10330568530181138620424),(1862,136905573990601),(1870,123709554942109),(1871,2040039),(1879,1261024940040331286),(1880,120411020517574),(1888,136904768757973),(1889,544992731664162838),(1890,3468379745757912367129),(1893,954875284611965093),(1896,15101239497),(1897,16980303935),(1898,1139538264174731440),(1900,16980082861),(1907,123708548309145),(1909,93698872323617310477033496),(1919,123709353959584),(1927,11437373172956055117849),(1928,127007083511974),(1931,1261024939771830280),(1933,10330316306611169271816),(1941,15504023750),(1947,15237474523479968129046),(1952,68009198643308840133836824),(1954,1480779323962796200050553404915721),(1959,1139536056761712694),(1973,1135026966690889852),(1983,1044961020786090148),(1990,1433759),(1999,1139538264443093156),(2001,1013419878059147280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a643880250cf5 0x2ec39c8d0b0065 0x1e3c07d810d020a 0xf4c55840339a7a) (w 0x10a03bc1171402 0x347447180550f6a 0x1b1413080690e8a 0x45c50082fb0d9a)) (q (w 0x317a021c0770f12 0x21647b583af0d9a 0x25bc4c8824d0bce 0x10c0f083b503ae) (w 0x13c08b8a010066 0x13452f813f05f6 0x1e3c01b8d3d001a 0xdc69e803b0002))) (q (q (w 0x34f43c7806b0002 0x48a000c0370002 0x121a006c235091e 0x4401c4033846e) (w 0x285201bc00b001e 0x182021c9f7181e 0x1bd44a1855d19be 0x162422b864315e2)) (q (w 0xc0c562803d01f6 0x1ed459c8bb10086 0x238c46c88d71052 0x10cc46240438e8a) (w 0x10c1568a7b12d2 0x1dec01880bb0002 0x13624c8a568087 0x10cc68f809509dd)))) (q (q (q (w 0xaac737826f085a 0x33c3bf816f0722 0x32a41fa80f70d6a 0x33841e980430912) (w 0x1c0c0de877b0d82 0x165c42286cd0512 0x399c39c80a30052 0x45b08e470eae)) (q (w 0x352a021c0310176 0x3ec7618ac503aa 0x2ec45788457120a 0x1d1447188d71052) (w 0xf4c5228a471276 0x1dec42286c119c2 0xa42cb804d0086 0x6f405182890e06))) (q (q (w 0x2d8473386cd1c8e 0x43ab8739108a 0x3b2a014c0310176 0x4743178cfb1daa) (w 0x2dc46e883850e1e 0x10e09c87230d5a 0x18443738c010dd9 0x1b2400682e50cb6)) (q (w 0x3d3a027c235091e 0x27c2030ca0f003a 0x1ae504801d02e2 0xe4403bced90911) (w 0x1d1404b826f13d2 0x1dec5038a1117da 0x2d2c3ab8e67037a 0x391c0de828900c2))))) (q (q (q (q (w 0x2ec670884505a2 0x4014806b0062 0x1862968cf88053 0x2ad445b8dab08a5) (w 0x6dc7088e470a92 0x2ec014806b8b16 0xb3a014c0010062 0x165c1888605156a)) (q (w 0x82449180568123 0x249c4458e5912de 0x238c3ed87b504a2 0xa44a680010e8a) (w 0xbc437740578f22 0x264204ac1390d62 0x12241898a010372 0x430581cb012a))) (q (q (w 0x84a053c0290f22 0x249c2a7805d03ce 0x144429685391ed6 0x25bc4458926817f) (w 0x28ec000832904a2 0x238c3ed80290f22 0x1d1446c8a9d1672 0x293c0538a830f16)) (q (w 0x2fa053c0290f22 0x15c3a280a70a46 0x293c33d8091129a 0x43c8804d1516) (w 0x182026c0290e72 0x165c1888605156a 0x27a4082897880af 0x50c04a84890626)))) (q (q (q (w 0x186000860b0396 0x148c67c854f023d 0x1740df814903a6 0x18429685391222) (w 0x23643ed8369141e 0x2864000874511c6 0x182048c6650052 0x1863a288e30fb6)) (q (w 0x2a74692876d0ac1 0x1d1446c80a79672 0x28640308bed141e 0x281c49a86650052) (w 0xac404e836680c3 0x17411c818b0056 0x29c427409d940e 0x2745f68a0f092a))) (q (q (w 0x1b7436c838d0516 0xb0c02e85c90d9a 0x33e4488854f0b06 0x1444291852d0a72) (w 0x15c49a809100c2 0x281c50c8a110cca 0x1ce4000804d1412 0x1ce450d404d8052)) (q (w 0x4723804c80af 0xa3c3c88164809b 0xa40008743009a 0x18655a8056809b) (w 0x42a4858b1c8e 0x101c6f94091809a 0x1814288852d091a 0x42d0809d956a)))))) (q (q (q (q (q (w 0x23844298a8b08ba 0x2443c880bb0e8a 0x29e02687290052 0x168404e86fd17d5) (w 0x214c22e804d0002 0x2a0c38686c111c2 0x1d1446b8bb1014e 0x293c04880bb0cf6)) (q (w 0x29e01487911516 0x2a8c141848913d1 0x15a442a81890f6a 0x101c2e58609013a) (w 0x18142968cf90eba 0x159a04ec001156a 0x5bc0c48009105a 0x27437e8729071a))) (q (q (w 0x10e43ae85cb0752 0x7ec2968cf9080e 0x182430280ad040a 0x281c00085a1156a) (w 0x117402680291432 0x284433280910176 0x124a004c0a7140e 0x254288853907c6)) (q (w 0xcac4298a010912 0x1174000874511c2 0x1e4454580910176 0xcac3a2409d8052) (w 0x2a2c04880bb014f 0x2642056c0290f22 0x1c3474486c11932 0x235c3ed8bb10d3e)))) (q (q (q (w 0x2a0c3a2861311c6 0x28ec04880bb013a 0xa40568a011516 0x293c33d824f0f22) (w 0x2ec00480290f22 0x174488409d8122 0x25428885390926 0xcac42989e90912)) (q (w 0x24d4000874511c2 0x24405d845d0012 0x2745038a110cca 0x199405389e8815b) (w 0x124c27980ec814f 0x1a7c42984310d2a 0x238454e8aa71762 0x199422e88d911ae))) (q (q (w 0x283c3a280bf8c26 0xcbc3328a03015a 0x284449a8a19014e 0x2ec004809d140e) (w 0x2004c0290122 0x2602680091da2 0x19ac3db899b1ed5 0x19541428bf8809b)) (q (w 0x1b1411a804f023a 0x2eb43af870f0e6e 0x1b14026878b1506 0x293c52f828f1cce) (w 0x24000846b0f22 0xb243f840918052 0x133c026847b0a06 0x11ac33580531e56))))) (q (q (q (q (w 0x13636287891cce 0x18142c582350d9d 0x1b142358f6b0a5a 0x399c38780910e6e) (w 0xa400080090f22 0x14c11a899680a7 0x40048791009a 0x6043c1404d8052)) (q (w 0x14cc33982a70546 0x1cdc3628001009a 0x19ac4cd404d8012 0x348c151818080a7) (w 0xccc00440918d8a 0x6e45764009809a 0x9d41c884190396 0x17dc4a68a010606))) (q (q (w 0x2420180290002 0x2a8c3b881ee809b 0x28044fd8990813b 0x1db40cc40a7929a) (w 0x18242088788815b 0x162c3b080570a12 0x2400087390a92 0x2409a804c8187)) (q (w 0xfc442580a6809b 0xa3c33d804d07a6 0x2417d80290002 0x440078012809b) (w 0x13dc210400b8016 0x20a45d888531686 0x236446b88e10c0e 0x10cc309836111c6)))) (q (q (q (w 0x24cc4a183030e8a 0x3e4a3893d128a 0x27e44fb83690ff1 0xda44b3401193e2) (w 0x319a053c96112d2 0x1ed448380a70416 0x443a288e311b2 0x1e1c3ae800b0492)) (q (w 0x39b402680090e72 0xb2c3a240a78002 0xf040e6802f08ba 0x4d42fb80a70176) (w 0xf02053c0010012 0x29c332818516ce 0x257a053c0090002 0xe441d482b10126))) (q (q (w 0x40c13a86b70442 0x2d9c3ae81850016 0xc0c05d87390f0e 0x29c51f89ef005e) (w 0x2417d80011cda 0xc440054093809a 0x87c4a140a7821e 0x1b0422b804715e2)) (q (w 0x160c6c88b2f0dba 0x1a8c0cc40479aee 0x1b2c04a86eb1286 0x24a4023800b0a46) (w 0x2ec419a890701f6 0x235c41487b5153a 0x1d1412188e311b2 0x25144998303031a))))))) (q (q (q (q (q (q (w 0xf4c02682fb127a 0x29c0498a9b030a 0x9ca023c0010012 0x10b40158ccb0722) (w 0x1ac43a2863311b2 0x27c40088139025e 0x116c00a8dc28023 0x262404e8245063e)) (q (w 0x33fc66f898b1302 0x20a43da8b39007a 0x6343a288e311b2 0xc02380110606) (w 0xa341f883d3009a 0x240498a9b030a 0x10cc3d740158002 0x250c3a287670eca))) (q (q (w 0x261a007c93d001e 0x33fc4c08989012e 0xc0c3a288e31052 0x212c124800f0022) (w 0xf4c026801509a6 0x24c54d818507e2 0x2602007c0010012 0x2ec0e6802f07f6)) (q (w 0x24ea008c0010bee 0x27bc4bf884b13f6 0xfc40c28011001e 0x404983d31536) (w 0x1d74005400f8012 0x4639c8e6d0f0e 0x56545890712d1 0x3e004800f0075)))) (q (q (q (w 0x6744c6402b8186 0x39c08386f70bce 0x3184660824301f6 0x1e2406a86c1193a) (w 0x92400584070b92 0x27e405f845d13ee 0xc500893313de 0x2ec447187b51cda)) (q (w 0x4d405d874511ae 0x40148009001e 0x39dc7a0403d8056 0x24ec22e8331158e) (w 0x82c32740478606 0x293c483895f009b 0xbec01480470656 0x1ed441488d70012))) (q (q (w 0x1e243608e3111c6 0x13400a40478002 0xbec0148e31008e 0x238c3da80010012) (w 0xac05d8745007a 0x3e8a00ac009026a 0x4343b581cb03ba 0xf61d480230cca)) (q (w 0x1740e58e59123d 0x251408686310ed6 0x98c1d4803d148e 0x2d6c1818e31009a) (w 0xbec2aa801500d2 0x3c09a802b0176 0x5600080290012 0x21c1488e5512ad))))) (q (q (q (q (w 0x20a47758f0f19ce 0x2ec000874511c6 0xf600483d30056 0x6c451480991011) (w 0x1dc40e984e30366 0x25fc48b83990ede 0x8c33283211492 0x247c02e8f1a808f)) (q (w 0x21e52389451312 0x51c0d880af008d 0x19944bf891703a6 0x17240a980870046) (w 0x10b45c887d90fde 0x209c414800b080e 0x148c29c8633104a 0x2543588ac50a22))) (q (q (w 0xc0c10b8249025e 0x197c17180690ef6 0x2a6c1f8828d007a 0x1554001801507a6) (w 0xa4004800f026a 0xec01580bb0002 0x148c01b400b8012 0x8d417d8d2318be)) (q (w 0x2c007c6c508d6 0x2408b80010012 0x562c58b1e8017 0x8e005884d0001) (w 0x28044f886a912ad 0x142c20880108057 0x18f2008c23716ce 0xa3c00280e7005e)))) (q (q (q (w 0x1a8c01580110176 0x8dc17d803f1bfe 0x82c00584830052 0x24011820f0402) (w 0x2c0008ed10002 0x4a000c0090076 0xc4a002c06700e2 0xda004c1390316)) (q (w 0x1acc01b400b92f6 0x12ec01b4013845a 0x29401b40239cda 0xdc29189ea8053) (w 0xae09c823309b2 0x5ca01ec75d19a9 0x33401b403f8d62 0x1ce43ab8b61045a))) (q (q (w 0x49427f8036808f 0x1da033c59b03a2 0x41452540698796 0x1de56a803680e3) (w 0x2502008c0111c01 0x1e4c4fa40878566 0x160c13280368127 0x160c01b40978d8a)) (q (w 0x360204ccb610142 0x317c04b409d8e6e 0x25e17d86c5046a 0x11ac26782670055) (w 0x27408e82848143 0x1b1439b8c4d17ae 0x2f1a04ec46b046a 0x150c46740a5861e)))))) (q (q (q (q (q (w 0x6dc00540a78616 0x8a057c7391a86 0xe4418c40bb8e72 0x2643668370817f) (w 0x14c01b409996e2 0x11da029c6c508d6 0x1747a240c38262 0x15240ca8060819b)) (q (w 0xc6a030c58b1c8e 0x8d46e340cf8e52 0x35b401480c481ab 0x149c01b402983e6) (w 0xa617e8d6d0052 0x4e5b0801315c5 0x154014c1f30051 0x88409c8f9e81b3))) (q (q (w 0x332c1938a81085a 0x4a06fcb911b92 0x65a009c40303f2 0x207442788af114e) (w 0x2a2421983211996 0x2e541c88bdf009e 0x23cc52683030866 0x11c11689ff1502)) (q (w 0x1ce403481bd16c2 0x1d8c2018013146e 0x2a22009c5d50b9a 0x198c5ef82a10d92) (w 0x23cc52686b3172a 0x2d84023822d1502 0x197c39c8069037a 0x4e5ce80130806)))) (q (q (q (w 0x4c027c0e914b9 0x17640274013973a 0x4e5ce801312da 0xa5c2bc82bf11e5) (w 0x15242c6899f19ee 0x3b63c98a94809f 0x198c60e40f58026 0x1284541878b0c26)) (q (w 0x116c1c586b70dde 0x22ec38780370a26 0x39b43c384bb16ea 0x28ec1e983d90a1e) (w 0x293c74f8a8b1522 0x116c60e40f7851a 0x22fc42d838b0a26 0x1e2c3098603199e))) (q (q (w 0x293c5488a3b1506 0xddc31941038606 0x43e17886b1025e 0x2ac41e98bbd01ed) (w 0x43c54186630206 0x293c17f83910726 0x297c74f8a8b03d6 0x83207bc2f1051a)) (q (w 0x52402d80cd0f56 0x2aac3ec883b1b7e 0x205c40f8b9101fe 0xa3407b8aa31c1a) (w 0x141c73e89910626 0x7ac0fc81c50606 0x2a2c5488a3b0e66 0x17542e68a4f1d3e))))) (q (q (q (q (w 0x10bc17f865314be 0x30641788076819b 0x33dc73e89910626 0x1d3c0fc8703038a) (w 0x71c2cc82ff0e66 0x1e4c21780cd033e 0x9da009c01301ea 0x11a03bc7330e6a)) (q (w 0x391c037404780d2 0x2e2ca815b0016 0x4c0cf806f94a6 0x261473e8240819b) (w 0x37407d8d7881eb 0x9ec02a806d028a 0x1ccc52180bd0322 0x1f644a08e9f14e2))) (q (q (w 0x253a036ce73103e 0x18c130806d00f2 0xbfc74f81f30112 0xae2031c9f505e2) (w 0x290c07d859915aa 0x24740f682510ed6 0x39cc40f87d900c6 0x3e3417881f913ea)) (q (w 0xbfc4a0839f0626 0x2e744a0849101ea 0x2c1258013019a 0x1b65ce849080c7) (w 0x362470a813b189d 0x1bc39985490b1e 0x25942f2806c80df 0x18c009806f0016)))) (q (q (q (w 0x64c0ae40638496 0x2972037c9930b5a 0x4c53b807980c2 0x222c49240cd80c6) (w 0x252c081c25101ef 0x8742bd80368227 0x47e01e811d83ee 0x486009806314ee)) (q (w 0x88421681391efd 0xda43288ccb1502 0x1a42448a95073e 0x6545448e7d13fe) (w 0x24940be82510faa 0x252c723888b149a 0x334090898f05aa 0x336031801314ee))) (q (q (w 0x334090c2051259 0x336009806314ee 0x2bc54a85e500f1 0x4c53b80cd12da) (w 0x23fc3cb407980c6 0x16c4a4898f01fa 0x4441288149124a 0x179454a80df0faa)) (q (w 0x162c2c98a5d149a 0xb841ce8a3700f2 0x29dc066896d1296 0x15a203cc0630026) (w 0x11ac03e40af85de 0x2ad4299852d006e 0x1e403ec5970c0a 0x4e009806314ee)))))))) (q (q (q (q (q (q (q (w 0x282450685d71431 0x4c5ce814b033e 0x2aac1158b6c80c7 0x38343ea87d31722) (w 0x75c181810500e2 0x1d8c546811713fe 0x33cc4c78a170bb2 0x285c53b80e914ba)) (q (w 0x1e6031894b0026 0x6a428280890a75 0x4bc04a86e70562 0x4e417d83bf0d62) (w 0x2dd2066c04f16ce 0x1dac558839907c2 0x1246c840df820a 0x2f4519860d11e6))) (q (q (w 0x1740be820705e6 0x144c22d874700aa 0x27fc08280df09e2 0x2a3414683bf022e) (w 0x2a2452682fb146e 0x96c4c781d7012e 0x37c1d3876a8093 0x1245b340bd820a)) (q (w 0x198c4a585cf0bb6 0x13c52680cd1502 0x175c52e85df12da 0x2a2453b8079152a) (w 0x18c0098a17012e 0x740b889fe8093 0x2bc1c18da4803b 0x18e2a48e130ad2)))) (q (q (q (w 0x59c2e580d30549 0x18c37e86ff1922 0x181455a852d11e6 0x29742a4858b002a) (w 0x7454a896d0bca 0x560098a170092 0x10cc331836918d1 0xf4c0e98e5680c7)) (q (w 0x13449289ff131e 0xa04445811704b6 0x252c2418b67002a 0x4c50b82fb0092) (w 0x2c0248e47149a 0x4c570400b8092 0xbdc619400b8016 0xf841ef83a51556))) (q (q (w 0x2ac470687d30236 0x4147578a8114ba 0x103c4c7886d176e 0x2c39c8cf30eae) (w 0x25b40f08a37151a 0xcc0be40138606 0x23cc0e186b703fa 0x93418984bb02a6)) (q (w 0x263c0a4818307e2 0x41439c87d90f66 0x674706881f01f6 0x2c0098a950752) (w 0xc0c4b681e105f6 0x252c53b8a890232 0x3b4c5584013812e 0x33cc4c7810503ae))))) (q (q (q (q (w 0x5608c894b14ee 0x58a019c25b0025 0x6bc300404980ea 0x29340be85170172) (w 0x3aa026c92503ae 0x15452e8cc9003e 0x13411b827b009e 0x884121824705ba)) (q (w 0x1f341918d411022 0x1f1444d8a331012 0xf845c88b391556 0x1f4c3eb87db07a6) (w 0xe441cc83a70faa 0x2c3b581431562 0xbec2018a37151a 0x2a2408281d70606))) (q (q (w 0x252c019898f012e 0x5454a801314ee 0x17cc4c740138232 0x1e4c0748a94802b) (w 0x61a026ca170067 0x13e40f87b30162 0x644918a95020a 0x2c0268a5d0f26)) (q (w 0x25b450b839d03d6 0x70445c40199296 0x1acc29880d5018a 0x2d8427f821511e6) (w 0x3ec02a82fd1a42 0x6fc0a18149124a 0x1e4c30e8a950faa 0x27fc0268a5d0b6e)))) (q (q (q (w 0x2c4b6839d0032 0x252c0098a1703d6 0x37ba00cca4d14ee 0x2e54540808310f2) (w 0x8b44798a5d037a 0x1e4c54a8b6101d2 0x7ac51b800b065e 0x1365268a77142e)) (q (w 0x27fc3c980691529 0x29dc4a58019009a 0x13a00cc013142e 0x50c1ce892300e2) (w 0x23a026ca1703d6 0xa3416c87e71036 0x6ac244840d0306 0x52401a839d034e))) (q (q (w 0x32c5aa8186809f 0x13c30085150166 0x34844c78ce90f72 0xd400b804d13fe) (w 0x20ec3ea81430292 0x3a452e82e90c3a 0x2c1ce8793152a 0x285c0f58a37151a)) (q (w 0x11c54a40178906 0x6400b896d0f26 0x4c50b8a771296 0x24940be8f168027) (w 0xf4c0848aae802f 0x10cc21a8d4906aa 0x156c2b083910a86 0x1f545c88b390c3a)))))) (q (q (q (q (q (w 0x244c01b40198606 0x3ca01ac59315ae 0x414044814500aa 0xcda00bc98f002e) (w 0xa3452e8def07ce 0x23f46ad80611132 0x207c43b879d0e72 0x17dc00583a9033a)) (q (w 0x4c50b801d152a 0x5c6ad40478606 0x297439c825b0032 0x11c4b6820b02ba) (w 0x285c4a58a370016 0x285c08c8a4d0026 0x460098a170022 0x5e009806b0085))) (q (q (w 0x263a00cc0610025 0x122418989ff1cfa 0x5c1a78019021e 0x44201894b0272) (w 0x13843318d24802f 0x143410887c31512 0xbf44ff83070442 0x248c56d8327030e)) (q (w 0x1540be805b00ba 0x33243da87eb114e 0x37bc219887910ea 0xe744a58a4d146e) (w 0x11c00c8a5c808f 0x25b417080171502 0x10a00bc0110016 0x1f54081404780de)))) (q (q (q (w 0x6452e861d009b 0x2c0238a95073e 0x29344a580110026 0x331c0894047802e) (w 0x2c0378a5d0866 0x132027c0110026 0xe7c00c8a5d1b92 0x11c540804f152a)) (q (w 0x252c0088013002e 0x460098e47149a 0x117c670401395c2 0x2dc43568633025e) (w 0x4e42b0842d0806 0x207c43b8def1502 0x29740058a4d1246 0x3b44b680130066))) (q (q (w 0x1f453b40178026 0x441fb8011002e 0x1e9403f82de802f 0xa4c3e788051026) (w 0x55c0aa8247081a 0x36fc1ce81a507b6 0x110c51c40198606 0x161c033812b0a56)) (q (w 0x1ec11b87390b36 0x60c00c81868067 0x2e4455587b31076 0x2c4918817103e) (w 0x7941ce8a8d146e 0xcc4c783f712da 0x4c5448011002e 0x35bc0d6401994ee))))) (q (q (q (q (w 0xd4c7888eb10e2a 0x166c00c867308de 0x5c7238011002e 0x20ac33b88f2802f) (w 0x3b439c8b6119ae 0x660f881251816 0x8b447982ed1729 0x1ce454a8b6100d2)) (q (w 0x6400840338f26 0x100c00b8033002e 0x42009ca770026 0x4600980170242) (w 0x2e44219854306a9 0x4143ea8e1b1866 0x1ccc342401380e2 0x666f78a52802f))) (q (q (w 0xe740ef861d11e9 0x1a8c05f89588067 0x52c5ce8a18808f 0x386c00f8012809b) (w 0x75c082850709da 0xe4411386328027 0x7e08786b1025e 0x2442009c3030025)) (q (w 0x241c5518199008e 0x213c3da88a71a6e 0xda443c88750442 0x2fb43318def01de) (w 0xc4c178801f141e 0x280c503801312f2 0x24d4508831d1412 0x194c74f804d0296)))) (q (q (q (w 0xcb46d9401385fe 0xbfc009814b0b8e 0x4474f800b0ae2 0x11e0498a008027) (w 0x2a2a027c793149d 0x7c4d340618f26 0x1e4c73e899080cf 0x11c033831300d3)) (q (w 0x67c2fb81f9173a 0x1ed40af406785fe 0x386c43c80ff1052 0x2a443c58def0c06) (w 0xc0c28387931506 0xc02389a703d6 0x1840fc804f0bee 0x67c74f8067173a))) (q (q (w 0x13e00580110026 0x39f400f83131309 0x294c33e81f913ea 0x90200fc19f04fa) (w 0x6443c87b51ce6 0x12442118a6f1486 0x7c0cf82ff173a 0x44009800b009e)) (q (w 0x665ce85768017 0x644a082ff0845 0x2e00880130016 0xb4c06e82f10091) (w 0x161c6d780770256 0x1a243998e9f0626 0x166474687030dfe 0x25e4232831c8027))))))) (q (q (q (q (q (q (w 0x280c5088a09141e 0x3a7c2b8801b0192 0x211c3298483079a 0x2c00986890b32) (w 0x7e402340198022 0x1bcc2fb801900d2 0x66008800b0026 0xf3400c80f51419)) (q (w 0x2c72380130906 0x15dc49a40138022 0xf3472380131282 0x4400584830de6) (w 0x502005c0110496 0x46492817d03ba 0x2c009ca7f14d5 0x6e08b8a168033))) (q (q (w 0x1be479b401f93fe 0x15ac70680478fa6 0x29ac083839f0806 0x2c01640498016) (w 0x12d44328aa2809f 0x5143ea87d31722 0x44023863080c3 0x2c5268a6b02fa)) (q (w 0x11e4a48a768023 0xea400887fb03c2 0x464a5800b14d6 0x444b684611a09) (w 0x13c54a811905f6 0x36a008ca171512 0x97c6ea8d05046a 0x252c4ff804512da)))) (q (q (q (w 0x2c5358031152a 0x19c11a873080cf 0x29da033c011142e 0x285c0088067001e) (w 0x29ac50b894b03d2 0x11453f40118016 0x19e0058a6b13fe 0x25b40fa83f10041)) (q (w 0x8dc4a5802500ce 0x8650b82fb0022 0x2972033c3bd0735 0x252c4ff80670042) (w 0x321a010c00b14d6 0x2c0c034c00b1dfe 0x440d0802114ee 0x41c0a140118036))) (q (q (w 0x444c7894b03ae 0x220c3ed800b14d6 0x17b44a58a890266 0x2c5358011131e) (w 0xb9c08088208037 0x17b40eb81071562 0x42c12f8a810c06 0x75c51b89ff0606)) (q (w 0x444c785ed1296 0x2c535863b149a 0x285c08b801b142e 0x370c35289e28037) (w 0x91419d8463017a 0x27c3c08c790d36 0x2aac55380d70956 0x41c3ea87d3153a))))) (q (q (q (q (w 0x184c18185ed03ae 0x9454080190286 0x2a3451b806714ba 0x263c4a581d7020e) (w 0x29ac544801b0022 0x23ca010c01f0016 0x8dc07c855f08d6 0x8450b82fb0036)) (q (w 0x222c0be80608037 0x25b41058a4d08ba 0x2c53581070c6e 0x7454a8011131e) (w 0x6c53b8a171296 0x285c17d8a890232 0x285c00d8a77001e 0x285c1058068801f))) (q (q (w 0x18dc4b6801b14ee 0x29ac008898f020e 0x7454a894b0016 0x3c50b801b14ee) (w 0x13c076400f803e 0x1e4c0094011801e 0x4e005800f14ee 0x2a0200dc79314fd)) (q (w 0x14b436080950e1a 0xff454480230f12 0x2ec404e84890e76 0x27fc0098a4d0fa6) (w 0x2c1708a6b0ff6 0x3c00c839f1296 0xff40468022803b 0xbf406384890e76)))) (q (q (q (w 0x249402a81ff0a72 0x293400e81bf0292 0x25b43fd89ff0026 0x252c00582e114d6) (w 0x760078019073e 0x399c11a817f1af9 0x12454486c50e6e 0x1fec4ff801d131e)) (q (w 0x2c5268a6b05c2 0x3c00c839f1296 0x29ac3fd89fe803b 0x641cf894b0016) (w 0x15ec011401f801e 0x7c010c73b07fa 0x16c200fc013003a 0x7c0f389250a72))) (q (q (w 0x74009800f1296 0x18cc2888c44803f 0x4e404a86b1025e 0x28dc22e84f51502) (w 0x11ac1428e5a8093 0x2a2411a817f0d8a 0x27fc24482f10092 0x1f5c555885107ae)) (q (w 0x41c5268e890fa6 0x2c535800f1296 0x222c0be40498032 0x7c4c782d50092) (w 0x3c009894b003a 0x7676888368027 0x32a44ff810d0f31 0x7453b85ed131e)))))) (q (q (q (q (q (w 0x3c4a5800b14d6 0x297200fc96d0026 0x1f5459c82551da2 0x4c0058a6b0292) (w 0xcfc3c340499296 0xaa4479827b0eba 0x2546ff8ad5132e 0x1cec299823705e2)) (q (w 0x12402a80618912 0x2c53587fb13fe 0x252c007839d0026 0x2a543c98a770093) (w 0x3c4b682e1003e 0x17b430f898e803f 0xe6c3f4801d14ee 0x1e4c00eca6b152a))) (q (q (w 0x3c0058013003e 0x23cc04589a480d3 0xbc44cb8ad500ea 0x14cc11b8061012a) (w 0x29ac3fd89ff0912 0x741cf87631296 0x3c0058013003e 0x76a030c06914ee)) (q (w 0xb5401089ff0812 0x2c00e839f14d6 0x7c0348a77001e 0x76030894b0026) (w 0x3c170804912d9 0x7e027801114ee 0x8ea010c5330b61 0x29ac010898f05aa)))) (q (q (q (w 0x74009894b0016 0x3c00c839f003e 0x29da007c01114ee 0x16fc0ac40119da2) (w 0x1eac2a387c902f6 0x4e13f88090fc2 0x6c00ccae1001d 0x29da00ec00b14d6)) (q (w 0x7e007801d175e 0x263c0188c251529 0x29ac4ff8019003e 0x17ec319401f8016) (w 0x87c09786b104c2 0x2e641bc40218272 0x2a04024c39b1ce6 0x2ea4605828b0042))) (q (q (w 0x3c2bd8f8d013a 0x29dc1cf8cbd131e 0x2934401896d003a 0xe6c4ff83030032) (w 0x2c535801f14ba 0x12027c00f029a 0x200c4b6804f00be 0x32f44c7800f0606)) (q (w 0x27fc00c839b073e 0x2c535801f14ba 0x200c4c7896d1d3a 0x29741cd839f197a) (w 0x7453b8a6b003e 0x27fc00c83030016 0x29dc0078ee7000b 0x8145b4404f803a))))) (q (q (q (q (w 0x7c52e833912da 0x16ac027898f07b6 0x29ac4ff8019000a 0x7453b800f0016) (w 0x6626c803e800b 0x1600783450009 0x11408685c11431 0x140058bee801f)) (q (w 0x24fa00ec00b1416 0x1b4002401f8dc2 0x92c002403f8bee 0x13e0a58004808b) (w 0x1202fcb9d14d9 0x1f64072404d809a 0x39cc73e881f1306 0x2c02f801d0c52))) (q (q (w 0x140058203000a 0x1847138a4080c3 0x1402f801d0c52 0xa7c545401d8016) (w 0x17e0028e9f0016 0x1860028b9d1401 0x2442034c10d1561 0x1f645a2814501b2)) (q (w 0x284c0d085e70ade 0x75c44b406b821a 0x256403589790bda 0x28444f4845d001e) (w 0x7e42fc804f141a 0x1d8c002801d1d3e 0xffc504400f809a 0x1400783cd140e)))) (q (q (q (w 0x13c7608a08801f 0x3e00282ff001e 0x7450680670639 0x136002800f009e) (w 0xe641d382450025 0x30b45fd887d086a 0x32b46b3874b0c8a 0x454086839b08ba)) (q (w 0x2204136853f0606 0x1474f8a111406 0x27a418188031426 0xd52009c01d0736) (w 0x207c21a81a30f92 0x1d2c616887d104e 0x11746b382190f8e 0x14fc1818115021a))) (q (q (w 0x744f480130cf2 0x1474f8a111406 0x134007804f1426 0xda007c00503f2) (w 0xa34548875d10c6 0x32c46fb87870d96 0xf642f485eb0f12 0x1a433683d307aa)) (q (w 0x434002800303d6 0x17c22e806d003a 0x1cbc002800f003a 0x8fc6d94013800a) (w 0x13600282ff0e3e 0x4c0268b9d14bd 0x2adc0144013800a 0xa640f687d90bce))))))))) (q (q (q (q (q (q (q (w 0x39cc3fd881f0536 0x741cf810d027e 0x269c5294029801e 0x3c00987630052) (w 0x1cbc38f80a28027 0x1e4c00980608053 0x4e007801313ea 0x1ab402188731639)) (q (w 0x1417f800b00a2 0xbfc76040438906 0x1fea027c005009b 0x222c48c4051873e) (w 0x17044b0805103ce 0x10c248804f14ae 0x17dc0028e9f001e 0x10e00e810d0026))) (q (q (w 0x7201fc03f0025 0xfc007839f0ff6 0x28fc2d485330bba 0x4c0028043009e) (w 0xfc02789f0807f 0x4e00281f90026 0x27d40ed84090ff5 0x3c1cd839f0f26)) (q (w 0x198c4fb403f803a 0x1bdc437810f0d3e 0x200c12a834f0066 0x155420181790bca) (w 0x120c001839b0102 0x27dc11080188067 0x2a40318651000e 0x243c0b0851100ba)))) (q (q (q (w 0x252408e821d0c16 0x255c0fb84830aaa 0x3e3465b82f10066 0x3ec073839b073e) (w 0xbfc005845d1c82 0x1cbc4fc803f0a7e 0x3c0098e9f0cba 0x1e4c1b28005003a)) (q (w 0x1432e803f0736 0x1e00e800f0026 0x1c0ef81e705d5 0x3c00e803f0cba) (w 0x1e00281f90026 0x92c2bb80290009 0x3e003800516a6 0x3c009c24b1279))) (q (q (w 0x21a007c005000e 0x2c003800f009a 0x1c0028013000a 0x4e0038b52801f) (w 0x1c00f839b0f26 0x18ca00ec00f0016 0x1ac40108019004e 0x3e3465b82f1025e)) (q (w 0x24a4495872f0af6 0x15541978b49197a 0x92c17f84830a7e 0x1474f801d010e) (w 0x3c1cd8013073e 0x2f240058007003e 0x7600280070496 0x744a180490025))))) (q (q (q (q (w 0x14005824b003e 0x92c5e4800f000e 0x21a009c005000e 0x4c1e689350f26) (w 0x1c00f800f0736 0x24aa00ec0050016 0x2d2449480b5197a 0x14fc00e81f91266)) (q (w 0xf3449a839f1276 0x3c1cd80050026 0x1140058007003e 0x24473340058002) (w 0x12a003c0530a46 0x14052400b800a 0x9a445b828b001f 0x185c03987b7001a))) (q (q (w 0x4e00282c70e7a 0x53a00ec0050075 0x163c00b401f800a 0x26200bc001152a) (w 0x3c40674029800a 0xb401480168067 0x86a00bc001152a 0x5e00b8029800a)) (q (w 0x2c016c0011295 0xce0028032807f 0x285a00bc793002d 0x29dc00b803b8076) (w 0x2aa00bc0050002 0x1d8451c89e1067a 0x4c05d873904e2 0x9411981390352)))) (q (q (q (w 0x5c2c580330a92 0x4e002800114d6 0xa2a019c01d142d 0x1c242e4816b0972) (w 0x8c7c6840711e6 0xf4c1ed898f1cda 0x72c0a14023800a 0x1f4c47489251cb2)) (q (w 0x434526845d096a 0x8c01f80250026 0x5c09c82330352 0x2a22009c0050002) (w 0x409c8013000e 0x14000803b002e 0x1c0a789fe800f 0x1410d80050002))) (q (q (w 0x2a5404c8a6a800f 0x7450b87930736 0x4002800714ba 0x5e36587828027) (w 0x4e002821b0025 0x8e00280071789 0x8c012c00114b9 0x140714023800e)) (q (w 0xfe00280f08077 0xd8a021c005058d 0x141b94045800a 0x12e00283ce8093) (w 0x30ba026c0050765 0x14039404f800a 0x14e00282c480a3 0xaa02fc0050465)))))) (q (q (q (q (q (w 0x14004402b800a 0x10600280408013 0x29da002c0050141 0x3a1401640618002) (w 0x4e400989410086 0xa44a5402d8016 0x2504016893f005e 0x8e01180130016)) (q (w 0x4c000802914ed 0x1c0de8a5e805b 0x6f40008a94805f 0x6c2031c02d04fa) (w 0x1d742e5809b02a6 0xb6c0158c070a9e 0xc243b8840d05ae 0x1fb4555883f1b72))) (q (q (w 0x361c3e987d9048a 0x47c4c781050b5e 0x222c0be892503ce 0x391c0038a5d151a) (w 0x12c087402b84fa 0x1ce409c80070626 0xf6c0158cec8097 0x391c025898f05aa)) (q (w 0x9f40038a5d027e 0x6ec1e98d6a8057 0x1ef470080350176 0x1ce413e800714ba) (w 0x13640138020806b 0x247c682f10032 0x4e402f80070626 0xb842f28035002a)))) (q (q (q (w 0x452e802b12da 0x4fc00180070c76 0x17c016827d0046 0x3c05b400980c6) (w 0x3417c828b0d5e 0x185c02887b70e7a 0x402f80431512 0x26016827d0012)) (q (w 0x4fc4c782d51b0d 0x8c4040802e801b 0x30ca007c007051e 0x13200ac245180e) (w 0x1d9c67640199f1a 0xb6c160402187b6 0x20fc4458b75081a 0x1f642f087710ea6))) (q (q (w 0x2ae461986410fa6 0x150429f810d185a 0x17c465c824501c2 0xf6c76288850bde) (w 0x150400c898f05aa 0x1407080951512 0x29745468a6b021a 0x1c30d85330052)) (q (w 0x3da007c00f027e 0x359c44187db11d2 0x140708a890a82 0x29ac526810d0a7e) (w 0x1c007802914ba 0x8c00180090002 0x40194005805a 0xb413e80050013))))) (q (q (q (q (w 0x1c0148164801f 0xb4002800f003a 0x9f400089fe800b 0x3e002801313ea) (w 0x3c0e6802913fd 0x160098005000e 0x52003c00b1295 0x43429f839b13fa)) (q (w 0x1600f80048017 0x3e01d803f0071 0x4e02080c30071 0x332200ac0011501) (w 0x25b452e85e50866 0x1e0148006803b 0x1a00ac0050029 0x1bec42240078002))) (q (q (w 0x1d5c0228a6b19c2 0x2a540188001152a 0x9e3c980238002 0x29ac0138e4700c1) (w 0x1424029402b8002 0x9c400787390ec2 0x162c02b858b0a92 0x184015863b0a92)) (q (w 0x3e0008a6b004e 0x1f5454e80ad01a1 0x3dc082843311d2 0x1c01189ff002a) (w 0x3c012802b149a 0xb601380610002 0x1b2c00b80c10025 0xf42bd8019006e)))) (q (q (q (w 0x1ce4016898f0092 0x4535802700c2 0x13c0da87f48027 0x2142f2805b1c36) (w 0x4c4b682e1003a 0x198c00780250866 0x2a344ff802b149a 0xc003813f0002)) (q (w 0x3e00a80230c26 0x401187930021 0x287c58c80588023 0xf6c0d08a8d001a) (w 0x18fc11280648027 0x20ec25a80a7153a 0x184c16d840d1072 0xc2455e8914802f))) (q (q (w 0x4c00b80198016 0x17443b385e10eda 0x14fc08686130ee2 0x4e54683db03aa) (w 0x15422b8b390699 0x32e40068a1f104a 0x361ed81a10a7e 0x2e1ca83a10015)) (q (w 0xb6c3ba88f10819 0x8400580190d4e 0x14fc3098013001a 0x29dc29983db03aa) (w 0x440128237004e 0x8c54689ff000e 0x3c0008003002a 0x3cc26f8dfe8017))))))) (q (q (q (w 0x2c49289a105fa 0x3844b68763046e 0x27fc0078011004a 0x9c53b80070046) (w 0x263a002c0050002 0x9c53b8005138e 0x4401280e112da 0x27fc003813f0ae2)) (q (w 0xf0a002c00f0002 0x3c003845d021a 0x44ff8005149a 0x79c02e84f48017) (w 0x249400d8046801b 0x2934005898f001a 0x27fc003810d000a 0x54011800f0002))) (w 0x2a22001c01f0006 0xa40008003032a 0x290012 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h20 h44 h58 h59 h64 h81 h92 h110 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,Z4063,Z813,Z813⟩,Z1600,(R Z2457 u44 44)⟩,⟨⟨Z262,Z3722,Z262,Z262⟩,⟨(R u85 Z1060 85),Z4145,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1817,(R u120 Z2686 120)⟩,⟨⟨Z516,Z3892,Z516,Z516⟩,Z1235,(R u37 Z1973 37),(R u121 Z2932 121)⟩,⟨⟨(R Z692 u10 10),Z3970,(R Z692 u10 10),(R Z692 u10 10)⟩,(R u85 Z1475 85),(R Z2218 u111 111),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4082,Z883,Z883⟩,(R u37 (R u1 Z1677 1) 37),Z2560⟩,⟨⟨Z333,Z3774,Z333,Z333⟩,(R u85 Z1104 85),Z1862,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z542,Z3912,Z542,Z542⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u120 Z2043 120),(R u121 Z2976 121)⟩,⟨⟨Z724,Z3997,Z724,Z724⟩,Z1515,Z2262,Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z934 u81 81),Z4104,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1750,Z2610⟩,⟨⟨Z402,Z3817,Z402,Z402⟩,(R u21 Z1144 21),(R u101 Z1890 101),Z2806⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3931,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u92 Z1373 92),(R u57 Z2070 57),(R u121 Z3041 121)⟩,⟨⟨(R Z772 u111 111),(R Z4026 u20 20),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1541,(R u37 Z2287 37),Z3372⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3670,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z988 u81 81),Z4124,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1775,Z2649⟩,⟨⟨Z492,Z3863,Z492,Z492⟩,Z1213,(R u37 Z1915 37),(R u120 Z2897 120)⟩,⟨⟨Z648,Z3950,Z648,Z648⟩,(R u92 Z1433 92),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z790,Z4044,Z790,Z790⟩,Z1570,Z2346,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z818,Z4068,Z818,Z818⟩,(R u64 Z1616 64),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,⟨⟨Z287,Z3746,Z287,Z287⟩,⟨(R u85 Z1068 85),Z4151,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1828,(R u120 Z2690 120)⟩,⟨⟨Z520,Z3898,Z520,Z520⟩,(R u57 Z1248 57),(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨Z698,Z3974,Z698,Z698⟩,(R u85 Z1487 85),(R Z2222 u111 111),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z904 u20 20),Z4086,(R Z904 u20 20),(R Z904 u20 20)⟩,(R u101 (R u65 Z1703 65) 101),Z2573⟩,⟨⟨(R Z349 u69 69),Z3782,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),Z1868,(R Z2776 u56 56)⟩,⟨⟨Z548,Z3918,Z548,Z548⟩,(R u92 Z1325 92),Z2048,(R u121 Z2980 121)⟩,⟨⟨Z736,Z4006,Z736,Z736⟩,Z1519,Z2266,Z3323⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z957 u20 20),Z4108,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1754,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z417 1),Z3823,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1166 85),(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z3935,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R u92 Z1421 92),(R u121 Z2093 121),(R u92 Z3093 92)⟩,⟨⟨(R Z776 u111 111),(R Z4031 u20 20),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1545,(R u101 Z2322 101),Z3401⟩⟩,⟨⟨⟨Z176,Z3690,Z176,Z176⟩,⟨Z1022,Z4128,Z1022,Z1022⟩,Z1796,(R (R Z2672 u20 20) u56 56)⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,(R u120 Z1217 120),(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨⟨Z657,Z3954,Z657,Z657⟩,(R u92 Z1437 92),(R Z2166 u110 110),(R u64 Z3162 64)⟩,⟨⟨Z795,Z4050,Z795,Z795⟩,Z1585,Z2383,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z823,Z4072,Z823,Z823⟩,(R u92 Z1638 92),Z2488⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,⟨(R u21 Z1078 21),Z4158,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R Z1842 u44 44),Z2697⟩,⟨⟨Z525,Z3903,Z525,Z525⟩,(R u121 Z1271 121),Z2011,(R u121 Z2940 121)⟩,⟨⟨Z705,Z3979,Z705,Z705⟩,Z1500,Z2253,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4090,Z922,Z922⟩,Z1724,Z2589⟩,⟨⟨Z365,Z3787,Z365,Z365⟩,Z1128,(R u37 Z1874 37),(R u120 Z2792 120)⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,Z1358,(R u120 Z2053 120),(R u121 Z3027 121)⟩,⟨⟨Z745,(R Z4018 u20 20),Z745,Z745⟩,Z1530,Z2271,Z3331⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,Z4114,Z969,Z969⟩,Z1760,Z2630⟩,⟨⟨(R u65 Z440 65),Z3835,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1170 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2849 127)⟩,⟨⟨(R u92 Z607 92),Z3941,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 Z1425 92),(R u121 Z2106 121),Z3105⟩,⟨⟨Z781,Z4036,Z781,Z781⟩,Z1552,Z2335,Z3427⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,⟨Z1027,Z4134,Z1027,Z1027⟩,Z1800,(R u120 Z2678 120)⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,(R u120 Z1221 120),Z1958,(R u57 Z2924 57)⟩,⟨⟨(R Z666 u69 69),Z3961,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 Z1441 92),Z2170,(R u64 Z3174 64)⟩,⟨⟨Z804,Z4054,Z804,Z804⟩,(R u127 Z1589 127),Z2400,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4077,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1656 u128 128),(R Z2537 u81 81)⟩,⟨⟨Z308,Z3763,Z308,Z308⟩,(R u21 Z1083 21),Z1846,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z532,Z3907,Z532,Z532⟩,(R Z1282 u81 81),(R Z2032 u56 56),(R u121 Z2945 121)⟩,⟨⟨(R Z720 u110 110),Z3987,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1507,Z2257,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z4098,Z927,Z927⟩,Z1729,Z2593⟩,⟨⟨Z378,Z3794,Z378,Z378⟩,(R u21 Z1140 21),(R u37 Z1882 37),Z2796⟩,⟨⟨Z560,Z3927,Z560,Z560⟩,(R (R Z1366 u28 28) u59 59),(R u120 Z2057 120),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z753,(R Z4022 u20 20),Z753,Z753⟩,Z1537,Z2276,Z3351⟩⟩,⟨⟨⟨Z152,Z3663,Z152,Z152⟩,⟨Z981,Z4118,Z981,Z981⟩,Z1770,Z2644⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,Z1190,(R u37 Z1910 37),(R u120 Z2888 120)⟩,⟨⟨(R Z642 u5 5),Z3946,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1429 92),(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z786,Z4040,Z786,Z786⟩,Z1558,Z2342,Z3437⟩⟩,⟨⟨⟨Z186,Z3715,Z186,Z186⟩,⟨(R u92 Z1033 92),Z4139,(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1811,Z2682⟩,⟨⟨Z511,Z3881,Z511,Z511⟩,Z1225,(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨⟨Z671,Z3966,Z671,Z671⟩,(R u21 Z1449 21),(R (R Z2194 u44 44) u59 59),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z809,Z4058,Z809,Z809⟩,Z1596,(R u64 Z2438 64),Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z815,Z4065,Z815,Z815⟩,Z1606,Z2479⟩,⟨⟨(R Z270 u5 5),Z3724,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1062 85),Z4146,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1818,Z2687⟩,⟨⟨Z517,Z3895,Z517,Z517⟩,(R u57 Z1239 57),(R u101 Z1985 101),(R u121 Z2933 121)⟩,⟨⟨(R Z694 u10 10),Z3971,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u85 Z1481 85),(R Z2219 u111 111),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z4083,Z901,Z901⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58)⟩,⟨⟨Z334,Z3775,Z334,Z334⟩,(R u85 Z1106 85),Z1865,Z2753⟩,⟨⟨Z543,Z3913,Z543,Z543⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u120 Z2045 120),(R u121 Z2977 121)⟩,⟨⟨Z725,Z3999,Z725,Z725⟩,Z1516,Z2263,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z4105,Z936,Z936⟩,Z1751,(R Z2615 u59 59)⟩,⟨⟨Z403,Z3818,Z403,Z403⟩,Z1154,(R u101 Z1891 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z3932,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,(R u92 Z1375 92),(R u57 Z2074 57),Z3052⟩,⟨⟨(R Z773 u111 111),(R Z4027 u20 20),(R Z773 u111 111),(R Z773 u111 111)⟩,Z1542,(R u37 Z2291 37),Z3375⟩⟩,⟨⟨⟨Z173,Z3675,Z173,Z173⟩,⟨Z1016,Z4125,Z1016,Z1016⟩,Z1782,Z2650⟩,⟨⟨Z495,Z3864,Z495,Z495⟩,Z1214,Z1931,(R u120 Z2901 120)⟩,⟨⟨Z651,Z3951,Z651,Z651⟩,(R u92 Z1434 92),Z2147,Z3158⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,(R Z1577 u63 63),Z2347,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z819,Z4069,Z819,Z819⟩,Z1620,(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,⟨⟨Z288,Z3749,Z288,Z288⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z4152,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,Z1834,(R u120 Z2691 120)⟩,⟨⟨Z521,(R Z3900 u20 20),Z521,Z521⟩,(R u57 Z1251 57),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨Z700,Z3975,Z700,Z700⟩,(R u85 Z1490 85),Z2250,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3598,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u20 20),Z4087,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u101 (R u65 Z1704 65) 101),Z2579⟩,⟨⟨(R Z352 u69 69),Z3783,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1110 85),Z1869,(R Z2777 u56 56)⟩,⟨⟨Z551,Z3919,Z551,Z551⟩,(R u92 Z1326 92),(R u120 Z2049 120),(R u121 Z2981 121)⟩,⟨⟨Z737,Z4011,Z737,Z737⟩,Z1524,Z2267,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u20 20),Z4109,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1755,(R Z2620 u59 59)⟩,⟨⟨(R Z429 u10 10),Z3825,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u85 Z1167 85),(R u101 Z1896 101),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u92 Z597 92),Z3937,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1422 92),(R u121 Z2096 121),(R u92 Z3094 92)⟩,⟨⟨Z777,(R Z4032 u20 20),Z777,Z777⟩,Z1546,(R (R Z2325 u110 110) u111 111),Z3403⟩⟩,⟨⟨⟨Z177,Z3692,Z177,Z177⟩,⟨(R u92 Z1023 92),Z4130,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1797,(R u120 Z2674 120)⟩,⟨⟨Z502,Z3870,Z502,Z502⟩,(R u120 Z1218 120),(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z660,Z3955,Z660,Z660⟩,(R u92 Z1438 92),Z2167,Z3168⟩,⟨⟨Z796,Z4051,Z796,Z796⟩,(R u127 Z1586 127),Z2387,Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3546,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z824,Z4073,Z824,Z824⟩,(R u92 Z1643 92),(R u57 Z2490 57)⟩,⟨⟨Z293,Z3757,Z293,Z293⟩,⟨(R u21 Z1079 21),Z4159,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R Z1843 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z528,Z3904,Z528,Z528⟩,(R u121 Z1274 121),Z2016,(R u121 Z2941 121)⟩,⟨⟨Z709,(R Z3981 u20 20),Z709,Z709⟩,Z1501,Z2254,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z88,Z3610,Z88,Z88⟩,⟨Z924,Z4091,Z924,Z924⟩,Z1726,Z2590⟩,⟨⟨Z366,Z3789,Z366,Z366⟩,Z1129,(R u37 Z1875 37),(R u120 Z2793 120)⟩,⟨⟨Z557,Z3924,Z557,Z557⟩,(R (R Z1363 u28 28) u59 59),(R u120 Z2054 120),(R u121 Z3028 121)⟩,⟨⟨Z747,(R Z4019 u20 20),Z747,Z747⟩,Z1532,Z2272,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,Z4115,Z971,Z971⟩,Z1761,Z2639⟩,⟨⟨(R u65 Z443 65),Z3841,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1171 85),Z1905,(R u127 Z2850 127)⟩,⟨⟨Z618,(R Z3943 u20 20),Z618,Z618⟩,(R u92 Z1426 92),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨⟨Z782,Z4037,Z782,Z782⟩,Z1553,Z2336,Z3432⟩⟩,⟨⟨⟨Z182,Z3710,Z182,Z182⟩,⟨(R u92 Z1029 92),Z4135,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1801,(R u120 Z2679 120)⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,Z1222,(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨⟨(R Z668 u69 69),(R Z3963 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1443 92),Z2188,Z3178⟩,⟨⟨Z805,Z4055,Z805,Z805⟩,Z1591,(R Z2406 u63 63),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4079,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1659,Z2541⟩,⟨⟨Z309,Z3764,Z309,Z309⟩,(R u21 Z1085 21),Z1849,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z533,Z3908,Z533,Z533⟩,Z1288,(R Z2035 u56 56),(R u121 Z2973 121)⟩,⟨⟨(R Z721 u110 110),Z3990,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1511,Z2258,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z929,Z4099,Z929,Z929⟩,Z1732,Z2594⟩,⟨⟨Z379,Z3810,Z379,Z379⟩,(R u21 Z1141 21),(R u37 Z1885 37),Z2797⟩,⟨⟨Z561,Z3928,Z561,Z561⟩,(R Z1367 u59 59),Z2059,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z756,(R Z4023 u20 20),Z756,Z756⟩,Z1538,(R u37 Z2278 37),Z3352⟩⟩,⟨⟨⟨Z156,Z3665,Z156,Z156⟩,⟨Z982,Z4119,Z982,Z982⟩,Z1771,Z2645⟩,⟨⟨Z486,Z3860,Z486,Z486⟩,Z1196,(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨⟨(R Z644 u5 5),Z3947,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1430 92),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z787,Z4041,Z787,Z787⟩,Z1559,Z2343,Z3439⟩⟩,⟨⟨⟨Z187,Z3716,Z187,Z187⟩,⟨Z1038,Z4141,Z1038,Z1038⟩,Z1813,Z2683⟩,⟨⟨Z512,Z3887,Z512,Z512⟩,(R u120 Z1226 120),(R u37 Z1970 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z675,Z3967,Z675,Z675⟩,(R u21 Z1452 21),(R (R Z2195 u44 44) u59 59),(R Z3206 u128 128)⟩,⟨⟨Z810,Z4059,Z810,Z810⟩,(R u127 Z1597 127),Z2439,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z816,Z4066,Z816,Z816⟩,Z1609,(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨⟨(R Z272 u5 5),Z3742,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u85 Z1064 85),Z4148,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1822,Z2688⟩,⟨⟨Z518,Z3896,Z518,Z518⟩,(R u57 Z1242 57),(R u101 Z1987 101),(R u121 Z2934 121)⟩,⟨⟨(R Z696 u10 10),Z3972,(R Z696 u10 10),(R Z696 u10 10)⟩,(R u85 Z1482 85),Z2220,(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z902,Z4084,Z902,Z902⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58)⟩,⟨⟨Z335,Z3776,Z335,Z335⟩,(R u85 Z1107 85),Z1866,Z2770⟩,⟨⟨Z545,Z3915,Z545,Z545⟩,(R (R Z1313 u10 10) u58 58),Z2046,(R u121 Z2978 121)⟩,⟨⟨Z727,Z4001,Z727,Z727⟩,Z1517,Z2264,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z954,Z4106,Z954,Z954⟩,Z1752,(R Z2616 u59 59)⟩,⟨⟨Z404,Z3820,Z404,Z404⟩,(R u85 Z1156 85),(R u101 Z1892 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z3933,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u92 Z1376 92),(R u57 Z2076 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z774 u111 111),(R Z4028 u20 20),(R Z774 u111 111),(R Z774 u111 111)⟩,Z1543,(R u37 Z2294 37),Z3395⟩⟩,⟨⟨⟨Z174,Z3679,Z174,Z174⟩,⟨(R u92 Z1017 92),Z4126,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1785,Z2655⟩,⟨⟨Z498,Z3865,Z498,Z498⟩,(R u120 Z1215 120),(R u101 Z1932 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z654,Z3952,Z654,Z654⟩,(R u92 Z1435 92),(R Z2164 u110 110),(R u64 Z3160 64)⟩,⟨⟨Z793,Z4047,Z793,Z793⟩,Z1582,Z2348,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,Z4070,Z821,Z821⟩,(R Z1627 u28 28),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z289,Z3752,Z289,Z289⟩,⟨Z1076,Z4156,Z1076,Z1076⟩,(R Z1839 u44 44),(R u120 Z2692 120)⟩,⟨⟨Z522,Z3901,Z522,Z522⟩,(R u121 Z1265 121),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨⟨Z702,Z3976,Z702,Z702⟩,(R u85 Z1493 85),Z2251,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z4088,Z920,Z920⟩,Z1712,Z2586⟩,⟨⟨Z353,Z3784,Z353,Z353⟩,(R u85 Z1111 85),Z1870,(R u120 Z2790 120)⟩,⟨⟨Z554,Z3920,Z554,Z554⟩,Z1339,(R u120 Z2051 120),(R u121 Z2982 121)⟩,⟨⟨Z743,Z4013,Z743,Z743⟩,Z1527,Z2268,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u20 20),Z4111,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1757,Z2623⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1168 85),(R u101 Z1898 101),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u92 Z601 92),Z3938,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u92 Z1423 92),(R u121 Z2100 121),(R u92 Z3098 92)⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,Z1547,Z2330,Z3408⟩⟩,⟨⟨⟨Z179,Z3694,Z179,Z179⟩,⟨(R u92 Z1024 92),Z4131,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1798,Z2675⟩,⟨⟨Z503,Z3871,Z503,Z503⟩,Z1219,(R u101 Z1941 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z663,Z3958,Z663,Z663⟩,(R u92 Z1439 92),(R Z2168 u110 110),(R u64 Z3172 64)⟩,⟨⟨Z797,Z4052,Z797,Z797⟩,Z1587,Z2389,Z3460⟩⟩⟩,⟨⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨Z826,Z4074,Z826,Z826⟩,(R u92 Z1644 92),Z2511⟩,⟨⟨(R Z296 u69 69),Z3759,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u21 Z1081 21),Z4165,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R Z1844 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z530,Z3905,Z530,Z530⟩,(R u121 Z1277 121),Z2020,(R u121 Z2942 121)⟩,⟨⟨Z714,Z3983,Z714,Z714⟩,Z1504,Z2255,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3612,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z925,Z4092,Z925,Z925⟩,Z1727,Z2591⟩,⟨⟨Z375,Z3791,Z375,Z375⟩,(R u21 Z1130 21),(R u37 Z1878 37),(R u120 Z2794 120)⟩,⟨⟨Z558,Z3925,Z558,Z558⟩,(R (R Z1364 u28 28) u59 59),Z2055,(R u121 Z3029 121)⟩,⟨⟨Z751,(R Z4020 u20 20),Z751,Z751⟩,Z1533,Z2273,Z3339⟩⟩,⟨⟨⟨Z141,Z3660,Z141,Z141⟩,⟨Z972,Z4116,Z972,Z972⟩,Z1763,Z2641⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1180,(R u37 Z1906 37),(R u127 Z2852 127)⟩,⟨⟨Z619,Z3944,Z619,Z619⟩,(R u92 Z1427 92),Z2117,(R Z3129 u63 63)⟩,⟨⟨Z783,Z4038,Z783,Z783⟩,Z1554,Z2340,Z3433⟩⟩,⟨⟨⟨Z183,Z3712,Z183,Z183⟩,⟨(R u92 Z1030 92),Z4136,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1808,(R u120 Z2680 120)⟩,⟨⟨Z508,Z3876,Z508,Z508⟩,(R u120 Z1223 120),(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨⟨(R Z669 u69 69),Z3964,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1444 92),(R (R Z2191 u44 44) u59 59),(R Z3183 u58 58)⟩,⟨⟨Z806,Z4056,Z806,Z806⟩,(R u127 Z1592 127),(R Z2408 u63 63),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4080,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2551⟩,⟨⟨Z331,Z3765,Z331,Z331⟩,(R u21 Z1086 21),Z1855,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z538,Z3909,Z538,Z538⟩,Z1293,(R Z2036 u56 56),(R u121 Z2974 121)⟩,⟨⟨(R Z722 u110 110),Z3993,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1512,Z2260,(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z930 u81 81),Z4100,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1735,Z2597⟩,⟨⟨Z400,Z3811,Z400,Z400⟩,(R u21 Z1142 21),(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z563,Z3929,Z563,Z563⟩,(R u92 Z1368 92),Z2064,(R u121 Z3039 121)⟩,⟨⟨Z762,(R Z4024 u20 20),Z762,Z762⟩,Z1539,(R u37 Z2284 37),Z3353⟩⟩,⟨⟨⟨Z159,Z3666,Z159,Z159⟩,⟨(R Z983 u81 81),Z4121,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1773,Z2646⟩,⟨⟨Z489,Z3861,Z489,Z489⟩,(R (R Z1204 u20 20) u56 56),(R u37 Z1912 37),(R u120 Z2891 120)⟩,⟨⟨Z645,Z3948,Z645,Z645⟩,(R u92 Z1431 92),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z788,Z4042,Z788,Z788⟩,Z1561,Z2344,Z3443⟩⟩,⟨⟨⟨Z247,Z3718,Z247,Z247⟩,⟨(R u21 Z1052 21),Z4142,(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1814,(R u120 Z2684 120)⟩,⟨⟨Z513,Z3888,Z513,Z513⟩,(R u120 Z1227 120),(R u37 Z1971 37),(R u121 Z2930 121)⟩,⟨⟨Z681,Z3968,Z681,Z681⟩,(R u21 Z1456 21),(R Z2196 u59 59),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z811,Z4060,Z811,Z811⟩,(R u127 Z1598 127),(R u64 Z2445 64),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z817,Z4067,Z817,Z817⟩,(R u64 Z1610 64),(R (R Z2483 u110 110) u111 111)⟩,⟨⟨Z284,Z3745,Z284,Z284⟩,⟨(R u85 Z1066 85),Z4149,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1825,Z2689⟩,⟨⟨Z519,Z3897,Z519,Z519⟩,(R u57 Z1245 57),(R u101 Z1988 101),(R u121 Z2935 121)⟩,⟨⟨(R Z697 u10 10),Z3973,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u85 Z1484 85),(R Z2221 u111 111),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z903,Z4085,Z903,Z903⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58)⟩,⟨⟨(R Z347 u69 69),Z3780,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1108 85),Z1867,Z2771⟩,⟨⟨Z547,Z3916,Z547,Z547⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u120 Z2047 120),(R u121 Z2979 121)⟩,⟨⟨Z734,Z4003,Z734,Z734⟩,Z1518,Z2265,Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z956,Z4107,Z956,Z956⟩,Z1753,(R Z2618 u59 59)⟩,⟨⟨Z405,Z3821,Z405,Z405⟩,(R u85 Z1157 85),(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3934,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1393,(R u57 Z2080 57),(R u92 Z3088 92)⟩,⟨⟨(R Z775 u111 111),(R Z4029 u20 20),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1544,(R u101 Z2320 101),Z3399⟩⟩,⟨⟨⟨Z175,Z3689,Z175,Z175⟩,⟨(R u92 Z1020 92),Z4127,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1788,Z2661⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,Z1216,(R u101 Z1934 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z656,Z3953,Z656,Z656⟩,(R u92 Z1436 92),(R Z2165 u110 110),(R u64 Z3161 64)⟩,⟨⟨Z794,Z4048,Z794,Z794⟩,(R u127 Z1583 127),Z2353,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,Z4071,Z822,Z822⟩,(R u92 Z1633 92),(R (R Z2487 u110 110) u128 128)⟩,⟨⟨Z291,Z3754,Z291,Z291⟩,⟨(R u21 Z1077 21),Z4157,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R Z1840 u44 44),Z2693⟩,⟨⟨Z524,Z3902,Z524,Z524⟩,(R u121 Z1268 121),(R Z2009 u111 111),(R u121 Z2939 121)⟩,⟨⟨Z703,Z3978,Z703,Z703⟩,Z1496,Z2252,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3604,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z921,Z4089,Z921,Z921⟩,Z1723,Z2588⟩,⟨⟨Z354,Z3786,Z354,Z354⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨Z555,(R Z3922 u20 20),Z555,Z555⟩,Z1341,Z2052,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z744,(R Z4017 u20 20),Z744,Z744⟩,Z1529,Z2269,Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z967,Z4112,Z967,Z967⟩,Z1758,Z2626⟩,⟨⟨(R u65 Z437 65),Z3833,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1169 85),(R u101 Z1901 101),(R u120 Z2842 120)⟩,⟨⟨(R u92 Z603 92),Z3940,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1424 92),(R u121 Z2102 121),(R Z3099 u128 128)⟩,⟨⟨Z780,Z4035,Z780,Z780⟩,Z1549,Z2332,Z3410⟩⟩,⟨⟨⟨Z180,Z3707,Z180,Z180⟩,⟨(R u92 Z1026 92),Z4133,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1799,Z2677⟩,⟨⟨Z504,Z3872,Z504,Z504⟩,Z1220,(R Z1957 u110 110),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z665 u69 69),Z3959,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1440 92),(R Z2169 u110 110),(R u64 Z3173 64)⟩,⟨⟨Z801,Z4053,Z801,Z801⟩,(R u127 Z1588 127),Z2395,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z827,Z4076,Z827,Z827⟩,(R u92 Z1649 92),(R u121 Z2516 121)⟩,⟨⟨(R Z298 u69 69),Z3762,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1082 21),Z1845,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z531,Z3906,Z531,Z531⟩,(R u121 Z1280 121),Z2029,(R u121 Z2943 121)⟩,⟨⟨(R Z719 u110 110),Z3985,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1506,Z2256,(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z4097,Z926,Z926⟩,Z1728,Z2592⟩,⟨⟨Z376,Z3792,Z376,Z376⟩,(R u21 Z1133 21),(R u37 Z1879 37),(R u120 Z2795 120)⟩,⟨⟨Z559,Z3926,Z559,Z559⟩,(R (R Z1365 u28 28) u59 59),(R u120 Z2056 120),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z752,(R Z4021 u20 20),Z752,Z752⟩,Z1536,Z2275,Z3341⟩⟩,⟨⟨⟨Z150,Z3661,Z150,Z150⟩,⟨Z980,Z4117,Z980,Z980⟩,Z1765,Z2642⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R u37 Z1909 37),(R u120 Z2886 120)⟩,⟨⟨Z621,Z3945,Z621,Z621⟩,(R u92 Z1428 92),Z2122,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z784,Z4039,Z784,Z784⟩,Z1556,Z2341,Z3436⟩⟩,⟨⟨⟨Z185,Z3713,Z185,Z185⟩,⟨(R u92 Z1032 92),Z4138,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1809,Z2681⟩,⟨⟨Z509,Z3879,Z509,Z509⟩,(R u120 Z1224 120),(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨⟨(R Z670 u69 69),Z3965,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u92 Z1446 92),(R (R Z2193 u44 44) u59 59),Z3193⟩,⟨⟨Z807,Z4057,Z807,Z807⟩,(R u127 Z1595 127),Z2435,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4081,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2557⟩,⟨⟨Z332,Z3773,Z332,Z332⟩,(R u85 Z1103 85),Z1857,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z539,Z3911,Z539,Z539⟩,(R (R Z1310 u28 28) u58 58),Z2042,(R u121 Z2975 121)⟩,⟨⟨(R Z723 u110 110),Z3995,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1513,Z2261,Z3317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z932 u81 81),Z4103,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1749,Z2604⟩,⟨⟨Z401,Z3813,Z401,Z401⟩,(R u21 Z1143 21),(R u101 Z1889 101),Z2804⟩,⟨⟨Z565,Z3930,Z565,Z565⟩,(R u92 Z1372 92),(R u57 Z2067 57),(R u121 Z3040 121)⟩,⟨⟨Z767,(R Z4025 u20 20),Z767,Z767⟩,Z1540,(R u37 Z2285 37),Z3359⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3668,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z985 u81 81),Z4122,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1774,Z2647⟩,⟨⟨Z491,Z3862,Z491,Z491⟩,(R (R Z1205 u20 20) u56 56),(R u37 Z1913 37),(R u120 Z2895 120)⟩,⟨⟨Z647,Z3949,Z647,Z647⟩,(R u92 Z1432 92),(R (R Z2142 u10 10) u58 58),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z789,Z4043,Z789,Z789⟩,Z1565,Z2345,Z3445⟩⟩,⟨⟨⟨Z258,Z3721,Z258,Z258⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4143,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1815,(R u120 Z2685 120)⟩,⟨⟨Z515,Z3889,Z515,Z515⟩,(R u120 Z1228 120),(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨⟨Z687,Z3969,Z687,Z687⟩,(R u21 Z1461 21),(R Z2217 u111 111),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z812,Z4062,Z812,Z812⟩,(R u127 Z1599 127),(R u64 Z2451 64),Z3505⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
