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
private def s1881794 : Store4 := (node (node (node (node (node (lf 57349) (lf 1108004270018969750) (lf 138548129792016) (lf 57349)) (node (lf 35736342749209) (lf 57731273498697) (lf 136353804124246) (lf 35736342749209)) (node (lf 8254890043) (lf 1702428837122097210) (lf 8254890043) (lf 8254890043)) (node (lf 1646665) (lf 3277119) (lf 1646665) (lf 1646665))) (node (node (lf 9887797121270329483268) (lf 1794139) (lf 117658213859356) (lf 9887797121270329483268)) (node (lf 106113677893777) (lf 1941613) (lf 106113677893777) (lf 106113677893777)) (node (lf 105565801316508) (lf 16779231422) (lf 105565801316508) (lf 105565801316508)) (node (lf 1794255) (lf 3457357) (lf 1794255) (lf 1794255))) (node (node (lf 30238650343447) (lf 53332690001999) (lf 1753174) (lf 30238650343447)) (node (lf 7449468967) (lf 1007667) (lf 7449468967) (lf 7449468967)) (node (lf 35738221944865) (lf 3326217) (lf 35738221944865) (lf 35738221944865)) (node (lf 14027448521) (lf 3277151) (lf 14027448521) (lf 14027448521))) (node (node (lf 10604478619) (lf 59930162274341) (lf 126456051843126) (lf 10604478619)) (node (lf 1396149973036711958) (lf 16980549845) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 125908377247941) (lf 3162411) (lf 125908377247941) (lf 125908377247941)) (node (lf 186922681647172) (lf 3375481) (lf 186922681647172) (lf 186922681647172)))) (node (node (node (lf 4630618117) (lf 123709622509769) (lf 98966247473176) (lf 4630618117)) (node (lf 53328528777241) (lf 16712016103) (lf 138553901154406) (lf 53328528777241)) (node (lf 33539064504349) (lf 2072701) (lf 33539064504349) (lf 33539064504349)) (node (lf 12101532526851584983048) (lf 3178821) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 1187857) (lf 137453652033690) (lf 100066161770526) (lf 1187857)) (node (lf 123708011454609) (lf 16980484301) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356211743) (lf 8389599297) (lf 35738356211743) (lf 35738356211743)) (node (lf 14027432133) (lf 3424597) (lf 14027432133) (lf 14027432133))) (node (node (lf 47832446984211) (lf 1843297) (lf 2031736) (lf 47832446984211)) (node (lf 1450129) (lf 1666398938913718322) (lf 1450129) (lf 1450129)) (node (lf 12953460897) (lf 3375385) (lf 12953460897) (lf 12953460897)) (node (lf 14027432081) (lf 3162467) (lf 14027432081) (lf 14027432081))) (node (node (lf 10478164998020038606860) (lf 134156258156740) (lf 123158187999296) (lf 10478164998020038606860)) (node (lf 1499317) (lf 2040055) (lf 1499317) (lf 1499317)) (node (lf 125358554316997) (lf 3326251) (lf 125358554316997) (lf 125358554316997)) (node (lf 1098997070630109332) (lf 3539321) (lf 1098997070630109332) (lf 1098997070630109332)))) (node (node (node (lf 4764917767) (lf 123709622493385) (lf 123155503644696) (lf 4764917767)) (node (lf 87046201075363972919820304) (lf 15638257865) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 68723839311925) (lf 68726792364093) (lf 68723839311925) (lf 68723839311925)) (node (lf 8560226109437932765320) (lf 3408201) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 7674638256168252833928) (lf 53332555767885) (lf 125354929586206) (lf 7674638256168252833928)) (node (lf 1315106069726666756) (lf 1958119) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 106115691372703) (lf 3187075) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449862223) (lf 3359063) (lf 7449862223) (lf 7449862223))) (node (node (lf 117658348617879) (lf 15101264032) (lf 117659824472116) (lf 117658348617879)) (node (lf 3557187603) (lf 2056439) (lf 3557187603) (lf 3557187603)) (node (lf 55530505183301) (lf 3522841) (lf 55530505183301) (lf 55530505183301)) (node (lf 5839167571) (lf 3506533) (lf 5839167571) (lf 5839167571))) (node (node (lf 1302559) (lf 13208337187768711561254) (lf 138551351017536) (lf 1302559)) (node (lf 1581237) (lf 2023639) (lf 1581237) (lf 1581237)) (node (lf 47833655336967) (lf 3506485) (lf 47833655336967) (lf 47833655336967)) (node (lf 1761367) (lf 3342715) (lf 1761367) (lf 1761367)))) (node (node (node (lf 40133852274697) (lf 136904298930377) (lf 138548666662936) (lf 40133852274697)) (node (lf 123705863954577) (lf 15638241481) (lf 123705863954577) (lf 123705863954577)) (node (lf 95509714830349899919622172) (lf 139105000063164) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 745551) (lf 3244363) (lf 745551) (lf 745551))) (node (node (lf 98966516727957) (lf 51132995575837) (lf 1490998) (lf 98966516727957)) (node (lf 4094042157) (lf 15906513073) (lf 4094042157) (lf 4094042157)) (node (lf 105565935550622) (lf 3350935) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040714383) (lf 3244381) (lf 16040714383) (lf 16040714383))) (node (node (lf 1261025489527685128) (lf 6913040483) (lf 105565330604086) (lf 1261025489527685128)) (node (lf 169328817643570) (lf 16980582645) (lf 169328817643570) (lf 169328817643570)) (node (lf 55531042021381) (lf 3522845) (lf 55531042021381) (lf 55531042021381)) (node (lf 14698586323) (lf 3482023) (lf 14698586323) (lf 14698586323))) (node (node (lf 855771900802154638) (lf 135255501365446) (lf 117661971955796) (lf 855771900802154638)) (node (lf 2040001) (lf 2039929) (lf 2040001) (lf 2040001)) (node (lf 127008023060679) (lf 3506487) (lf 127008023060679) (lf 127008023060679)) (node (lf 1540282755446259734) (lf 1179664) (lf 1540282755446259734) (lf 1540282755446259734))))) (node (node (node (node (lf 141838207991812) (lf 1108003719927611542) (lf 85772107743256) (lf 141838207991812)) (node (lf 53328528793625) (lf 66527500755017) (lf 138553498501216) (lf 53328528793625)) (node (lf 4228341787) (lf 2072827) (lf 4228341787) (lf 4228341787)) (node (lf 40136939708425) (lf 3350935) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 112710479126669) (lf 6376104027) (lf 138548935098396) (lf 112710479126669)) (node (lf 123705863938193) (lf 68726792429645) (lf 123705863938193) (lf 123705863938193)) (node (lf 1564735) (lf 16779165886) (lf 1564735) (lf 1564735)) (node (lf 14631420108) (lf 3260753) (lf 14631420108) (lf 14631420108))) (node (node (lf 47830836387863) (lf 52232909938719) (lf 1835104) (lf 47830836387863)) (node (lf 91277957943850287122137102) (lf 811091) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 11806208975238779502624) (lf 3244301) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101206735) (lf 3318163) (lf 15101206735) (lf 15101206735))) (node (node (lf 1286173) (lf 13134568226422340206660) (lf 138550679928886) (lf 1286173)) (node (lf 1396146124410372118) (lf 16980549813) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 116561924391109) (lf 3244331) (lf 116561924391109) (lf 116561924391109)) (node (lf 186923151433796) (lf 3408249) (lf 186923151433796) (lf 186923151433796)))) (node (node (node (lf 4630814725) (lf 136904298930391) (lf 100065759117336) (lf 4630814725)) (node (lf 35736342700049) (lf 15638257865) (lf 35736342700049) (lf 35736342700049)) (node (lf 68723570860085) (lf 68727731888189) (lf 68723570860085) (lf 68723570860085)) (node (lf 12101532530700077023240) (lf 3227973) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 26939175837705) (lf 53332555817045) (lf 105563719991326) (lf 26939175837705)) (node (lf 7084274890716363292816) (lf 138554371768524) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576148511) (lf 8389402689) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906480325) (lf 3473749) (lf 15906480325) (lf 15906480325))) (node (node (lf 47832447049751) (lf 6510338141) (lf 2064508) (lf 47832447049751)) (node (lf 12953460881) (lf 2023669) (lf 12953460881) (lf 12953460881)) (node (lf 869299194305052832) (lf 3408153) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101206729) (lf 3309923) (lf 15101206729) (lf 15101206729))) (node (node (lf 10478164998020239958028) (lf 57731273482311) (lf 125357211287616) (lf 10478164998020239958028)) (node (lf 1581239) (lf 16712130791) (lf 1581239) (lf 1581239)) (node (lf 1630279) (lf 3522863) (lf 1630279) (lf 1630279)) (node (lf 9002984002601856041108) (lf 3187075) (lf 9002984002601856041108) (lf 9002984002601856041108)))) (node (node (node (lf 4765048839) (lf 136904298930389) (lf 125354526933016) (lf 4765048839)) (node (lf 106113677910173) (lf 16712016101) (lf 106113677910173) (lf 106113677910173)) (node (lf 33538661785629) (lf 14020088513050138345532) (lf 33538661785629) (lf 33538661785629)) (node (lf 8560262138234951729288) (lf 3457353) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 10109185075051814371347) (lf 68725987057749) (lf 126454441230366) (lf 10109185075051814371347)) (node (lf 1324114369164140550) (lf 1958095) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953575607) (lf 3227907) (lf 12953575607) (lf 12953575607)) (node (lf 6375989263) (lf 3490135) (lf 6375989263) (lf 6375989263))) (node (node (lf 1253401) (lf 15101198496) (lf 125356405981236) (lf 1253401)) (node (lf 3959873587) (lf 2023635) (lf 3959873587) (lf 3959873587)) (node (lf 55531042054213) (lf 3195163) (lf 55531042054213) (lf 55531042054213)) (node (lf 6107603027) (lf 3359079) (lf 6107603027) (lf 6107603027))) (node (node (lf 52231030448159) (lf 1108016365787996358) (lf 117661166649416) (lf 52231030448159)) (node (lf 1482905) (lf 2023607) (lf 1482905) (lf 1482905)) (node (lf 56630687948871) (lf 3522869) (lf 56630687948871) (lf 56630687948871)) (node (lf 1540282755446358086) (lf 3416479) (lf 1540282755446358086) (lf 1540282755446358086)))) (node (node (node (lf 9740205138888510980100) (lf 123709622395033) (lf 1277980) (lf 9740205138888510980100)) (node (lf 123708011454623) (lf 16712016073) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 139104597409980) (lf 139101174472885) (lf 139101174472885)) (node (lf 181425459019852) (lf 3260747) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1237015) (lf 68725718556701) (lf 1572928) (lf 1237015)) (node (lf 4094009381) (lf 130857723101360) (lf 4094009381) (lf 4094009381)) (node (lf 1581121) (lf 3547567) (lf 1581121) (lf 1581121)) (node (lf 1071971074416623758) (lf 3277149) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 153933775577096) (lf 194620404039779) (lf 109963377180726) (lf 153933775577096)) (node (lf 169328347856932) (lf 16712114405) (lf 169328347856932) (lf 169328347856932)) (node (lf 11953940561512800755716) (lf 3326241) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 14698602707) (lf 3359091) (lf 14698602707) (lf 14698602707))) (node (node (lf 1318945) (lf 135255904018630) (lf 136353669906516) (lf 1318945)) (node (lf 2039961) (lf 25233924200) (lf 2039961) (lf 2039961)) (node (lf 117661570236615) (lf 3522871) (lf 117661570236615) (lf 117661570236615)) (node (lf 1108004270019068102) (lf 100065222246416) (lf 1108004270019068102) (lf 1108004270019068102))))) (node (node (node (node (lf 872488965) (lf 123709622509781) (lf 86871619387416) (lf 872488965)) (node (lf 18143888220177) (lf 66527500738633) (lf 136354743648356) (lf 18143888220177)) (node (lf 1548349) (lf 16980599003) (lf 1548349) (lf 1548349)) (node (lf 57729259986953) (lf 3522881) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 13825605775) (lf 8255152219) (lf 1294366) (lf 13825605775)) (node (lf 123708011454621) (lf 16980484325) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244535) (lf 16510730430) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241755205) (lf 3375445) (lf 6241755205) (lf 6241755205))) (node (node (lf 47830433718279) (lf 52232641437727) (lf 1867876) (lf 47830433718279)) (node (lf 35737416622097) (lf 811059) (lf 35737416622097) (lf 35737416622097)) (node (lf 12953575585) (lf 3522833) (lf 12953575585) (lf 12953575585)) (node (lf 123709085556937) (lf 3342687) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 51131384569883) (lf 134156258181349) (lf 109964048269376) (lf 51131384569883)) (node (lf 1396149973036613654) (lf 16443547861) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 125358017413317) (lf 3260715) (lf 125358017413317) (lf 125358017413317)) (node (lf 1098997070630109380) (lf 3449251) (lf 1098997070630109380) (lf 1098997070630109380)))) (node (node (node (lf 2617319431) (lf 123709622509721) (lf 105563317338136) (lf 2617319431)) (node (lf 53328528744465) (lf 1908967) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738221977645) (lf 8389500989) (lf 35738221977645) (lf 35738221977645)) (node (lf 12101532530700077006856) (lf 3260741) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 82209907429028706310520840) (lf 68725718605909) (lf 109961766567966) (lf 82209907429028706310520840)) (node (lf 55528894341157) (lf 1957999) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638307647519) (lf 8120967233) (lf 34638307647519) (lf 34638307647519)) (node (lf 6376005711) (lf 3490133) (lf 6376005711) (lf 6376005711))) (node (node (lf 47832446984199) (lf 6510338081) (lf 100067638165556) (lf 47832446984199)) (node (lf 3691421747) (lf 2056437) (lf 3691421747) (lf 3691421747)) (node (lf 1613893) (lf 3473689) (lf 1613893) (lf 1613893)) (node (lf 123709085524113) (lf 3342691) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 103914654638235) (lf 57731273252903) (lf 126456722931776) (lf 103914654638235)) (node (lf 1499289) (lf 16712130775) (lf 1499289) (lf 1499289)) (node (lf 47834058006599) (lf 3375413) (lf 47834058006599) (lf 47834058006599)) (node (lf 1098995421161226388) (lf 3219847) (lf 1098995421161226388) (lf 1098995421161226388)))) (node (node (node (lf 1122313) (lf 123709622493337) (lf 126454038577176) (lf 1122313)) (node (lf 123705863954589) (lf 15638241481) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810925) (lf 139105000128748) (lf 68723570810925) (lf 68723570810925)) (node (lf 8560262142083443753096) (lf 3162443) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 117110136316053) (lf 53332555767837) (lf 138549069316126) (lf 117110136316053)) (node (lf 15570698376) (lf 16040960209) (lf 15570698376) (lf 15570698376)) (node (lf 12953575583) (lf 3252619) (lf 12953575583) (lf 12953575583)) (node (lf 14027448519) (lf 3539287) (lf 14027448519) (lf 14027448519))) (node (node (lf 153933775577110) (lf 123709555343520) (lf 126455917625396) (lf 153933775577110)) (node (lf 3691405331) (lf 2056403) (lf 3691405331) (lf 3691405331)) (node (lf 46734143692805) (lf 3244315) (lf 46734143692805) (lf 46734143692805)) (node (lf 5704933395) (lf 3211631) (lf 5704933395) (lf 5704933395))) (node (node (lf 88521357615255) (lf 135255904026855) (lf 136352864600136) (lf 88521357615255)) (node (lf 2039989) (lf 16577781975) (lf 2039989) (lf 2039989)) (node (lf 56630687883271) (lf 3359031) (lf 56630687883271) (lf 56630687883271)) (node (lf 1540282755446358038) (lf 3441021) (lf 1540282755446358038) (lf 1540282755446358038)))) (node (node (node (lf 13490069641) (lf 9150593986187843240088) (lf 100066027552796) (lf 13490069641)) (node (lf 106113677893785) (lf 2040041) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 16779231470) (lf 139101174472861) (lf 139101174472861)) (node (lf 1695949) (lf 3293515) (lf 1695949) (lf 1695949))) (node (node (lf 30238247673875) (lf 105181121531399715726917660) (lf 1638472) (lf 30238247673875)) (node (lf 3020201997) (lf 130857454665904) (lf 3020201997) (lf 3020201997)) (node (lf 35738356260897) (lf 3383707) (lf 35738356260897) (lf 35738356260897)) (node (lf 1712209) (lf 3342685) (lf 1712209) (lf 1712209))) (node (node (lf 10404369013426501156891) (lf 1876069) (lf 123157516910646) (lf 10404369013426501156891)) (node (lf 169328817643556) (lf 16712114389) (lf 169328817643556) (lf 169328817643556)) (node (lf 117111747322053) (lf 3178789) (lf 117111747322053) (lf 117111747322053)) (node (lf 1744981) (lf 3391859) (lf 1744981) (lf 1744981))) (node (node (lf 18144022470681) (lf 1908841) (lf 125358687682646) (lf 18144022470681)) (node (lf 4228358203) (lf 1121531563521933528) (lf 4228358203) (lf 4228358203)) (node (lf 126457663258823) (lf 3277117) (lf 126457663258823) (lf 126457663258823)) (node (lf 972895731106496662) (lf 105562780467216) (lf 972895731106496662) (lf 972895731106496662))))) (node (node (node (node (lf 4630585349) (lf 136903762043093) (lf 1245208) (lf 4630585349)) (node (lf 35736342732825) (lf 15638257893) (lf 136354877866086) (lf 35736342732825)) (node (lf 35738222026805) (lf 2056411) (lf 35738222026805) (lf 35738222026805)) (node (lf 12101532530700077023300) (lf 3547567) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 13825720463) (lf 6376087635) (lf 98966650126366) (lf 13825720463)) (node (lf 123708011454617) (lf 15906676941) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356211759) (lf 8389599329) (lf 35738356211759) (lf 35738356211759)) (node (lf 100344827939109294114897932) (lf 3391829) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 47832447000599) (lf 12913153249393756454942) (lf 1884262) (lf 47832447000599)) (node (lf 1581233) (lf 679987) (lf 1581233) (lf 1581233)) (node (lf 12953559201) (lf 3490067) (lf 12953559201) (lf 12953559201)) (node (lf 14027432137) (lf 3514795) (lf 14027432137) (lf 14027432137))) (node (node (lf 10478020867438799962124) (lf 134155989721284) (lf 117660629778496) (lf 10478020867438799962124)) (node (lf 135252682399894) (lf 16443416757) (lf 135252682399894) (lf 135252682399894)) (node (lf 125358554284229) (lf 3309867) (lf 125358554284229) (lf 125358554284229)) (node (lf 972894631594852500) (lf 3506553) (lf 972894631594852500) (lf 972894631594852500)))) (node (node (node (lf 4764803079) (lf 136903762043081) (lf 117657945423896) (lf 4764803079)) (node (lf 53330676293657) (lf 16712016103) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 8389369917) (lf 35738221977629) (lf 35738221977629)) (node (lf 8560262142083443769540) (lf 3375433) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 7674638256168252850312) (lf 51133398294557) (lf 123155906297886) (lf 7674638256168252850312)) (node (lf 55528894275589) (lf 201218077605934) (lf 55528894275589) (lf 55528894275589)) (node (lf 11732417495893935505438) (lf 3162371) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6375989319) (lf 3539285) (lf 6375989319) (lf 6375989319))) (node (node (lf 100066162573463) (lf 15101264080) (lf 105565196386356) (lf 100066162573463)) (node (lf 3959857203) (lf 2007251) (lf 3959857203) (lf 3959857203)) (node (lf 46734412161093) (lf 3490073) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206673) (lf 3391845) (lf 15101206673) (lf 15101206673))) (node (node (lf 103914386186389) (lf 13208364209916567371846) (lf 136352327729216) (lf 103914386186389)) (node (lf 2039991) (lf 2023655) (lf 2039991) (lf 2039991)) (node (lf 56630687899719) (lf 3391797) (lf 56630687899719) (lf 56630687899719)) (node (lf 1098997070629994644) (lf 3309947) (lf 1098997070629994644) (lf 1098997070629994644)))) (node (node (node (lf 40133852209157) (lf 136903762026697) (lf 136349643374616) (lf 40133852209157)) (node (lf 123705863954585) (lf 1908965) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810909) (lf 139105000128700) (lf 68723570810909) (lf 68723570810909)) (node (lf 647245) (lf 3195211) (lf 647245) (lf 647245))) (node (node (lf 117110136348821) (lf 68725718556749) (lf 1474612) (lf 117110136348821)) (node (lf 163831125229612) (lf 15906709713) (lf 163831125229612) (lf 163831125229612)) (node (lf 12819292319) (lf 3326211) (lf 12819292319) (lf 12819292319)) (node (lf 16040714439) (lf 3178845) (lf 16040714439) (lf 16040714439))) (node (node (lf 153933305790472) (lf 123709555343520) (lf 138550545711156) (lf 153933305790472)) (node (lf 1482805) (lf 137455464251602) (lf 1482805) (lf 1482805)) (node (lf 55531042086981) (lf 3326235) (lf 55531042086981) (lf 55531042086981)) (node (lf 14430150867) (lf 3285391) (lf 14430150867) (lf 14430150867))) (node (node (lf 105014166282383) (lf 130857454854342) (lf 138551887888456) (lf 105014166282383)) (node (lf 1581209) (lf 16577781943) (lf 1581209) (lf 1581209)) (node (lf 118211393167559) (lf 3408183) (lf 118211393167559) (lf 118211393167559)) (node (lf 1540278906820018198) (lf 3383707) (lf 1540278906820018198) (lf 1540278906820018198)))) (node (node (node (lf 109961364504713) (lf 9150562459341049888920) (lf 105563585773596) (lf 109961364504713)) (node (lf 123705863938201) (lf 1908937) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905971869) (lf 137455464202430) (lf 139100905971869) (lf 139100905971869)) (node (lf 1794253) (lf 3342667) (lf 1794253) (lf 1794253))) (node (node (lf 47830433718291) (lf 53332690034775) (lf 1736788) (lf 47830433718291)) (node (lf 4228243495) (lf 129757943038128) (lf 4228243495) (lf 4228243495)) (node (lf 4362592289) (lf 3227913) (lf 4362592289) (lf 4362592289)) (node (lf 12396644407632502259728) (lf 3211615) (lf 12396644407632502259728) (lf 12396644407632502259728))) (node (node (lf 10404369013426501148690) (lf 55531981545509) (lf 125356540198966) (lf 10404369013426501148690)) (node (lf 134153036538004) (lf 16980549861) (lf 134153036538004) (lf 134153036538004)) (node (lf 125908377215173) (lf 3162407) (lf 125908377215173) (lf 125908377215173)) (node (lf 186923151433810) (lf 3252619) (lf 186923151433810) (lf 186923151433810))) (node (node (lf 18144022437905) (lf 66527500755045) (lf 126458199326806) (lf 18144022437905)) (node (lf 4094124083) (lf 8389615675) (lf 4094124083) (lf 4094124083)) (node (lf 126458200129735) (lf 3326269) (lf 126458200129735) (lf 126458200129735)) (node (lf 1108004270019068054) (lf 117657408552976) (lf 1108004270019068054) (lf 1108004270019068054))))))
set_option maxRecDepth 65536 in
private def p1881794 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3a0fac1d103e9 0xec40fc43cf87e6 0x7e602c8349067a 0xc6618d82cd0631) (w 0xec218dc0cd01b1 0xe3e1c7848b87ee 0xd241bac3f706e9 0x1236066805501c2)) (q (w 0xcbc198835d0161 0x11c02a448f8006 0xc8c17981388923 0xa940b24493863a) (w 0xb84182831503ca 0x122c1a4449583b2 0x7bc16781e6892f 0x7be06680e083cf))) (q (q (w 0xc0c18a44998096 0x77a24ec2e10937 0xb4c100449f83a2 0x43c06c41fd83fa) (w 0x128607d846e8403 0x10d2251c2d90935 0x129624184710136 0xc5a253c25904dd)) (q (w 0xd40f444a98606 0xec41fb83a4806b 0xec607b84a083d3 0x12a2250c1cb049d) (w 0x782255c11b05c6 0xf6c16444ad83d2 0xb7417e433d867a 0x12be1ba836c87b7)))) (q (q (q (w 0xc0c09982b1063d 0x10a4219843505ee 0xc7e1f983a685ef 0xa66232829908d5) (w 0xe9e07b80ed08b1 0x10ce20580eb0819 0x3e420b44b1874e 0xea21d8c3b1081a)) (q (w 0x3c420643a987ca 0xb9c01a43e581e6 0xb9e1f68352806b 0x36a1a9c1cb04ad) (w 0xa9418c4417819a 0x3cc07b844e8967 0xd9c1e1839c896b 0xda225bc0b70336))) (q (q (w 0xf8a1b4c0b70672 0x1e225cc36f07e6 0xb8c18b4079826a 0xfcc1b744bb823e) (w 0xeb41e38370897b 0xeb61e383ac897f 0x27604f809d08d1 0x942260c2a10631)) (q (w 0xfdc1e944c3812e 0xfde182822887a7 0x2da262c2c703c1 0x26c03c436786ce) (w 0x57e0af826680f3 0xc72263c21705f9 0xf7c19944c98606 0xd8e00183630997))))) (q (q (q (q (w 0x66c00184cb0731 0x13361ef83988997 0xeca19bc339066d 0xc1416b4339878e) (w 0x133e11a81de8767 0x1346235815308c9 0x81e16e820705f9 0x16c1a8c33b06a1)) (q (w 0xea61d483f489a7 0xcce19a83330005 0xcd606d82c703bd 0xdca1bdc33b06f5) (w 0xd8c05b433b8676 0xdce1cc819a86c7 0xdbe1b783f30695 0xe4a1c8c3cf0721))) (q (q (w 0x16c1a6c34d07b2 0xe6618f834a8727 0xcbe198832f0005 0x7da198c48b06d9) (w 0x7440238491092e 0x77c1cc805487eb 0x135e09480e489ab 0x16226cc12301c9)) (q (w 0x12bc06c434d869a 0x99c0d58264895f 0x7dc161826e89b7 0x127e11d849e89bb) (w 0xc8226fc23b03bd 0x7a40ef44e18266 0xe3c0c441e983ea 0x7160e282568313)))) (q (q (q (w 0xf42189c3a90625 0xcdc001438f878e 0xcde17782748007 0x9c21c2c3870709) (w 0xd3a138c16f04b2 0x7440f4438f871e 0x66c266838a83d3 0xb44192438b82b6)) (q (w 0x6e401242d18646 0x81e1768206804b 0x9c20afc2e502bd 0x12c26b42718502) (w 0x9a616f826885cb 0x2da019c3470065 0xd9405b432386c2 0x30e1b580c2816f))) (q (q (w 0x66a192c3950335 0xe6c0cd4347872e 0xd961ce819a86c3 0x69a0cdc39f0335) (w 0xf3412d41a78742 0xe561e5825a86d7 0xb2212dc3c904b5 0xfc418042c987ba)) (q (w 0xc061f78300872f 0x69a164c3f30591 0xf1c1a741a787b2 0xce1e38032869f) (w 0xd121acc38706b1 0xe1c0614345870e 0xd7e1f5835e8187 0xc92191c3eb0645)))))) (q (q (q (q (q (w 0xfac12d432587d6 0xd1e1f6834684b7 0xe3219fc3df067d 0xf5c1d1438787ae) (w 0x2de1eb80b6871b 0xd921b0c3d706c1 0xe0c1ab43658786 0xd061c1834086af)) (q (w 0xd6a1bfc38306fd 0x67c24a435b8706 0x3440678362833f 0x4a402580e086c7) (w 0xe6e1bd80e08707 0xd921cec4b901b1 0x93a1cfc2450486 0x12bc24c43a18386))) (q (q (w 0x9d21d1c129019a 0x74c26543a98562 0xe4c0c641d383aa 0xc7c26280d8831b) (w 0xc0c19041d5897a 0xf0e06a80e08727 0xbc41c9403d807a 0x4cc09a8428878f)) (q (w 0xf2e16380e08793 0x52a1e6c135078d 0x2dc1c043d1826a 0xf42097c0fd025e) (w 0x4dc1c943818126 0x78c0ab81d287a3 0xd441f441d383be 0xf6615882bc87af)))) (q (q (q (w 0x37a1eec25904c5 0xac416840df85c6 0xa2c0bc827287bf 0xacc26443eb8562) (w 0xfbe14483a887db 0xbf21f8c2a90939 0xa8c13143f385d2 0x6ac0b2415182a2)) (q (w 0xabe1ea82ae8547 0xea21eac2f107d5 0xa9418a43a9851a 0xa9e15382be87d7) (w 0x1256197838902b5 0x137224ec11d0951 0xafa257c48b07a6 0x8241a944c58396))) (q (q (w 0x88c11381de86a7 0x135e02381f6899b 0x15226ec37507c1 0x138e06c8371069e) (w 0x152272c0a704a1 0x1ec12844e7811e 0x13ae10c825089d3 0x362276c2190941)) (q (w 0x85401a44ef897e 0x13c61f082fa806b 0x82412744f38916 0x73c12944f58396) (w 0x13e618f81e089ef 0xc7617782b10639 0xb4227dc21b04a1 0x13cc26b44fd8566))))) (q (q (q (q (w 0x1276170849c89ff 0xed225dc3030975 0x104246439b8736 0xc52280c1290102) (w 0xb6418b45038552 0x141e14d83f28a0b 0x1262284c20b03fd 0xa2417e450b86f6)) (q (w 0x294129428985d6 0x143e04c82548a1b 0x144616c82ed05f9 0x144e176820b05f9) (w 0xfba28ac2a504c9 0xaa40b243ef85d6 0xb7c1f542a9854a 0x145e10a825087d7))) (q (q (w 0x126a28cc0a504a1 0xbea24dc2df054a 0x13bc0f0451b87c6 0x8a618382288a3b) (w 0x15a011c0230061 0x70415e40318732 0x147e0ed81fe8383 0x7920cac1cb0329)) (q (w 0xf3c28d452185c2 0xbcc09b80e68a47 0x9ce1778272826f 0x9d413b82f502f5) (w 0x9ce15882728a4b 0xfda1edc21307b5 0x1f402a43f783b6 0xd8e1b180d88a4f)))) (q (q (q (w 0x122c071801303ed 0x1341f483e106f6 0xc061b28300809b 0x14a602a83d705f5) (w 0x12821ebc3d700b5 0xab4168452b8422 0x9dc0da85248a5b 0x70615981c084ef)) (q (w 0xf6a10bc2170a0d 0xa7410343db85d2 0x141e1068250840f 0x14221d4c2ef0751) (w 0x8c40cd450985da 0x47c06f45258456 0x7541f14037806e 0xe7417d40df85f6))) (q (q (w 0xdae1b5833c823f 0xc62057c0af01b5 0x72c10f439d8356 0xf42297c25104a6) (w 0x125c0fa43d185e6 0x5bc137449780aa 0x11c02b453184b2 0xc0c17982d68a67)) (q (w 0x14de16280da8a6b 0x7cc01f81730995 0xefc123453983ea 0x5bc0fb453b868e) (w 0x12406a80e28a7b 0x150627981f48a7f 0x14820f6c16503d9 0x33c06c4521840a))))))) (q (q (q (q (q (q (w 0x74c11283008a87 0x125a0e9c31f0592 0x4ec1f242c9808e 0x125e26e82fa8603) (w 0x4d420584990809 0x38224cc1230266 0xcd226ec0cd008e 0xfa41f1833b063e)) (q (w 0x9d61438274866b 0x135a2a2c223096d 0x135a2a3c0e3058e 0xfa41bd80470796) (w 0x14821e5c3e10916 0xe440c3452183ae 0x114001418784c6 0x8c425b4391807e))) (q (q (w 0x3c00685468a93 0x4c001400d808e 0x176081805c8027 0x40e04080430a51) (w 0xe44001817503ed 0x152e04a852e8a8f 0xd861b083bb0479 0xe4426683bd0479)) (q (w 0xf8424581f703e6 0x7440ef81e1034a 0x8721c8c3e3063e 0x15360c981910396) (w 0x153e15882ef0991 0x10aa0ccc1990479 0x922a8c45907a2 0x1e412982d1039a)))) (q (q (q (w 0x6bc19240258136 0x133411e8391076e 0x7440ef81e1034a 0xca03cc3e3063e) (w 0x354042807f00ba 0xd04001801b007a 0x564006819b06ae 0x14cc26681a502a6)) (q (w 0x6bc0ef81e10922 0x11c0fa81d109ae 0x1c0c18494801b 0x1c0c1838a807b) (w 0x13340fb8057035e 0x77c0f081a503ea 0x87c12840d583a2 0x87e18880dc8307))) (q (q (w 0x113421383d108ad 0x46405b837c8683 0x43405680dc816f 0xdf6145854c815b) (w 0x102420184bb0831 0x102c1e884048723 0x60e0128182884f 0x114e22b849b08a5)) (q (w 0x132e0aa816d0995 0x9ca180c3010811 0x5b40ad454d8516 0xedc1dd8325070e) (w 0xe52192c1a5047a 0xd960b6816f06ca 0xe2c1c4817304b5 0xc2c19e836502b6))))) (q (q (q (q (w 0x39a0adc1a5064a 0x4cc21d40e785e6 0x8dc116837282e7 0x39e0b980e684b7) (w 0x12520b9c1970331 0x65e0ef81e1034a 0x4061128101072d 0x666238849b08d5)) (q (w 0xc96268854d08d9 0x132a134c2a504d1 0x10ba0b8c14f02e2 0xe4a1b2c45d07a2) (w 0xca1c3c2f30266 0xb2c18b40338092 0x27427d43898642 0x103420f846908ca))) (q (q (w 0xbbc1588274813b 0xe2e17984e084eb 0x120a1cac52f0821 0x904122836586ca) (w 0xf0e02483c28777 0x111a069c0d30679 0x34a24ac44504ea 0x4ac29d40d385fe)) (q (w 0xa34139412b896e 0x77c18f851a85ff 0x136066804c8997 0x1392265c1d10995) (w 0x4c0fb44d18436 0x4a402582e50786 0x914121853b0336 0x4a610d84a08027)))) (q (q (q (w 0x107a0cdc29f0989 0x132a10dc4ab0976 0x3c422c42438496 0xb960e884fe8497) (w 0x6bc19483e50496 0x132c11b82230a76 0x102c081824a87cb 0x122c00680d48977)) (q (w 0xf9c1bd8351063e 0xbec1f483e307c2 0xca420644c58096 0x13142088395014a) (w 0xbe40f881dd0976 0x10742628402872b 0x13e21cac3e5072a 0xbec1b083e3034a))) (q (q (w 0x12ee17281af07cb 0x7441ca84630832 0x14ea1cac4cb0446 0x11c29481af00fa) (w 0x8e4231841905ca 0x132c11183950476 0x74425d8390872b 0xe4618484cb0446)) (q (w 0x14ec0d782e5080d 0x88c21c83910472 0xe4612183950996 0x12ac205810308b1) (w 0x7441f24103872a 0x132c18482430446 0x5640f043e5848a 0x4c24d84130977)))))) (q (q (q (q (q (w 0xf841bd831f0916 0x103417d83e907c6 0x40c1f28239098a 0x7441ca84ab0722) (w 0x4e07982430996 0x10ea081c32908d1 0x3a400943918652 0x8dc262853a8027)) (q (w 0x6bc26582230466 0x4c21b42e585ca 0x564007801a8027 0x7dc02b807f02a6) (w 0xcfc021805501aa 0x8cc111825b0a76 0x3e0e881e1046e 0x7dc217803b026d))) (q (q (w 0x122c00781af048a 0xf8422e8351063e 0xbec17283e907c6 0x132c11981d10822) (w 0x4ae08a812a8037 0x8cc08180f70035 0x174019401b8996 0x78400583330786)) (q (w 0x74402680cd01b6 0xfa419d837b07ce 0x1761ab83e3063e 0x36006804701a9) (w 0x69411183bb06c1 0x122c00681d103c2 0xd441f1831f07c2 0xbec1f383e906f6)))) (q (q (q (w 0x96e02185268207 0x122c006810306ca 0xf9c1bd8351063e 0xbec1f483e307c2) (w 0x6c26582430822 0x36408381d28207 0x56412c833301a2 0x1172068c31f03c2)) (q (w 0x40c12181d381da 0xcfe0d281e085cb 0xee21abc2230a76 0xd5c0b983bd00ba) (w 0xf8c18f81d10446 0xd9607b846880bb 0xdec066805d0706 0x8041b2439587d2))) (q (q (w 0x3341f4833b072a 0x40c12182e505f6 0x6e00984cb0036 0x116404a81350305) (w 0x10aa081c429083a 0x60e2978095014a 0x6c17c81f103ba 0x90c075841e8487)) (q (w 0x122c0fb803b0206 0x7440f881dd07c2 0x8dc29d81af05f2 0x6c12484cb0446) (w 0x462081c32905f6 0x244067802d0172 0x36c06e837f06b6 0x2c00483bd00b6))))) (q (q (q (q (w 0x6b40d98173000e 0xd1418f835703c2 0xfa41f183510676 0x132c0e882fb00f2) (w 0x2600d82490026 0x30a016c4270831 0x4341af83230166 0x33c1378141027a)) (q (w 0x6bc0d981b1076e 0x16c06d853701ba 0x2c0008361047a 0x2403c81a5000e) (w 0xcec18f83d303c2 0xfa41f183e106a2 0x744081802d05f6 0x92400984cb0446))) (q (q (w 0x12ec03c40018036 0xc7c24580d5001e 0xfa41f183e106a2 0x132c0e882fb0086) (w 0x101c122801b0492 0x26c21440018002 0x129418185510716 0x1222004c52f0492)) (q (w 0x2ac158846107a2 0x50c091852f05a2 0xd8c01080c50052 0xd5402f8067017a) (w 0x2c13783330686 0x21c2a180dd058a 0x2409d810f0402 0x6c40fb8045007e)))) (q (q (q (w 0xf4c0f0853b035e 0xcec1ac831f0916 0xfa41f183e1070a 0x7c40ee802d05f6) (w 0x92411182f903a2 0x8ec00980630036 0x8626580010472 0x102c20c83870819)) (q (w 0x10c03e85288053 0x3440ba84a6805b 0xf4c18e8413082a 0xf8c1f0849b0676) (w 0x132415682fb07d2 0xa41b982f30606 0x914016840b0832 0x411d82390042))) (q (q (w 0x4c265822303a2 0x8607684388003 0xc3c06c40018002 0xbec06683e90676) (w 0xa626580130002 0x174122833f06c1 0x92426582230052 0xf8c18f81d10036)) (q (w 0x6e009800105f6 0xd7419e825f0161 0xcc001832f072e 0x2c08480650226) (w 0x8ec20b80d903c2 0xf9c19d831f0036 0x3341f483e307c2 0x4c00082fb009a)))))))) (q (q (q (q (q (q (q (w 0x6265822303a2 0x92a009c3010819 0x3ac227401b81d2 0x107200dc01b089a) (w 0x51c0a482f70702 0x97429c832501d6 0x1ec02d803d000e 0x12c401f80450086)) (q (w 0x1e0e881f302d6 0x474014c0c70295 0x3ac20e84630067 0x14e4236403d8792) (w 0x74414c829102b2 0x2341fe405d88ca 0x64c00a801d00b6 0x1c01e846500ba))) (q (q (w 0x7cc0a6817102d6 0xd4418f848b03c2 0xf840218045007e 0xbec2a083e907c6) (w 0x8cc11a82310962 0x40e884cb0456 0x77417c81f1043a 0x1502003c32d0492)) (q (w 0xcc20c401d808e 0x100c2028093064e 0x126420681d1099e 0x15041bd831f0096) (w 0x4c17d83e907c6 0x1c196801d081a 0x40419e40078002 0x1a019c00304be)))) (q (q (q (w 0x2bc019403d81ee 0xce0f080db01b2 0xcec18f80490332 0xfa41f183e10a82) (w 0x113c17d804d019a 0x8cc11a84710436 0x7441d3803d0996 0x1e19680070002)) (q (w 0x400d801d0025 0x152c2144013896a 0x7c4205841d0086 0x10c19483408037) (w 0x1160748438807b 0x1504022803d0811 0x101a009c0130002 0x4009803d803a))) (q (q (w 0x5c40f0401381e6 0x10da022c22f03a2 0x2c0cb40138026 0x10c09b842e80bb) (w 0x742a0845d0076 0x7600380010822 0x8b419e825f02b5 0x7840f9800b0616)) (q (w 0x105c06c84df03be 0x36c019805c80c7 0x7202ec1e103be 0xdaa032c00703a6) (w 0x2c0b782250006 0x105c019805d02e2 0x33402481df03c2 0x7cc008832900ca))))) (q (q (q (q (w 0xf8419d831f0916 0xbec2a083e907c6 0x40e8801d06ca 0x92001c013000e) (w 0x7622c84290792 0x740758183083d 0x116a00ec1f103ba 0x5c400e846501d6)) (q (w 0x8b42198043007e 0x7840ef82f909be 0xec17d83e3063e 0xc0e880010a82) (w 0x10cc0218008803b 0xbe40ee801d03e2 0x2600180010a82 0x74400484f303e5))) (q (q (w 0x26000803d0002 0x118200dc2f90035 0x2c00a853906fa 0x21c06e845b00b6) (w 0x6c087822f008a 0xd4417c81f103ba 0x440b583e90676 0x6941f0848b03e6)) (q (w 0x7440f0814d03be 0xfc17d83e3063e 0x4dc21a401b8a82 0x741e88424803b) (w 0x150402183290076 0xc00484070036 0x401e80010026 0x18a004c3a70007)))) (q (q (q (w 0xf8419d831f0916 0x33417d83e907c6 0x1c00081d10012 0xcc24740078026) (w 0x77c0f0800b0176 0xcec18f841701b2 0xfa41f183e10092 0x33417d804d0a82)) (q (w 0x40e88007074e 0x111a003c0030026 0x840014009863a 0x2c086848e8007) (w 0x12420b80d90066 0x77c0f08003019a 0x122c0f980110652 0xf8c1f0833b063e))) (q (q (w 0x1c17d854107d2 0x600081d10026 0x7ca001c1c304a5 0xc4a003c16f0312) (w 0x2e26f823b022e 0x782008c1a506c1 0xe6424840138062 0x35200dc1d103c2)) (q (w 0xde418f834f0672 0x8cc26a401d86ee 0x9600084488043 0x14f2018c43701ea) (w 0xce0a981d1095a 0x122c1a783ad01a9 0xc6c01ec36d06e2 0xb2c133403f808e)))))) (q (q (q (q (q (w 0x3e0d7800e808b 0x12da024c4bf0401 0x49409384bd015a 0x17612f81e0809b) (w 0xe8a031c0bf025d 0x12426f40658222 0x1cc2854049819a 0x77c0f484d5075e)) (q (w 0x92033c04303a2 0x5ac139407381de 0x23607d840680f3 0x1e42304091804a) (w 0x10e203cc53d03ee 0x54c01e409381de 0x11c056c31b0a3a 0x940e88093019a))) (q (q (w 0x3c0ef40af8062 0xd3c1d684d703ea 0x3e1b683710916 0x2bc22d80470636) (w 0xc407781d10222 0x2b2057c02509d6 0x2b602380cd03a2 0x2be04880af0875)) (q (w 0x1541a4848b00f1 0x2b421480430102 0xfbc236407983a2 0x1a019c46b0066) (w 0x11b4058801702aa 0xd9c13a835d073e 0x105c26e812d0646 0xcc12e803d003a)))) (q (q (q (w 0x744056810b022a 0xc40338237008e 0x2540328404800f 0x1cc20580490806) (w 0x3ec01881d1081a 0xeba00bc0af004a 0xfec26f801909a6 0xce0e880ad083a)) (q (w 0xc8401581230285 0xd64166805b00d6 0xebc1f9838506a2 0x116c26f823b0432) (w 0x444174841d07f6 0x12441b7831a8057 0x444019802b007b 0x11c26a402b83a2))) (q (q (w 0xac20f84590476 0x74407780950132 0x116a015c07b053a 0x1e4019c03d09da) (w 0xa74018811100e6 0x4ac0194049804a 0x8dc116812d048a 0x135424682c9000e)) (q (w 0x10ac02180ef08b2 0x1ec00b802b0092 0x9401881d1015e 0x13dc20040078492) (w 0x5b42a240178116 0xb2426a8127029e 0x5c246801b07ea 0x11dc056810d020e))))) (q (q (q (q (w 0x5e02381d109d6 0x108c1a584bd0401 0x5c03d809500aa 0x3bc23180cd008e) (w 0xe0a00bc0fb0832 0xdd40778463019a 0x10c04080550692 0x11c420c8017086a)) (q (w 0x9401880fb000e 0x5e07d8418800f 0x3e02381d1001d 0x9419580fb0821) (w 0x1174007831a8057 0xc4088802b0656 0xec2007c073000e 0x7a2015c00f0002))) (q (q (w 0xac0238021049a 0x3c22c84690466 0x3e00381d100e6 0x5e00780170049) (w 0x55c0d7823f0099 0xfd4164848d0696 0x118c02384910036 0x5c047803100e6)) (q (w 0x1c007848308e2 0x41c09385488037 0x13540d7823f021a 0xfd4164803f091a) (w 0x6c0778463008e 0x120c2388017011e 0xc40e88007001e 0x1e01280f9004a)))) (q (q (q (w 0x42007c39b03e9 0xcec18d4011835e 0x7d4007813d076a 0x3e02380cd0592) (w 0x21c100836f0921 0x43418d4017819a 0x49409384bd06d2 0x123426a834b0a4a)) (q (w 0x6e04784e70482 0x1182010c0bb016d 0x117a015c54f01de 0x24c01240338936) (w 0x3c0e8801a807f 0x4426b401b808e 0xce40f081df099a 0x13741bb8379063e))) (q (q (w 0x6c17483930246 0xfc048800f002e 0x1c184803103a2 0x3e421d4007804a) (w 0x461b78056801f 0x101a00bc2df0a29 0xb7c242402581ee 0x1260078448807f)) (q (w 0xe22026c0eb0871 0x7418184dd0246 0x19413f800880cb 0xc0c1c38439008e) (w 0x940248001086e 0xeb4006400981e2 0xdc41ba848b069e 0x10dc026831b06da))))))) (q (q (q (q (q (q (w 0x9400481050236 0xa1414184948013 0x11b413f8198801b 0x11bc00083090a9e) (w 0x992004c009001e 0xa042984049850e 0x19e0a981e080cb 0xd241c9837509b1)) (q (w 0x1ae023800909ce 0x23c1fa816b04f1 0xbac04980090886 0x1ce07d8407051e) (w 0xba4035826d0061 0x23c1fa801b08aa 0x1cc20384430012 0x1a00dc09301f6))) (q (q (w 0x86421e403184fa 0x2401882d907e6 0xaa00dc0f50036 0xcc00480070502) (w 0x614003402b81de 0x4c1d2848b09ae 0x11c0e8815300ce 0x2b40828504800f)) (q (w 0x1c181830908a6 0x6c046802b0012 0x22c00c805a800f 0x112407a80068013) (w 0x132415981a2800f 0x9fc223401385d2 0x111400380010037 0x1112003c49b0a9e)))) (q (q (q (w 0xac419b401b8036 0xc60d481648057 0x122019c0a309ed 0x76429a404985be) (w 0x38c089806280b7 0x12f41ba831b09ba 0x33402a834b0692 0x126c00d4063808e)) (q (w 0x101c212841b005a 0x2240314067893a 0x101c038849d0836 0x14c012406380ce) (w 0x39a031c43b00c6 0x3dc0f8843900a2 0x16c0d1406780c6 0x19c09a84fd0872))) (q (q (w 0x10ec03183f105c2 0xc0c224832d063a 0x12a408d843680b7 0xcb421d805b05c2) (w 0x76416b405b8892 0x68400940638346 0xfc418182e100c6 0x16e02d801385d2)) (q (w 0x62a033c29b098d 0x29c28b406b869a 0xb6016842480e3 0xb8417983ed00c5) (w 0x13f2039c3f10606 0x16c2214079826a 0x47c066843880b7 0x10dc082801b05e6))))) (q (q (q (q (w 0x3c4254854f00c6 0x206170830307e2 0x1e420d801b0059 0x101c040849d0a9e) (w 0xb6224805b00e2 0x8a4037852b03d9 0x18c0d1812105a6 0xb8418183f10952)) (q (w 0x21c023852880df 0xbbc01a801b080e 0x1cc031843905a6 0x10ec20d830307e2) (w 0xd6170806f006e 0xc03b817f0375 0xacc16882ef0926 0x70c0f8830307da))) (q (q (w 0xc10883a08007 0xb402d8449006a 0x29c12b40038936 0x48c296402d842a) (w 0x11c1f083cb095e 0xe0098002806b 0x10fa009c29d05f9 0xaba001c0070006)) (q (w 0x19413883470182 0x1114142843c806f 0x75c10281fa80b7 0x1961eb82fa80c7) (w 0x67a037c4ef09bd 0x1ce23d80718396 0xa0412c82a1030d 0x121418a848702a6)))) (q (q (q (w 0xfac16582f502d6 0x1d423a851f03fa 0x1c24083f70942 0x93c0de830500e6) (w 0xe3c004407384a2 0x11f40a9828107ba 0x11cc1ff840f08fe 0xfac15b851108ce)) (q (w 0xb6418a82a10512 0x67c23c4009860a 0x72c00482b70a22 0x2618282d9062a) (w 0x26c12780730006 0x1ce1288099012e 0x11f400c828500c9 0x5f203bc40f08e6))) (q (q (w 0x68428f81fd05ea 0x1de03b83fe80f3 0x1d425083eb00f2 0x1ec04b80730006) (w 0x1ce18282510132 0xc03983f70881 0x1d6020852880e7 0x1cc030c06107ed)) (q (w 0x206128809f00f3 0xf72043c10f01bd 0x11f418e847f0a46 0xb8c18a82a107d6) (w 0xa140a9808708a2 0x119c239842108fa 0x139404f83eb0102 0x12840038251060a)))))) (q (q (q (q (q (w 0x7ec13b817c8103 0xc6416582b7056a 0x76c1fb806d062e 0xc1412782510342) (w 0x1b4003807680db 0x1cc128807b0156 0xc141f580810942 0x103a03bc24f039e)) (q (w 0x294003807300c2 0x206040825100ee 0x21e12880a500f1 0x6414281530319) (w 0x21c1ff847d08e6 0xfac0e780770102 0x6f4128807b060a 0x1de2508007049e))) (q (q (w 0x22036c06d00f1 0xb6418b81cf028e 0x9440368481060a 0x72c03b8007049e) (w 0x3ec2404009849e 0x1dc004809f00c2 0x260398251000e 0x93c038800308f1)) (q (w 0x93c0e5806d0012 0x18600184408013 0x141a036c2f10991 0x2a40174071814e) (w 0x14f41138036805f 0xf3c24583d302a2 0x1ac1a58349035a 0xa0412c81f900b2)))) (q (q (q (w 0x5e413c403782de 0x112202cc44105ea 0xa94024406b811a 0x75c17082d68093) (w 0x1de194844a80e7 0x20622080798006 0x10ea039c30300e5 0x1ca043c06b00f2)) (q (w 0xca4225807385e2 0xca41e3844a8113 0x110c10684c2811b 0x10ec2208139065a) (w 0x101c035808701da 0x21c21d8441011a 0xa540af406b80d6 0x2361938442810f))) (q (q (w 0x1aa048c1b502f9 0x1cc0304025804a 0x25e19884d6812b 0x13c048809b04a9) (w 0xb42027c1ff03f6 0x5f402781b70266 0x1304131404f85e2 0x792048c1050586)) (q (w 0x25c18d409985ba 0x45c037409783a2 0x75404881e080df 0x2a048c31f079e) (w 0x1442005c2c1058e 0xfa04fc20f0536 0xb74033403f85b2 0x28e0e382a680cf))))) (q (q (q (q (w 0x143a013c1b9004d 0xacc03640a5839a 0x29e102825080db 0x10da054c1db0765) (w 0x2b60f780ab81e2 0xa0c17d83e906f6 0x1041d48447015f 0x2b602080ac8163)) (q (w 0x51422583530119 0xf8417d801b0936 0x10f41ea80ad06ea 0x109409180250162) (w 0x2ce0998439026a 0x2de00d84970159 0x2ba05cc3d5010e 0x2c421e40af8082))) (q (q (w 0x5ac1e540b18172 0xac4142827b05f6 0x2bc223849505de 0x2e6145802a815f) (w 0x2bc21e8087016e 0x10fc01280b10882 0x10e409a84250246 0x7405640af8266)) (q (w 0xac223802504fe 0x1104025800104fa 0x109409180af0166 0xae0998439026a) (w 0x12e21d80890101 0x2a4040c5030345 0x110a044c0070882 0x1c220832d09ea)))) (q (q (q (w 0x12c21f83910896 0x2441f1404b8876 0x111402d815305f6 0x22417182df086e) (w 0x1cc036843f087a 0xc0c001844105e2 0x10ec02580770113 0x1de183838a8097)) (q (w 0x28a048c2130131 0x13c0bf4099852a 0x28e066806e809f 0x14ea005c00b00dd) (w 0x6fc034830d034e 0xb9c1c6800500be 0xefc1e083c50a8e 0x91c29f80d3029a))) (q (q (w 0x6bc136826b0322 0x14cc26b801502d6 0xdec1a883590916 0xe941d5808500fa) (w 0x127c0f484d5075e 0x744124841b0476 0x72c0c0800104fa 0x72c2868447008e)) (q (w 0xc82002c2210172 0x48c0a6805f808a 0x9b418f80e503c2 0x7424883f50696) (w 0x11c12e827d03a2 0x11b4129807b0002 0x2e40e58329000a 0x28c2274005860e))))))))) (q (q (q (q (q (q (w 0x1a6206809d01e6 0xafc150800b0601 0x13442868403018e 0x1a2037c1cb04fa) (w 0x924002806f0652 0x160c081d10002 0x3c4238813f00a9 0x39407180cd08ae)) (q (w 0xd4424584d704da 0x11c1d783a506f6 0x394091805e80d3 0x17c13683f480bf) (w 0x7840a6825300f6 0x10640238069003a 0x1c00284890252 0x72c000827d03a2))) (q (q (w 0x1618380b904ba 0x3c4150800b0899 0x1434063841d057e 0x9f40e8832908b2) (w 0x1c23181cb0002 0x1dc0254005800a 0x1c2254005800a 0x140e081a2800f)) (q (w 0x16000827d0132 0x1400380c70721 0x1605c80010036 0x14005c00d0879) (w 0x45c06c40018002 0x3fc07e80e0800b 0x761498512801b 0x29202fc29d0a25)))) (q (q (q (w 0x3d421b40698432 0x1de14e83da80df 0x14a200ec2db0039 0xa341ec40858076) (w 0x2fc0104099818e 0x3607180e1001a 0xba010c28b00b1 0x44002402f8196)) (q (w 0x2840658022800b 0xb3416a81ea8023 0xb0c02e80da8047 0xc7c1f4833b058a) (w 0x35c01c405d87c6 0x27625584368073 0x1482050c0c70335 0x28e27a83190552))) (q (q (w 0x79a052c327000d 0xc24040ad8072 0xcec10f8334815f 0xc440f140b187d2) (w 0xbec25c84168167 0x1f41bd800c816f 0x2dc03a811f07d2 0x36066804105f6)) (q (w 0x182020c0f90891 0x1c4030407d89ea 0x2de03e843c80e3 0x111c03e804900b5) (w 0x111a024c0b70506 0x124140844907de 0x144c24240b7816e 0x12413e80b7007e))))) (q (q (q (q (w 0xfc00e8448807f 0x3e4057403f8092 0xfe024803f015f 0x2bc22482d900bd) (w 0x54c02e82628093 0xf8c1e7842d0862 0xc6425982a1001a 0x41403e813b0612)) (q (w 0xbec1f4833b0636 0x2d2006c049007e 0x13dc15b82b9003e 0x3404d831904a6) (w 0xcec03e831b020a 0x12401f82fb07d2 0x36038843f080e 0x11040518147014d))) (q (q (w 0x36055800d0006 0x11240e2807b00c9 0x1ec042403f813e 0x5f412982cf0406) (w 0xa0c0ce81a909b6 0x112422384f5087a 0x12a024c2f1003a 0x75c1028063009e)) (q (w 0x13d4178804902c6 0x9d4029801d0892 0x3421c401d804a 0xa5c00e400d81d6) (w 0x59c102824e803b 0x7627a801d0062 0x10ec19480ef0891 0x7422080030896)))) (q (q (q (w 0xbec03b84488063 0x111c140816f006a 0x1ac018843905fe 0x57421e819d02f6) (w 0x584222801d0882 0x112425784f08063 0xa040b7829d055a 0x31c22382bf0576)) (q (w 0x7422080470132 0x12604d8252806b 0xd421c80e700a2 0xc409d802d080e) (w 0x6ac0b0843d088a 0xc600e815d0352 0x7c00280330835 0x2ac05a80cd002a))) (q (q (w 0xc40c08165052e 0x31c22084250086 0x12402880e70872 0x34225801d0276) (w 0x282002c02d080e 0x1421e80870556 0x2d2002c00d0062 0x14c00f80c7052e)) (q (w 0x72c0e78165004a 0x592002c031000a 0xf6a00fc0310a56 0x1e4224402d8526) (w 0x1421d801f005a 0x58a002c01d0882 0xa4c16d84db09da 0x1421f80010892)))))) (q (q (q (q (q (w 0x59a00fc01d0882 0x4224801f09da 0x742208005087e 0x128c195844a800b) (w 0x3e421d80050886 0x110a00ec1690356 0x112421f8005014a 0x41406f401f803a)) (q (w 0x10ec225839d013a 0x8400d832d064e 0x5a400e8449003e 0x110c0a6843f02ce) (w 0x1104039801d800a 0x16400d401f8896 0x7a00dc27d00b6 0x7e0028443064e))) (q (q (w 0x7c22482070039 0xc9c225401f8882 0x7c00284430006 0x6410b843c8007) (w 0x5405a80c907f2 0xa7400e82dd004a 0x112a00cc0030892 0x10e42518047006e)) (q (w 0x19c077843d0546 0x9400f844505d2 0x11241f78447003a 0x10ec04780190006) (w 0x110c001844901f2 0x3a001c025000a 0x14221800f8656 0xc14980170896)))) (q (q (q (w 0xc24d844a802f 0x11240028443064e 0xfc0d14003802e 0x240c7801502ee) (w 0x110c10481cb032a 0x27c224801b065a 0x7c40018269053e 0x1ac225843b0112)) (q (w 0xc0c0368080800b 0x112416c82ed0152 0x112c030844b000a 0x6c03a804c800b) (w 0x110c041800304d2 0x11041e68425001a 0x1401280070082 0x25421f40058896))) (q (q (w 0x10ea002c44b000a 0x73c017400781ee 0x360e480108013 0x12008c3270009) (w 0xca4002400f801e 0x661948448802f 0x1a00ec0110885 0x1122003c0050652)) (q (w 0xc82003c00701f6 0x14194843b0056 0x99c16682db0892 0x7e0018297008a) (w 0xbec00dc1f10035 0x2cc06f4021803e 0xf8c18f80b104c2 0x110c27a843c804b))))) (q (q (q (q (w 0x94131832702a6 0x841f1805d079e 0x7c22280050036 0xec27484e28037) (w 0x10e408880cd0a12 0xb3c07c80ef0876 0x3c221820b0a26 0xa740038407000a)) (q (w 0x6e00d8449001f 0x4600780110891 0x3e00780170891 0xc7428c80390045) (w 0x10fc10280070006 0x110c007843b0036 0x13c031401f8022 0x81427a81d705e2))) (q (q (w 0x110c007843b003e 0x1c00d843f0022 0x461698012801f 0x1c00185190159) (w 0xb7400880908027 0x4c21d80190006 0xc6c0264003800a 0x4c426e84388023)) (q (w 0x110400384070246 0x4140144013801e 0xdec009833b0022 0x112400b843b0136) (w 0x111a008c0030426 0xbec141813507be 0x5c21d801107d2 0x84421e82130892)))) (q (q (q (w 0x2c17d40118006 0xaec14b82aa8017 0x73c0048027057a 0x541fc800d018e) (w 0x15402b841b00fe 0x2c1f4835104b6 0x10ec00884250086 0x11040028309002e)) (q (w 0x84c2248211001e 0xe00384070006 0xcac21d8041003a 0xe0018443000a) (w 0x5bc1fc80690879 0xf404b84250116 0x11041f784470a02 0xcac2218111001e))) (q (w 0x1c2038003087e 0x3e421d8093000a 0x14000808c800f 0xc21f800f0882) (w 0x400384488003 0xe224806f0003 0x419480ab0875 0x3000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1881794 : (runProg 5 (evenMask 217) (s1881794,get4 s1881794 0) p1881794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h10 h20 h44 h58 h59 h64 h81 h92 h110 h111 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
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
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1881794 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2221 u111 111),Z3916,(R u1 Z3 1)⟩,⟨Z783,Z2650,Z4130,Z783⟩,⟨(R u21 Z1456 21),(R (R Z3129 u53 53) u63 63),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z1818,Z3610,Z1818,Z1818⟩⟩,⟨⟨(R Z270 u5 5),Z2276,Z3951,(R Z270 u5 5)⟩,⟨Z817,Z2753,Z817,Z817⟩,⟨(R (R Z1547 u86 86) u93 93),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨(R u101 Z1895 101),Z3675,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z518,Z2387,(R u81 Z3998 81),Z518⟩,⟨(R u21 Z1142 21),(R u57 Z2925 57),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1620,Z3359,Z1620,Z1620⟩,⟨(R u120 Z2043 120),Z3754,(R u120 Z2043 120),(R u120 Z2043 120)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2560,Z4058,(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z2978 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z1755,Z3517,Z1755,Z1755⟩,⟨(R (R (R Z2141 u10 10) u44 44) u58 58),Z3858,(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R Z2141 u10 10) u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2254,Z3923,(R u1 Z42 1)⟩,⟨Z790,(R u120 Z2678 120),Z4152,Z790⟩,⟨Z1506,Z3158,Z1506,Z1506⟩,⟨(R Z1842 u44 44),Z3632,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨Z353,(R (R Z2325 u110 110) u111 111),Z3965,Z353⟩,⟨Z823,(R u120 Z2793 120),Z823,Z823⟩,⟨Z1559,(R u64 Z3277 64),Z1559,Z1559⟩,⟨(R u101 Z1932 101),Z3710,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z528,Z2435,(R u81 Z4012 81),Z528⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u92 Z1649 92),Z3432,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u120 Z2053 120),Z3765,(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z2592 u82 82) u113 113),Z4070,(R Z696 u10 10)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R u127 (R u121 Z3026 121) 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3525,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2166 u110 110),Z3864,(R Z2166 u110 110),(R Z2166 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2260,Z3931,(R u1 Z103 1)⟩,⟨Z801,(R u84 Z2683 84),Z801,Z801⟩,⟨Z1513,Z3178,Z1513,Z1513⟩,⟨Z1867,Z3653,Z1867,Z1867⟩⟩,⟨⟨Z405,Z2340,Z3973,Z405⟩,⟨(R (R Z906 u17 17) u20 20),(R u127 (R u120 Z2837 120) 127),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1585,Z3318,Z1585,Z1585⟩,⟨(R u37 Z1972 37),Z3716,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z2484 u110 110) u111 111) u128 128),Z4040,(R (R Z560 u67 67) u73 73)⟩,⟨(R u57 Z1245 57),(R u121 Z2935 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1724,Z3439,Z1724,Z1724⟩,⟨(R u57 Z2067 57),Z3782,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z724,(R Z2618 u59 59),Z4077,Z724⟩,⟨(R u92 (R u84 Z1431 84) 92),(R u127 (R u121 Z3037 121) 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z1774,Z3569,Z1774,Z1774⟩,⟨Z2170,Z3872,Z2170,Z2170⟩⟩⟩,⟨⟨⟨Z159,Z2266,Z3938,Z159⟩,⟨Z812,(R u84 Z2689 84),Z812,Z812⟩,⟨Z1524,(R (R Z3208 u110 110) u128 128),Z1524,Z1524⟩,⟨(R u37 Z1879 37),Z3665,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2347,(R u81 Z3986 81),(R (R Z506 u66 66) u73 73)⟩,⟨(R u21 Z1078 21),(R u120 Z2901 120),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3328,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u101 Z2000 101),Z3745,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R u57 Z2490 57),Z4050,(R (R Z590 u28 28) u44 44)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R u121 Z2973 121),(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R (R Z1311 u10 10) u28 28) u58 58)⟩,⟨Z1732,Z3458,Z1732,Z1732⟩,⟨(R u121 Z2096 121),Z3830,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z2644 u83 83) u113 113),Z4114,(R Z775 u111 111)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z3052,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z1799,Z3578,Z1799,Z1799⟩,⟨(R (R Z2195 u44 44) u59 59),(R u81 Z3899 81),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2222 u111 111),Z3918,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z784,Z2655,Z4139,Z784⟩,⟨(R u21 Z1461 21),(R u127 (R u121 Z3132 121) 127),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z1822,Z3613,Z1822,Z1822⟩⟩,⟨⟨Z288,(R u37 Z2278 37),Z3959,Z288⟩,⟨Z818,Z2770,Z818,Z818⟩,⟨Z1553,(R (R u127 (R Z3261 u111 111) 127) u128 128),Z1553,Z1553⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3692,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z519,Z2395,(R u81 Z4000 81),Z519⟩,⟨Z1154,(R u57 Z2926 57),Z1154,Z1154⟩,⟨(R Z1627 u28 28),Z3375,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u120 Z2045 120),Z3756,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨Z671,(R Z2562 u58 58),Z4063,Z671⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z2979 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3521,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R (R Z2143 u10 10) u44 44) u58 58),Z3859,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R Z2143 u10 10) u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2255,Z3924,(R u1 Z45 1)⟩,⟨Z794,(R u120 Z2679 120),Z794,Z794⟩,⟨Z1507,Z3168,Z1507,Z1507⟩,⟨(R Z1843 u44 44),Z3635,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z365,Z2330,Z3966,Z365⟩,⟨Z824,(R (R Z2804 u86 86) u117 117),Z824,Z824⟩,⟨Z1565,(R u64 Z3280 64),Z1565,Z1565⟩,⟨(R u101 Z1937 101),Z3712,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z531,(R u64 Z2438 64),(R u81 Z4014 81),Z531⟩,⟨(R u120 Z1228 120),(R u121 Z2930 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1656 u128 128),Z3433,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 Z2054 120),Z3773,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨(R Z697 u10 10),Z2597,Z4071,(R Z697 u10 10)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R u121 Z3027 121),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z1765,Z3543,Z1765,Z1765⟩,⟨Z2167,Z3866,Z2167,Z2167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2261,Z3932,(R u1 Z104 1)⟩,⟨Z806,(R u120 Z2684 120),Z806,Z806⟩,⟨Z1517,(R Z3183 u58 58),Z1517,Z1517⟩,⟨Z1868,Z3656,Z1868,Z1868⟩⟩,⟨⟨(R Z429 u10 10),Z2341,Z3974,(R Z429 u10 10)⟩,⟨(R (R Z960 u17 17) u20 20),(R u127 (R u120 Z2840 120) 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u127 Z1586 127),Z3321,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u37 Z1973 37),Z3722,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨Z565,(R (R (R Z2485 u110 110) u111 111) u128 128),Z4042,Z565⟩,⟨(R u57 Z1248 57),(R u121 Z2937 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1726,Z3443,Z1726,Z1726⟩,⟨(R u57 Z2070 57),Z3784,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z734,(R Z2641 u113 113),Z4104,Z734⟩,⟨(R u92 (R u84 Z1434 84) 92),(R u127 (R u121 Z3038 121) 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z1782,Z3570,Z1782,Z1782⟩,⟨(R (R Z2191 u44 44) u59 59),Z3875,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2267,(R u81 Z3942 81),(R Z164 u20 20)⟩,⟨Z813,(R u120 Z2690 120),Z813,Z813⟩,⟨Z1539,(R (R Z3210 u110 110) u128 128),Z1539,Z1539⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3666,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z512,Z2348,(R u81 Z3988 81),Z512⟩,⟨(R u21 Z1081 21),(R (R u120 Z2909 120) u128 128),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1606,Z3339,Z1606,Z1606⟩,⟨(R Z2009 u111 111),Z3746,(R Z2009 u111 111),(R Z2009 u111 111)⟩⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4053,(R (R (R Z591 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u121 Z2974 121),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R Z1735 u33 33),Z3475,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u121 Z2102 121),Z3833,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z777,(R (R Z2646 u83 83) u113 113),Z4121,Z777⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3579,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R Z2217 u111 111),Z3902,(R Z2217 u111 111),(R Z2217 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2250,Z3919,(R u1 Z36 1)⟩,⟨Z788,Z2661,Z4145,Z788⟩,⟨Z1500,(R u121 Z3137 121),Z1500,Z1500⟩,⟨Z1828,Z3619,Z1828,Z1828⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R u37 Z2284 37),(R u81 Z3962 81),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z819,(R u120 Z2790 120),Z819,Z819⟩,⟨Z1554,(R (R u127 (R Z3262 u111 111) 127) u128 128),Z1554,Z1554⟩,⟨(R u37 Z1910 37),Z3707,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z521,Z2400,(R u81 Z4002 81),Z521⟩,⟨Z1190,(R u57 Z2927 57),Z1190,Z1190⟩,⟨(R u92 Z1638 92),Z3399,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2048,Z3757,Z2048,Z2048⟩⟩,⟨⟨Z681,(R (R Z2589 u82 82) u113 113),Z4067,Z681⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z2980 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3522,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2164 u110 110),Z3861,(R Z2164 u110 110),(R Z2164 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2256,Z3925,(R u1 Z91 1)⟩,⟨Z795,(R u120 (R u84 Z2680 84) 120),Z795,Z795⟩,⟨Z1511,(R u64 Z3173 64),Z1511,Z1511⟩,⟨(R Z1844 u44 44),Z3637,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z376,Z2335,Z3969,Z376⟩,⟨Z901,Z2806,Z901,Z901⟩,⟨Z1570,(R u64 Z3283 64),Z1570,Z1570⟩,⟨(R u37 Z1960 37),Z3713,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z532,(R u64 Z2445 64),Z4034,Z532⟩,⟨(R u57 Z1239 57),(R u121 Z2931 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1712,Z3436,Z1712,Z1712⟩,⟨Z2055,Z3774,Z2055,Z2055⟩⟩,⟨⟨Z700,Z2604,Z4072,Z700⟩,⟨(R u92 (R u84 Z1428 84) 92),(R u121 Z3028 121),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z1770,Z3563,Z1770,Z1770⟩,⟨(R Z2168 u110 110),Z3868,(R Z2168 u110 110),(R Z2168 u110 110)⟩⟩⟩,⟨⟨⟨Z141,Z2262,Z3933,Z141⟩,⟨Z807,(R u120 Z2685 120),Z807,Z807⟩,⟨Z1518,(R (R Z3205 u110 110) u128 128),Z1518,Z1518⟩,⟨Z1870,Z3661,Z1870,Z1870⟩⟩,⟨⟨Z501,Z2342,Z3979,Z501⟩,⟨(R u84 (R (R Z1038 u82 82) u83 83) 84),(R u120 Z2888 120),(R u84 (R (R Z1038 u82 82) u83 83) 84),(R u84 (R (R Z1038 u82 82) u83 83) 84)⟩,⟨(R u127 Z1589 127),Z3322,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u101 Z1985 101),Z3724,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R (R Z2486 u111 111) u128 128),Z4043,(R (R (R Z588 u10 10) u28 28) u44 44)⟩,⟨(R u57 Z1251 57),(R u121 Z2940 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1727,Z3445,Z1727,Z1727⟩,⟨(R u57 Z2074 57),Z3820,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z751,(R (R Z2642 u83 83) u113 113),Z4111,Z751⟩,⟨(R u92 (R u84 Z1435 84) 92),(R u121 Z3039 121),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z1785,Z3572,Z1785,Z1785⟩,⟨(R (R Z2193 u44 44) u59 59),Z3876,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2272,Z3945,(R u84 Z186 84)⟩,⟨Z815,(R u120 (R u84 Z2691 84) 120),Z815,Z815⟩,⟨Z1542,(R (R u127 (R Z3258 u111 111) 127) u128 128),Z1542,Z1542⟩,⟨(R u101 Z1889 101),Z3668,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z515,Z2353,(R u81 Z3994 81),Z515⟩,⟨(R u21 Z1082 21),(R (R u120 Z2910 120) u128 128),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1609,Z3341,Z1609,Z1609⟩,⟨Z2011,Z3749,Z2011,Z2011⟩⟩,⟨⟨(R Z642 u5 5),Z2541,Z4056,(R Z642 u5 5)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R u121 Z2975 121),(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R (R Z1314 u10 10) u28 28) u58 58)⟩,⟨Z1749,Z3488,Z1749,Z1749⟩,⟨Z2117,Z3835,Z2117,Z2117⟩⟩,⟨⟨Z778,Z2647,Z4125,Z778⟩,⟨(R u21 Z1449 21),(R Z3099 u128 128),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3602,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R Z2218 u111 111),Z3903,(R Z2218 u111 111),(R Z2218 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2252,(R u81 Z3921 81),(R u1 Z39 1)⟩,⟨Z789,(R u120 Z2674 120),Z4151,Z789⟩,⟨Z1501,(R u127 (R u121 Z3143 121) 127),Z1501,Z1501⟩,⟨(R Z1839 u44 44),Z3620,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R u37 Z2287 37),Z3964,(R (R (R Z352 u67 67) u69 69) u87 87)⟩,⟨Z822,(R u120 Z2791 120),Z822,Z822⟩,⟨Z1558,(R u64 Z3276 64),Z1558,Z1558⟩,⟨Z1931,Z3708,Z1931,Z1931⟩⟩,⟨⟨Z522,(R Z2406 u63 63),(R u81 Z4004 81),Z522⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u57 Z2928 57),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u92 Z1644 92),Z3408,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u120 Z2049 120),Z3763,(R u120 Z2049 120),(R u120 Z2049 120)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z2591 u82 82) u113 113),Z4069,(R Z692 u10 10)⟩,⟨(R (R Z1393 u83 83) u89 89),(R u121 Z2982 121),(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3524,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2165 u110 110),Z3863,(R Z2165 u110 110),(R Z2165 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2257,Z3930,(R u1 Z92 1)⟩,⟨Z796,(R u84 Z2682 84),Z796,Z796⟩,⟨Z1512,(R u64 Z3174 64),Z1512,Z1512⟩,⟨Z1865,Z3652,Z1865,Z1865⟩⟩,⟨⟨Z404,Z2336,Z3972,Z404⟩,⟨Z903,(R (R (R Z2830 u53 53) u56 56) u63 63),Z903,Z903⟩,⟨(R Z1577 u63 63),Z3317,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u37 Z1969 37),Z3715,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z2482 u110 110) u111 111) u128 128),Z4035,(R (R Z559 u67 67) u73 73)⟩,⟨(R u57 Z1242 57),(R u121 Z2933 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1723,Z3437,Z1723,Z1723⟩,⟨(R u120 Z2057 120),Z3776,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z703,(R Z2615 u59 59),Z4076,Z703⟩,⟨(R u92 (R u84 Z1429 84) 92),(R u127 (R u121 Z3036 121) 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z1773,Z3564,Z1773,Z1773⟩,⟨(R Z2169 u110 110),Z3871,(R Z2169 u110 110),(R Z2169 u110 110)⟩⟩⟩,⟨⟨⟨Z156,Z2263,Z3937,Z156⟩,⟨Z810,(R u120 (R u84 Z2686 84) 120),Z810,Z810⟩,⟨Z1519,(R (R Z3207 u110 110) u128 128),Z1519,Z1519⟩,⟨(R u37 Z1873 37),Z3663,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z504,Z2346,(R u81 Z3984 81),Z504⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2897 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u127 Z1598 127),Z3327,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u101 Z1996 101),Z3742,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R (R Z2487 u110 110) u128 128),Z4048,(R (R (R Z589 u10 10) u28 28) u44 44)⟩,⟨Z1288,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z1288,Z1288⟩,⟨Z1729,Z3449,Z1729,Z1729⟩,⟨(R u121 Z2093 121),Z3823,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z758,(R (R Z2643 u83 83) u113 113),Z4112,Z758⟩,⟨(R u92 (R u84 Z1437 84) 92),(R u121 Z3040 121),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z1796,Z3574,Z1796,Z1796⟩,⟨(R (R Z2194 u44 44) u59 59),Z3881,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z2273,Z3946,(R (R Z189 u66 66) u67 67)⟩,⟨Z816,(R u120 (R u84 Z2692 84) 120),Z816,Z816⟩,⟨Z1545,(R (R u127 Z3259 127) u128 128),Z1545,Z1545⟩,⟨(R u101 Z1891 101),Z3670,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z516,Z2383,(R u81 Z3996 81),Z516⟩,⟨(R u21 Z1140 21),(R (R u120 Z2911 120) u128 128),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u64 Z1616 64),Z3353,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2036 u56 56),Z3752,(R Z2036 u56 56),(R Z2036 u56 56)⟩⟩,⟨⟨(R Z644 u5 5),Z2551,Z4057,(R Z644 u5 5)⟩,⟨(R (R Z1339 u82 82) u89 89),(R u121 Z2977 121),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨Z1752,Z3498,Z1752,Z1752⟩,⟨(R (R (R Z2140 u10 10) u44 44) u58 58),Z3854,(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R (R Z2140 u10 10) u44 44) u58 58)⟩⟩,⟨⟨Z782,Z2649,Z4126,Z782⟩,⟨(R u21 Z1452 21),(R u57 Z3112 57),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3604,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R Z2219 u111 111),Z3908,(R Z2219 u111 111),(R Z2219 u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1881794 ok1881794)
