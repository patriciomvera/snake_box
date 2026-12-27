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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 105562780467216) (lf 548869) (lf 548869)) (lf 127005875314855) (lf 12101532530700077023240) (lf 1648378493627121710)) (node (node (lf 17043571204103) (lf 15771877406) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 14027432081) (lf 2039929)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 1116992775226982552) (lf 9150593986187843141784) (lf 3490073)) (node (node (lf 18144022470681) (lf 126458870415456) (lf 18144022470681) (lf 18144022470681)) (lf 4362592317) (lf 9003074085041038983332) (lf 3539287))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 745539) (lf 15906513073)) (node (node (lf 82209907429036952849072136) (lf 14227767331) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3691405331) (lf 14698569875) (lf 16846119099)) (node (node (lf 14563877015) (lf 125357211287616) (lf 14563877015) (lf 14563877015)) (lf 68723570860085) (lf 53332555767885) (lf 3326251)) (node (node (lf 106113677910173) (lf 16912449643) (lf 106113677910173) (lf 106113677910173)) (lf 46734412161093) (lf 9076870068535266164902) (lf 3375461))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 7315628109) (lf 2007267)) (node (node (lf 5704458259) (lf 12080971828) (lf 5704458259) (lf 5704458259)) (lf 34638307581975) (lf 1540282755446259734) (lf 16779231470)) (node (node (lf 981871590655615122) (lf 15435874371) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138589) (lf 12913153249393756454942) (lf 3375425)) (node (lf 8265006124671624773776) (lf 125908377182341) (lf 15638241449) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 136349911810076) (lf 92919001325701) (lf 92919001325701)) (lf 11879702695) (lf 16040714439) (lf 16712114357)) (node (node (lf 17044108140563) (lf 105565196386356) (lf 17044108140563) (lf 17044108140563)) (lf 16711688375) (lf 119311441666201) (lf 3260675)) (node (node (lf 52231030431759) (lf 117661971955796) (lf 52231030431759) (lf 52231030431759)) (lf 34638576148511) (lf 6913040483) (lf 3244363)) (node (lf 95119098552453) (lf 127008023060679) (lf 2056427) (lf 3277179)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 119311039013061) (lf 1958095)) (node (node (lf 96216999387271) (lf 1376419) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766697) (lf 8265082710607389065360) (lf 16712114393)) (node (node (lf 118207768879239) (lf 125356540198966) (lf 118207768879239) (lf 118207768879239)) (lf 8254906427) (lf 8255152219) (lf 3522847)) (node (node (lf 18144022437905) (lf 138553498501216) (lf 18144022437905) (lf 18144022437905)) (lf 12953559201) (lf 13208364209916567371846) (lf 3211615))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 1794253) (lf 130857723101360)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 1531274456545771588) (lf 8389615677)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311917) (lf 68725987057693) (lf 3375413)) (node (lf 106113677910161) (lf 55530236715013) (lf 57731273498697) (lf 3539301))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 15906480325) (lf 2023651)) (node (node (lf 1946361861) (lf 1597608) (lf 1946361861) (lf 1946361861)) (lf 1396149973036613654) (lf 1108004270019068054) (lf 16510730430)) (node (node (lf 1286173) (lf 16644595832) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 6510338081) (lf 3547567)) (node (lf 417827) (lf 8412670172895966150788) (lf 16712016073) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 11275583518) (lf 110512261177481) (lf 110512261177481)) (lf 11745419407) (lf 53331750412361) (lf 16443547861)) (node (node (lf 30238650343447) (lf 116560312827956) (lf 30238650343447) (lf 30238650343447)) (lf 12953493673) (lf 123709622493337) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 14227955796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12953575611) (lf 1876069) (lf 3391821)) (node (lf 99517413499013) (lf 118211393151111) (lf 13429788191944845393964) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 15771762704) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 8560262138234951729288) (lf 16040911023)) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (lf 12953460909) (lf 5704933395) (lf 8389615675)) (node (node (lf 6715326495144419672198) (lf 136351656640566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107355) (lf 6376087579) (lf 3326245)) (node (node (lf 35736342732825) (lf 136354743648356) (lf 35736342732825) (lf 35736342732825)) (lf 581699) (lf 13208364209366475784230) (lf 3318163))) (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 1925327) (lf 1007699)) (node (node (lf 417811) (lf 15435874339) (lf 417811) (lf 417811)) (lf 1482805) (lf 1098997070630109380) (lf 14020088513050138345532)) (node (node (lf 102815008792731) (lf 14227767363) (lf 102815008792731) (lf 102815008792731)) (lf 95507501207548606221221916) (lf 68725718491165) (lf 3408183)) (node (lf 123705863938201) (lf 117111747322053) (lf 128108608659657) (lf 3506535))) (node (node (node (lf 13745036271621) (lf 109961632350236) (lf 13745036271621) (lf 13745036271621)) (lf 12684992653) (lf 5436465223) (lf 2056403)) (node (node (lf 5704458245) (lf 15033761888) (lf 5704458245) (lf 5704458245)) (lf 16577388711) (lf 123709622509781) (lf 8389402689)) (node (node (lf 846764701413228684) (lf 117661166649416) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100905906333) (lf 123709622460577) (lf 3342663)) (node (lf 1466531) (lf 56630687899719) (lf 9150634525732254580904) (lf 3408249))) (node (node (node (lf 86321394720901) (lf 10603749406) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 53331750363153) (lf 16712130791)) (node (node (lf 47832447000599) (lf 126455917625396) (lf 47832447000599) (lf 47832447000599)) (lf 16711590057) (lf 136904298930377) (lf 3178761)) (node (node (lf 105014166282383) (lf 123159664394326) (lf 105014166282383) (lf 105014166282383)) (lf 12953575583) (lf 13134550210374361710628) (lf 3391829)) (node (lf 8412490009117514285188) (lf 8486466154191170060422) (lf 16980484301) (lf 3211649)))) (node (node (node (node (lf 873787397950718084) (lf 86871619387416) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637749925) (lf 630851) (lf 16040927441)) (node (node (lf 927837191354310790) (lf 1335363) (lf 927837191354310790) (lf 927837191354310790)) (lf 7084346957107568115856) (lf 14698586323) (lf 16980599003)) (node (node (lf 7896026205551422750854) (lf 109964048269376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845856923) (lf 53332555817045) (lf 3162411)) (node (node (lf 53330676293657) (lf 136354877866086) (lf 53330676293657) (lf 53330676293657)) (lf 1630403) (lf 9076870068535266394310) (lf 3490145))) (node (node (node (lf 10134560903) (lf 15771828248) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 1679437) (lf 679987)) (node (node (lf 14161240211) (lf 16643981347) (lf 14161240211) (lf 14161240211)) (lf 1098981675319574692) (lf 52232641372183) (lf 139105000128700)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 53332690001999) (lf 3391803)) (node (lf 123705863905425) (lf 117111478853765) (lf 15638257833) (lf 3342701))) (node (node (node (lf 92918464454791) (lf 125354795368476) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 7449731143) (lf 9224480056518695862450)) (node (node (lf 5704687645) (lf 1925288) (lf 5704687645) (lf 5704687645)) (lf 12282405017) (lf 123709622509769) (lf 3187075)) (node (node (lf 103364630364300) (lf 13422649416) (lf 103364630364300) (lf 103364630364300)) (lf 1564735) (lf 15101198496) (lf 3490121)) (node (lf 55528357404677) (lf 56630687883271) (lf 1007723) (lf 3506553))) (node (node (node (lf 112711552966797) (lf 117658348077086) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 15101206735) (lf 2023607)) (node (node (lf 47832447049751) (lf 138550545711156) (lf 47832447049751) (lf 47832447049751)) (lf 16711688345) (lf 9150593986187843240136) (lf 3277079)) (node (node (lf 855771900802187414) (lf 15772336214) (lf 855771900802187414) (lf 855771900802187414)) (lf 12819292319) (lf 9003074085041039229092) (lf 3359063)) (node (lf 56628540137479) (lf 57729796874249) (lf 139104127590573) (lf 10939924496))))) (node (node (node (node (node (lf 155655) (lf 9664225296) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 12101532530700077006856) (lf 1958119)) (node (node (lf 25840603766799) (lf 136350046027806) (lf 25840603766799) (lf 25840603766799)) (lf 11879702697) (lf 15101206729) (lf 25233924200)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (lf 1116998272919339160) (lf 9150593986187708924056) (lf 3522841)) (node (node (lf 18144022470673) (lf 15033262176) (lf 18144022470673) (lf 18144022470673)) (lf 11806208975238779502624) (lf 1892455) (lf 3178845))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 12175328519692063703106) (lf 130857723298000)) (node (node (lf 97317584773257) (lf 14228414548) (lf 97317584773257) (lf 97317584773257)) (lf 92484965266054652776169490) (lf 1744981) (lf 2072701)) (node (node (lf 972865490711134344) (lf 126456722931776) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738221977645) (lf 68725987057749) (lf 3211569)) (node (node (lf 123705863954589) (lf 16913358972) (lf 123705863954589) (lf 123705863954589)) (lf 55530505183301) (lf 9076870067985174806694) (lf 3391845))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 100344827939109294114897932) (lf 2007251)) (node (node (lf 3557007379) (lf 12215189558) (lf 3557007379) (lf 3557007379)) (lf 1396149973036711974) (lf 12617996332616565440534) (lf 137455464202430)) (node (node (lf 981886983952629915) (lf 15436636262) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472885) (lf 1843297) (lf 3408193)) (node (lf 1335331) (lf 7822338331541218279556) (lf 136904835899593) (lf 3309935))) (node (node (node (lf 110511187370117) (lf 138548935098396) (lf 110511187370117) (lf 110511187370117)) (lf 12819243183) (lf 13893165199) (lf 16980549861)) (node (node (lf 30238247673875) (lf 12080144436) (lf 30238247673875) (lf 30238247673875)) (lf 12282306713) (lf 136903762043033) (lf 3293443)) (node (node (lf 86440483642843358226989070) (lf 123159530176596) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 34638307647519) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 125905692598437) (lf 118210990497927) (lf 1941613) (lf 3309947)))) (node (node (node (node (lf 1335429) (lf 117657408552976) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 119311039013001) (lf 1958063)) (node (node (lf 113809185431687) (lf 12080021539) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 1728595) (lf 1121531563521933528)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 8254873627) (lf 6241869851) (lf 3178789)) (node (node (lf 35736342749209) (lf 126459138850916) (lf 35736342749209) (lf 35736342749209)) (lf 869299194305052832) (lf 13208364209916567371814) (lf 3244383))) (node (node (node (lf 2617319431) (lf 109961363914776) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 1925325) (lf 130857454665904)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550856883) (lf 1098997070630109380) (lf 8389501021)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311901) (lf 68725718556749) (lf 3391797)) (node (lf 123705863954577) (lf 55531042086981) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 12684992677) (lf 13758931085) (lf 2023635)) (node (node (lf 3557007385) (lf 13423149128) (lf 3557007385) (lf 3557007385)) (lf 11437260579116744491030) (lf 9076770979996205891734) (lf 137455464202430)) (node (node (lf 6241361947) (lf 16912449603) (lf 6241361947) (lf 6241361947)) (lf 103915996946589) (lf 6510321745) (lf 3178821)) (node (lf 811043) (lf 1630279) (lf 16712016041) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 98966650126366) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 44535523123217) (lf 16443547829)) (node (node (lf 47830836387863) (lf 117659824472116) (lf 47830836387863) (lf 47830836387863)) (lf 12953493657) (lf 136903762026697) (lf 3547567)) (node (node (lf 88521357615255) (lf 15772319828) (lf 88521357615255) (lf 88521357615255)) (lf 12953575607) (lf 55531981545509) (lf 3539277)) (node (lf 125906229502117) (lf 127008023044231) (lf 16980484325) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 11342766217) (lf 8560262142083443769480) (lf 16040714415)) (node (node (lf 113810124955783) (lf 12885426211) (lf 113810124955783) (lf 113810124955783)) (lf 12953460905) (lf 6107619411) (lf 8255135803)) (node (node (lf 7895918115861830975622) (lf 138550679928886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325107) (lf 14698569883) (lf 3211559)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 680003) (lf 131407277777095) (lf 3342687))) (node (node (node (lf 4765048839) (lf 125354526933016) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 1794243) (lf 1007667)) (node (node (lf 679955) (lf 15436374118) (lf 679955) (lf 679955)) (lf 3557187621) (lf 134154714497220) (lf 139105067180221)) (node (node (lf 120407194837147) (lf 14228676692) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 105181121531399715726917660) (lf 3473719)) (node (lf 106113677893777) (lf 125907840344261) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 40133852209157) (lf 116558702215196) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 6376005711) (lf 2056371)) (node (node (lf 5704687641) (lf 15302197348) (lf 5704687641) (lf 5704687641)) (lf 9076653868811560468630) (lf 119311441764553) (lf 8120967233)) (node (node (lf 87971467575436) (lf 123158724870216) (lf 87971467575436) (lf 87971467575436)) (lf 7084401006900703232156) (lf 15101264080) (lf 3375433)) (node (lf 1859747) (lf 47833655336967) (lf 893035) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 16712130775)) (node (node (lf 30238650327059) (lf 12080472116) (lf 30238650327059) (lf 30238650327059)) (lf 16711590041) (lf 123709622395033) (lf 3457297)) (node (node (lf 105014032031887) (lf 125358687682646) (lf 105014032031887) (lf 105014032031887)) (lf 12819325111) (lf 130307766132933) (lf 3473749)) (node (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 16980484269) (lf 3309953)))) (node (node (node (node (lf 73733) (lf 10200834072) (lf 73733) (lf 73733)) (lf 11879653513) (lf 745549) (lf 16040927409)) (node (node (lf 9346855575561) (lf 1597603) (lf 9346855575561) (lf 9346855575561)) (lf 1466419) (lf 14295916691) (lf 16980598971)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 68725987057755) (lf 3244331)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 9076870068535266394278) (lf 3514795))) (node (node (node (lf 13355786375) (lf 136349643374616) (lf 13355786375) (lf 13355786375)) (lf 3288703013) (lf 6241787981) (lf 1666398938913718322)) (node (node (lf 945853788618670227) (lf 16644333688) (lf 945853788618670227) (lf 945853788618670227)) (lf 1499191) (lf 1540282755446358086) (lf 139105000063164)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021045) (lf 53332690001951) (lf 3178813)) (node (lf 123708011454617) (lf 125907571875973) (lf 136904835915945) (lf 3162479))) (node (node (node (lf 92919001325703) (lf 126454307012636) (lf 92919001325703) (lf 92919001325703)) (lf 4228243495) (lf 7449862223) (lf 16980582645)) (node (node (lf 5704687621) (lf 16644374648) (lf 5704687621) (lf 5704687621)) (lf 16711606453) (lf 136904298930391) (lf 3195139)) (node (node (lf 103364831715468) (lf 15772221512) (lf 103364831715468) (lf 103364831715468)) (lf 35738356244535) (lf 123709555343520) (lf 3539273)) (node (lf 55528894275589) (lf 98531217785703672605851654) (lf 1941739) (lf 3539321))) (node (node (node (lf 918828891648401540) (lf 123155906297886) (lf 918828891648401540) (lf 918828891648401540)) (lf 1369129474381430828) (lf 14027448465) (lf 16577781975)) (node (node (lf 47832446984199) (lf 105565330604086) (lf 47832446984199) (lf 47832446984199)) (lf 16711491737) (lf 8265118743802991411352) (lf 3375385)) (node (node (lf 855771900802154638) (lf 136353804124246) (lf 855771900802154638) (lf 855771900802154638)) (lf 12819226783) (lf 8707908163813707907236) (lf 3408215)) (node (lf 10846928735012479320070) (lf 12101532530700077023300) (lf 139104127393965) (lf 11275468816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087408144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 114912455614661) (lf 16040911055)) (node (node (lf 43432789811215) (lf 138549069316126) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 123709085524113) (lf 16712130777)) (node (node (lf 87421443301511) (lf 117659958689846) (lf 87421443301511) (lf 87421443301511)) (lf 1531963) (lf 1794139) (lf 3244315)) (node (node (lf 35736342749213) (lf 15772418144) (lf 35736342749213) (lf 35736342749213)) (lf 12953575613) (lf 57731273252903) (lf 3277149))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 1695949) (lf 130857723297968)) (node (node (lf 6493974569610265067656) (lf 14362001443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 6241820755) (lf 8389615725)) (node (node (lf 1269787) (lf 12885778496) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 53332555767837) (lf 3309873)) (node (node (lf 106113677910169) (lf 138555109113976) (lf 106113677910169) (lf 106113677910169)) (lf 55531042054213) (lf 1908841) (lf 3457381))) (node (node (node (lf 13355901063) (lf 11275567132) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 14027432133) (lf 2007219)) (node (node (lf 5704491027) (lf 12886278208) (lf 5704491027) (lf 5704491027)) (lf 1396149973036711958) (lf 1108004270019068102) (lf 16779231422)) (node (node (lf 981886983818403986) (lf 1925187) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557073053) (lf 6510338141) (lf 3440961)) (node (lf 303139) (lf 8412634141899923931268) (lf 136904835899561) (lf 3342703))) (node (node (node (lf 110512261111941) (lf 10603487262) (lf 110512261111941) (lf 110512261111941)) (lf 16040468655) (lf 1071971074416623758) (lf 16980549845)) (node (node (lf 47830433718291) (lf 13087703092) (lf 47830433718291) (lf 47830433718291)) (lf 16711606441) (lf 123709622493385) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 125358553464916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11732417495893935505438) (lf 15504023779) (lf 3293515)) (node (lf 125906229469349) (lf 127007083520135) (lf 68726792429645) (lf 3342715)))) (node (node (node (node (lf 1597573) (lf 123154966773776) (lf 1597573) (lf 1597573)) (lf 11342766245) (lf 8560262142083443769540) (lf 16040714415)) (node (node (lf 96217938927759) (lf 12080930868) (lf 96217938927759) (lf 96217938927759)) (lf 11879686313) (lf 5839167571) (lf 2056315)) (node (node (lf 118208171532435) (lf 12214689846) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 6376087635) (lf 3227941)) (node (node (lf 53328528793625) (lf 15301697636) (lf 53328528793625) (lf 53328528793625)) (lf 1597507) (lf 13208337187768711561254) (lf 3277151))) (node (node (node (lf 4764803079) (lf 116558433779736) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 1695939) (lf 129757943038128)) (node (node (lf 7674638256168252833928) (lf 15301640227) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 118761551708356) (lf 8389500989)) (node (node (lf 10404369013426366930962) (lf 13422362691) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570810925) (lf 51132995575837) (lf 3522869)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3408231))) (node (node (node (lf 40133315338247) (lf 10469531676) (lf 40133315338247) (lf 40133315338247)) (lf 11611185293) (lf 15906480269) (lf 2023603)) (node (node (lf 5704491033) (lf 14228455508) (lf 5704491033) (lf 5704491033)) (lf 12819292327) (lf 1108004270018969750) (lf 8389599329)) (node (node (lf 103914654638235) (lf 16913031292) (lf 103914654638235) (lf 103914654638235)) (lf 139100905971885) (lf 6510321697) (lf 3342661)) (node (lf 1351843) (lf 47834058006599) (lf 15638012073) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 100066161770526) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226767) (lf 44535388905489) (lf 16443416757)) (node (node (lf 30238247673863) (lf 123157382692916) (lf 30238247673863) (lf 30238247673863)) (lf 16711688373) (lf 119311307448473) (lf 3383707)) (node (node (lf 88521357615247) (lf 136353669906516) (lf 88521357615247) (lf 88521357615247)) (lf 106115691307167) (lf 13134568226422340206660) (lf 3293521)) (node (lf 125906229436549) (lf 7896134315035445444742) (lf 15906676941) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 138548129792016) (lf 1335443) (lf 1335443)) (lf 11879653541) (lf 8560262142083443753096) (lf 16040960209)) (node (node (lf 783713206245908614) (lf 12886237248) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879653521) (lf 5839151123) (lf 13946297033705294348346)) (node (node (lf 7896026205551489900690) (lf 12885450816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12819325083) (lf 16846119067) (lf 3260711)) (node (node (lf 35736342700049) (lf 15435915366) (lf 35736342700049) (lf 35736342700049)) (lf 811075) (lf 128108608413863) (lf 3375457))) (node (node (node (lf 79187223900077411688054791) (lf 126454038577176) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1532067) (lf 1925339) (lf 811091)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 4094074917) (lf 134154915848388) (lf 139105000128748)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 123705863938193) (lf 112713432342661) (lf 16712016103) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 7449747535) (lf 1859795)) (node (node (lf 3557007365) (lf 15436415078) (lf 3557007365) (lf 3557007365)) (lf 12953510069) (lf 136903762043093) (lf 211114554818624)) (node (node (lf 103364831715482) (lf 125357748158536) (lf 103364831715482) (lf 103364831715482)) (lf 9298023808194401697964) (lf 123709555343520) (lf 3408201)) (node (lf 1351717) (lf 56629748359175) (lf 909419) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 109961766567966) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 123709085573321) (lf 2023655)) (node (node (lf 47832446984211) (lf 15772057652) (lf 47832446984211) (lf 47832446984211)) (lf 12953395353) (lf 136904298930329) (lf 3178773)) (node (node (lf 105014031999119) (lf 126458199326806) (lf 105014031999119) (lf 105014031999119)) (lf 12819325087) (lf 130307497435301) (lf 3490133)) (node (lf 1368103) (lf 1646665) (lf 15906480301) (lf 83572547584016)))) (node (node (node (node (lf 303109) (lf 10939990040) (lf 303109) (lf 303109)) (lf 15637815465) (lf 647235) (lf 16040730801)) (node (node (lf 26939175854089) (lf 13422362659) (lf 26939175854089) (lf 26939175854089)) (lf 3691421747) (lf 14698602707) (lf 2056411)) (node (node (lf 1261025489527685128) (lf 117660629778496) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1548349) (lf 68725718605909) (lf 3260715)) (node (node (lf 88521357631641) (lf 16643981419) (lf 88521357631641) (lf 88521357631641)) (lf 1859779) (lf 8781695141208057757862) (lf 3539297))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 6241755205) (lf 2023669)) (node (node (lf 1946361875) (lf 16912449571) (lf 1946361875) (lf 1946361875)) (lf 34638307680295) (lf 1540282755446358038) (lf 1139548161054703804)) (node (node (lf 120409073901723) (lf 15301640259) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 52232909938719) (lf 3277119)) (node (lf 123708011454609) (lf 125908377247941) (lf 16712016101) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 10469859356) (lf 110512261111943) (lf 110512261111943)) (lf 7449468967) (lf 14027448519) (lf 16712114405)) (node (node (lf 10182836931263069306884) (lf 16912810108) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 12953510057) (lf 123709622509721) (lf 3227907)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 123709555343520) (lf 3162443)) (node (lf 10773132750418740527108) (lf 118211393167559) (lf 1958123) (lf 3187075))) (node (node (node (lf 918828892453707908) (lf 125354929586206) (lf 918828892453707908) (lf 918828892453707908)) (lf 1369121227842879504) (lf 14027432137) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 12214362166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 864791196094234776) (lf 9150593986187843240088) (lf 3408153)) (node (node (lf 855771350710796430) (lf 138552827412566) (lf 855771350710796430) (lf 855771350710796430)) (lf 7084410014100092207262) (lf 9003056068993060733092) (lf 3473751)) (node (lf 10847144907794593103878) (lf 12101424440460528091144) (lf 9298226494919463764140) (lf 98965710602256))))) (node (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 110514274869385) (lf 16040911023)) (node (node (lf 87420906365063) (lf 1376291) (lf 87420906365063) (lf 87420906365063)) (lf 12953460911) (lf 15101206673) (lf 16712114409)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 4228358203) (lf 6376104027) (lf 3490079)) (node (node (lf 53328528793629) (lf 136354475212896) (lf 53328528793629) (lf 53328528793629)) (lf 12953575585) (lf 56631493189671) (lf 3342685))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 1679555) (lf 1071986469257216176)) (node (node (lf 7674638247921714299016) (lf 14362632278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 6241820741) (lf 8389615709)) (node (node (lf 17044376608787) (lf 15772155968) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311925) (lf 68725987057741) (lf 3309875)) (node (lf 123705863954585) (lf 46734143692805) (lf 66527500755045) (lf 3506533))) (node (node (node (lf 13356032135) (lf 98966515908636) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 15906513101) (lf 2056439)) (node (node (lf 5704687635) (lf 1376323) (lf 5704687635) (lf 5704687635)) (lf 1396146124410372118) (lf 972895731106496662) (lf 16779165886)) (node (node (lf 981886983952621714) (lf 16643981379) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472877) (lf 53332690051105) (lf 3522881)) (node (lf 319523) (lf 8412670170696942895236) (lf 128108474212521) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 10940039198) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 1712209) (lf 16980549813)) (node (node (lf 17044108140551) (lf 109963242962996) (lf 17044108140551) (lf 17044108140551)) (lf 16711606425) (lf 136904298930389) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 126458065109076) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691405471) (lf 8634112179769926238370) (lf 3342667)) (node (lf 125905424130181) (lf 127008023109831) (lf 68726792429613) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 8560226109437932765320) (lf 16040911055)) (node (node (lf 113810124972175) (lf 12214255651) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766673) (lf 6107603027) (lf 8389615707)) (node (node (lf 118208171532423) (lf 15772074038) (lf 118208171532423) (lf 118208171532423)) (lf 12819341499) (lf 8255168603) (lf 3309861)) (node (node (lf 53330676293663) (lf 15772450916) (lf 53330676293663) (lf 53330676293663)) (lf 565315) (lf 13208364209916567142438) (lf 3293535))) (node (node (node (lf 2617434119) (lf 117657945423896) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 1794255) (lf 1007715)) (node (node (lf 188435) (lf 15302156388) (lf 188435) (lf 188435)) (lf 6863008549520194945170) (lf 134154915848402) (lf 8389369917)) (node (node (lf 87421711769747) (lf 13423370312) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 68725718556701) (lf 3359031)) (node (lf 106113677893785) (lf 97926681079912863791333380) (lf 15638257893) (lf 3457383))) (node (node (node (lf 40133852209159) (lf 13087506460) (lf 40133852209159) (lf 40133852209159)) (lf 15906218149) (lf 1695823) (lf 2056419)) (node (node (lf 3556974597) (lf 14362673238) (lf 3556974597) (lf 3556974597)) (lf 12282290327) (lf 1108003719927611542) (lf 8389599297)) (node (node (lf 103914386186381) (lf 116561655005256) (lf 103914386186381) (lf 103914386186381)) (lf 139100905971869) (lf 12986944728738600452128) (lf 3227975)) (node (lf 1368227) (lf 56630151028807) (lf 136904835670185) (lf 3375481))) (node (node (node (lf 42333143965709) (lf 105563719991326) (lf 42333143965709) (lf 42333143965709)) (lf 16040583343) (lf 53331750395921) (lf 2040055)) (node (node (lf 47830433718279) (lf 125356405981236) (lf 47830433718279) (lf 47830433718279)) (lf 12148088985) (lf 136903762026649) (lf 3457287)) (node (node (lf 105014166282395) (lf 138552693194836) (lf 105014166282395) (lf 105014166282395)) (lf 12953575599) (lf 13134568226422340206628) (lf 3375445)) (node (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 15906676909) (lf 3178881)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 11342749833) (lf 647245) (lf 16040960177)) (node (node (lf 927837190414786694) (lf 1597475) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460881) (lf 14430150867) (lf 2072827)) (node (node (lf 7896026205551489900678) (lf 13087801408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824091) (lf 137453652033690) (lf 3309863)) (node (node (lf 53328528744465) (lf 15772467302) (lf 53328528744465) (lf 53328528744465)) (lf 1614019) (lf 131407143297191) (lf 3408225))) (node (node (node (lf 9597689991) (lf 10201423896) (lf 9597689991) (lf 9597689991)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 811059)) (node (node (lf 12013756563) (lf 1925283) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 1761367) (lf 1139548161054703804)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 53332690034775) (lf 3522871)) (node (lf 123708011454621) (lf 125908377215173) (lf 15638257865) (lf 3244397))) (node (node (node (lf 9740205138888510980100) (lf 123155772080156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8707709976289488437388) (lf 6375989319) (lf 1859763)) (node (node (lf 5704491013) (lf 1376363) (lf 5704491013) (lf 5704491013)) (lf 12282405033) (lf 119311441764505) (lf 3162371)) (node (node (lf 846764701413228684) (lf 126457259802696) (lf 846764701413228684) (lf 846764701413228684)) (lf 9298010295745849426076) (lf 15101264032) (lf 3457353)) (node (lf 55528894341157) (lf 56630687948871) (lf 876643) (lf 3473785))) (node (node (node (lf 112710479093893) (lf 116558836432926) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622097) (lf 14027448521) (lf 2023639)) (node (node (lf 47830836371463) (lf 136351522422836) (lf 47830836371463) (lf 47830836371463)) (lf 16711688361) (lf 136903761928345) (lf 3195157)) (node (node (lf 720663361889681550) (lf 14362173526) (lf 720663361889681550) (lf 720663361889681550)) (lf 12819292335) (lf 9003074085041039229124) (lf 3539285)) (node (lf 56628540203047) (lf 40136939708425) (lf 139104127590605) (lf 85771570872336)))) (node (node (node (node (lf 565253) (lf 11275534360) (lf 565253) (lf 565253)) (lf 15637749897) (lf 745551) (lf 15906709713)) (node (node (lf 44531361898505) (lf 13423108168) (lf 44531361898505) (lf 44531361898505)) (lf 3959873587) (lf 14430134419) (lf 2056379)) (node (node (lf 10805780631) (lf 123158187999296) (lf 10805780631) (lf 10805780631)) (lf 68723839311931) (lf 51133398294557) (lf 3309867)) (node (node (lf 88521357631633) (lf 16644923512) (lf 88521357631633) (lf 88521357631633)) (lf 1613893) (lf 9076843046387410583718) (lf 3342691))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 7315497029) (lf 2056437)) (node (node (lf 3556974611) (lf 16912769148) (lf 3556974611) (lf 3556974611)) (lf 30239992635415) (lf 1540278906820018198) (lf 139104597409980)) (node (node (lf 837756402579759250) (lf 15302418532) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138605) (lf 52232641437727) (lf 3350935)) (node (lf 7084274890716363292816) (lf 125907840311429) (lf 15638241481) (lf 3244399))) (node (node (node (lf 92918464454789) (lf 15771861020) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 16040730831) (lf 16712114389)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 12953510041) (lf 136903762043081) (lf 3252619)) (node (node (lf 52231030448159) (lf 138551887888456) (lf 52231030448159) (lf 52231030448159)) (lf 35738356211743) (lf 1859683) (lf 3195211)) (node (lf 10773348923200854310916) (lf 113812943986823) (lf 1925347) (lf 3219847))) (node (node (node (lf 1171471) (lf 126454441230366) (lf 1171471) (lf 1171471)) (lf 106114751783081) (lf 15101206733) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 13087719478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116998272919437464) (lf 9150562459341049888920) (lf 3473689)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 1581121) (lf 9003074083391570215076) (lf 3490135)) (node (lf 127005338443943) (lf 12101532526851584983048) (lf 1957999) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea34ac5d90d29 0x12f24d3c3d70a72 0x9340a849a9891a 0xdbc11b41518496) (w 0x1fac3d1424d86d2 0x1bb43bc84c09357 0x14ec4d6c11d0df6 0x26c6225807a935f)) (q (w 0x1aee35f863f0d75 0x131235fc53b0981 0x1fb43bc49b38cee 0x1cba4dbc753136b) (w 0x26ee37d89b98fda 0xb4a4dec7eb0fd1 0x8dc1bb86c304d6 0x26fe35d833d06a2))) (q (q (w 0x15ee2bd86410b01 0x1b5c36c870b03bd 0x22c0534581800a 0xdf203ec43700fa) (w 0x22e36086c70cf2 0x29e32586510d81 0x12644e0c665095d 0x56c18881469387)) (q (w 0x26d437d49c582a6 0x15408e84bd138f 0x272e31c84bc9393 0x12b625a86430959) (w 0x199435a8651095d 0x273614e82c4896b 0x1a5c35a49cf81f2 0x13224e9c66513a3)))) (q (q (q (w 0x85c15c49d58cee 0x276607c84be93af 0x192c26649db891a 0x3ac35f44c7898e) (w 0x99c1668208899b 0x1c563e087148d7f 0x277649482fb1189 0x23ba4efc65b13a1)) (q (w 0x25924f0c8f90bd6 0x26924f1c96f0bd6 0x1ad24f2c6610cce 0xbac46249e78c8e) (w 0xdb411b49e985de 0x15842c4436786ce 0x2464275891a86db 0x13dc4a749eb9252))) (q (q (w 0x13b44b649ed89de 0x20b24f6c9ed12ba 0x27b441d882b09d6 0x13dc27a895293db) (w 0x261c279895c93df 0x13c441849ef93de 0x27be4f7883b1056 0x23024f8c6970d71)) (q (w 0x27d647b89f385f6 0x27de3bc87ed0edd 0x27724fcc7eb0e85 0x17ac4e949fb85f2) (w 0x27f646688dd11a6 0x27ec4ffc2f511b5 0x69443d49dd93ba 0x120c2a949fb8376))))) (q (q (q (q (w 0x233427488d09403 0x281633389f09407 0x1f2431d4a078686 0x196c34547c98dda) (w 0x282e32f868a9413 0x236a506c1ad0aad 0x1ae2507c2ef05e6 0x8da508c697069a)) (q (w 0x13b44b14a1386f6 0x13a44a74a1592a6 0x25c250aca1509e6 0x254250bc95309c2) (w 0x285e50b84dd09e6 0x1df250cc3710d89 0x1ca250dc7af0f8e 0x1fac3b84a1d9372))) (q (q (w 0x2464276891a943f 0x231417188fa9443 0xb7c17a88c29447 0x2092511ca23144b) (w 0x208c40f8a2785ba 0x1e6c3cc4a299446 0x209417b883a8f33 0x2092515c9dd103e)) (q (w 0x28b64f4881f05d2 0x28be48c84f3123d 0x1ada518ca0f13e9 0x19b42574a338d2e) (w 0x28de2d3897e946b 0x1d0251cc1af107d 0x142c2a74a3b9372 0xa2411b450b8a22)))) (q (q (q (w 0x144617a88448513 0xbd44344a3d9096 0x228c4b5824c947f 0x290e1d884ac9483) (w 0x1572522c19d02ed 0x13cc42b4a478906 0x196c47c4a4990a2 0x17ac35d4a4b8cc2)) (q (w 0x196c332896c949b 0x238417a88c0949f 0x19944744a5193d2 0x1e443b24a538cce) (w 0x295611284230e3e 0x177452bc60b046d 0x189452cc337068e 0xf8c00c4a5b8d6e))) (q (q (w 0x297e33286b894bb 0x298633383430d71 0x1c82531c31d0d71 0x5ea390c2250dce) (w 0x199c35c4a6586e2 0xb8c46f4a67869e 0xb644614a699182 0x2122534ca6905de)) (q (w 0x104a535c84505c6 0x1caa536c411088a 0x252400c472b8fd6 0xb8c48649499176) (w 0xbec488490d91ae 0x17c435d4a6f85c6 0x1e943e3877294e3 0xdce1b9823694e7)))))) (q (q (q (q (q (w 0x1dd2504c66f1411 0x6ec47047758f36 0xe6452e4a7591da 0x25c40dd891c94bb) (w 0x6c40d7891e94ef 0x6c40ce887a94f3 0x1f4e3ea87d294f7 0x1eaa3eac1a70aad)) (q (w 0x1a6428b4a7d8fda 0x1c7e38f822494ff 0x156a540c66513e1 0x11243114a83834e) (w 0x26fc32286b4950b 0x128409a85168c8b 0x1bb43d58588826b 0x17cc146862c8943))) (q (q (w 0x26fe0d68a648f57 0x62532c63f0d89 0x233a439c86710e6 0xbcc4744a8785f6) (w 0x27e43f44a89905a 0x27e61db857c8fd3 0x207a350c6a10cb1 0x1a2a545c82305ca)) (q (w 0x63c40c4a8d89d6 0x2a4634b86c0951f 0x1c6c549c7cd0db9 0xd3411b4a95800a) (w 0x2a4c3b0434d8676 0xada549c423000a 0x4cc28b4a97853a 0x2a6e14e82c29533)))) (q (q (q (w 0x2a7619e8351046d 0x2ea372c6e70dc9 0x18d42b646e78552 0x1ba43b887a30952) (w 0x1e8e12582368dd3 0x1cd454fc79b0efd 0x2a8e34c86589543 0x2462552c63f0d81)) (q (w 0x233a553c921074a 0x123425d4aa985ee 0x11742fa84369557 0x2ab61cc862b0c4a) (w 0x99c1038237041e 0x1b242f0869d0d3e 0x11c0e786710d82 0x1b222cac5970b2a))) (q (q (w 0x92431142cd859a 0xb342ca42498c56 0x1a2a166c5970ce2 0x13022cac65f09aa) (w 0x9242fe4aaf9542 0x1a7c11b4ab18c46 0x2ad655082c69567 0x2ade078829d0982)) (q (w 0x21324d7c0eb135d 0x1d6255cc803033e 0x1bac3814abb8f36 0x2af61d284a88e07) (w 0x1255fc0cd108d 0x15da36ec6df0dba 0x9841c546df8cba 0x111c2fe4ac184ce))))) (q (q (q (q (w 0x5e2561c6250c56 0x12743504ac58262 0x239c1d288ee8d43 0x24241d28900958f) (w 0x1cde37587369593 0x55a565c1ff046d 0x1bac39641578262 0x1cb654a82248dd7)) (q (w 0x196254ac2f71181 0x892156c69f055a 0x1d84211471b8e36 0xcce19982368ec3) (w 0x2b361a58339046d 0x2a62567c9271096 0x1a743604ad18d3a 0x2b564d5875495a7))) (q (q (w 0x1bfc3abc7c70ead 0x2afe0698abe95af 0x1fea05bc0b7055d 0x17e42bc42af80aa) (w 0x6640c9884a95b3 0x1b6436b800495b7 0x1b664e384be8daf 0xa744e3cab5097d)) (q (w 0xdac3614ab581e2 0x2ace2f08ab295bb 0x26ba56fc2011189 0xd7c16449af831a) (w 0x2b8e34b86c295c3 0x21b2572c3590591 0xe7c1fe4ae781d6 0x15f2575c4b315d3)))) (q (q (q (w 0x18e425f4aed8782 0x1bb439782c695df 0x2a603980a88ddb 0x1b2a397cad70239) (w 0x2b7c47d4ad786ea 0x2bc6099815495bf 0x2b5a579c4970991 0x9a404b4ad78d3e)) (q (w 0xcbe197884a84d3 0xb2c57acaa1097d 0xcce19f83328597 0x15e257bc4ef1415) (w 0x155257cc57d0892 0x125c258455588ba 0x1fb63f687a095f7 0x2bf631584470c49))) (q (q (w 0x44e00a80110225 0x2bfe25f86350b11 0x4ae094812b14a9 0x1b12580c49d0989) (w 0x268c1994b0386d6 0x1e6c3d84b058686 0xcd41a28236960f 0x1d665838758866b)) (q (w 0x1632583c7eb0f59 0x26dc1ff4b098c6a 0x1e6c3d8858c9617 0x12fc165877f0c6e) (w 0x1dfe539856c8597 0x1dc23d7c7c70f5d 0x11e42ad4771960e 0x29ce2e4894e8f63))))))) (q (q (q (q (q (q (w 0x1cb2583c0830255 0x4a409380810106 0x49e0c1816502d2 0x1e92094c5ff0d81) (w 0x2c2425f47a58f8e 0x13044da87ce9613 0x2c3e1e5858c961b 0x2bca588c1310635)) (q (w 0x17ac35b4af389a2 0x15c43f687789627 0x15841e883a5097e 0x16fc241862a8ef3) (w 0x1b9637280048fdb 0x163a58ac6750b35 0xddc1b94b1787a2 0x2c662b0858a86e7))) (q (q (w 0x46600480070231 0x2b23a3c7490e8d 0x15842c64b1b890e 0x119258fc3d1163b) (w 0x2acc3614b21811e 0x45c00781149647 0xd1c19b8236822b 0x2c962b28598822f)) (q (w 0x2aca384c7490e11 0x1d2636486c50c16 0xb14593c3590d89 0x2cae319868d1653) (w 0x2b5c509ca130e91 0x244a56bc6750c06 0x15fa596c88501f2 0x1b12597c6b50c9e)))) (q (q (q (w 0x2cc6559823706ea 0x1b1e36386470d91 0x1b264af83a51325 0x9a24d8c0251361) (w 0xe641f9403f807e 0xfbe1cc83ee84d3 0xfb21f9c39d0acd 0xe5c1e443ed8732)) (q (w 0xf0e1cb83c28793 0xf1a1e2c3970789 0x73c10343c7872e 0x8260e78208840f) (w 0x17f21f8c39907e1 0x7340f845678bb6 0x7be0e681ee83e3 0x1afa0f9c1cd03e5))) (q (q (w 0x19cc2ca45fd839e 0x2de18b80b68b2b 0x7ea18bc5d30bd1 0x71c0fe41fb838e) (w 0xa8e0e482a283fb 0xf6a1d7c38f075d 0x7140ee43db8722 0x17a62ea860083bb)) (q (w 0x158a1d6c38f0759 0x7140ef45638bae 0x18063338a1083bf 0x27e235fc895159d) (w 0x198c56c49f98cd2 0x2b3e3348aec9423 0x2b8256cc5a9163d 0x198c5974ae181f2))))) (q (q (q (q (w 0x8b61168aac95db 0x1f2322c6970c89 0x7142c0407d8026 0x1b8e37180048b03) (w 0x1236dc6db0009 0x1bbc01a40058dc2 0x1b8638c8224806b 0xa8a112c71d0449)) (q (w 0x1ce418642a38e4e 0x1bbe3ae8422861b 0x108a38cc75f0845 0x1d94211471d8ec6) (w 0x108e3b384228e4f 0x110a39cc7690885 0x1e7c2b144438ed6 0x18ee3e5863a8ac7))) (q (q (w 0x1a523aec7e10d29 0x1f8c34a475f8fca 0xc363f5830c8d2b 0x18ea39cc7eb0e71) (w 0x1f1c379463b8fd6 0xd63e380348de7 0x1c1a380c79b0e01 0x1f743dd47078f36)) (q (w 0x1b863ee86e08ec7 0x1bda377c7dd0ddd 0x1f7c36d46f78fbe 0x1c663ef87188db7) (w 0x1d3a386c7cd0e19 0x1f04002474f8f9a 0x8963e08224800b 0x1db238ec7c10e39)))) (q (q (q (w 0x1e443c747658f22 0x1b8e3c886e28ecf 0x1c42393c7910e4d 0x10b400c47118e7e) (w 0xe6e1cd8018885b 0x621cbc3970031 0xe3400c473f912e 0xe661cc8018871b)) (q (w 0x621cec39d0031 0x10cc00c4427884e 0x1da646480188867 0x623b5c93f0031) (w 0x24cc00c476d925e 0x1e4648b80188f1f 0x623cdc94d0031 0x23fc00c479f926e))) (q (q (w 0x1f064a180188f77 0x623e3c8290031 0x239400c47cb9276 0x1f7640280188f9b) (w 0x10da00cc84f0031 0x226c21b4017802e 0x3600684368fbf 0x1f7a009c013086d)) (q (w 0x74c1f94437916e 0x2de0e880b687e7 0xe3239fc1c30e7d 0x74c1ce438d9132) (w 0x158e0e58562873b 0x1daa3b4c8890ed1 0x227c3b6476b915e 0x1e3e451878e8edb)))))) (q (q (q (q (q (w 0x1e6a3c8c8950f21 0x229c3cf479b917e 0x1eee44887ba8f3f 0x1f1a3e0c8b30f81) (w 0x22ac3e547c7903a 0x1f3644687cc8f97 0x623eec7f90fb9 0x19e432240199086)) (q (w 0x1f6003807c8c8b 0xe0a3bcc5a90ef1 0x1f7e1af89cf1476 0x12b424d83b90735) (w 0x218a3f0c665095e 0x10523f1c325064e 0x1f9624185bf076e 0x3400980171291))) (q (q (w 0xeec20a47eb933e 0xb121ddc5bf0906 0xb123fcc35f01f2 0x11fc31148058e6e) (w 0x94c35c48298bda 0x120c2e68412909f 0x239c1e888f0912f 0x16e430186249137)) (q (w 0x1b14137837c916f 0x1ce2464c6971522 0x14c41d1806f08da 0x14f4393406f8bca) (w 0x16b448045318a7e 0x16b44a747399212 0x11e42a948e592ca 0x239c2d688ee91ff)))) (q (q (q (w 0x264c2d6895e922f 0x24ce1cf856c925f 0x2140b28b0702d1 0xc943ef493782d2) (w 0x17bc0ff8ab28fbf 0x180c45b86c30b36 0x24ee2e085650cea 0x24fe30182010b35)) (q (w 0x250e248848f1525 0x8da4a6c6970d89 0x1b72147c28f050a 0xa9c5884a3b81c6) (w 0x2ab614f872c9527 0x1a64583c49d1531 0x127c08680ba963f 0x204a05dc12f0552))) (q (q (w 0x2cbe45d899f051e 0x38c599c2a10589 0x2cd633b894c81c7 0x2cde1b5837110d9) (w 0x1ae259cc6390589 0x21c0bd4b3b8d36 0x2cf61b88b34810f 0x1b8a1eec3dd1365)) (q (w 0x5c3c84b3f817a 0xe2a5a0c00d0026 0x1cc0524b4386e2 0x72c2b788ac968b) (w 0x3b451d4b47838a 0x2d2607482c49477 0x1cf25a5c70902c9 0x8961838365044a))))) (q (q (q (q (w 0x12a2183c4d3095d 0x28ca1b2c393071e 0x2d0a39ec24d0be6 0x1ed418b4b4d8342) (w 0x13123dac5d30dde 0xc5a5a7c67b07c2 0x1b943a64b51847a 0xeb61c7801f075a)) (q (w 0x2d4e24b84d30991 0x15ba5aac3791299 0xeac3744b578bae 0x6a45a14b598bca) (w 0x2d6e018858c8353 0x15bc5aec7a50fad 0x16225afc5610d06 0xbc5ad4b6188b6))) (q (q (w 0x47438187da96b7 0x180c3154b638d06 0x2d9e2b0856c96cb 0x1e1406080bd0a69) (w 0x14d63b0871d0dba 0x1ae2183c497060d 0xd0c5b4c2b90ca6 0x1c843dc4b6b8cce)) (q (w 0x15b2390c5d316a2 0x199c5b444418882 0x2da630186c696a3 0x16625b6c66d12dd) (w 0xf8630185b707c2 0x1ad25b7c56116b5 0x174c5ab4b718bc6 0x2d5e01383968ba7)))) (q (q (q (w 0x3400b80130ed5 0x2db63338b6c96e7 0x2c125bacabb0fb1 0x51a582c343117e) (w 0x7345ab4b778342 0x2d064938b4096af 0x2de636986cd1255 0xb1a5bdca191109)) (q (w 0x18245484b7d81d2 0x1f5e3d787d696ff 0x7d41694b818d06 0x1d24148838a9707) (w 0x12ca5c2c3710342 0x8142cd49339266 0x4c3cf42058c0e 0x2e1e4bc8017001a))) (q (q (w 0x1a5c30083730d89 0x2e2e24b84ce9713 0x1d225c6c48f0951 0x1d5c2014b8f849a) (w 0x9345914b918dfe 0xffa591c291050e 0x180c57e4b938752 0x2e563018b230b6e)) (q (w 0x2d3e2698497169d 0x2e5e23b847d0fd5 0x2cc25ccc69b0d6d 0x180459a8a9104de) (w 0x2e7630385a09737 0x8dc1a685f30d6d 0x2e860098b56973f 0x166a5d1c00d0789)))))))) (q (q (q (q (q (q (q (w 0x16d430186c10c9e 0x1b043278598974b 0x2e9430182cd174f 0x1cdc3d94ba58b6a) (w 0x2eae1bd87489753 0xb22587cb0f099d 0x3a44ddc11d1376 0x125c26a84ae975b)) (q (w 0x2eb61af8bac975f 0x2ec61488287046d 0x2ece2ee85e10d81 0x133a5dac6010499) (w 0x153a5dbc0df0796 0x26ac2b647978f2e 0xed61da84149773 0x29b653683c90821))) (q (q (w 0x167c2cc826b040d 0xfce2ef83f284d7 0x2eee20980230819 0x1b0a5dec6091561) (w 0x17c44e94bbf8c16 0x182c1bd86c29783 0x2f16337868a9787 0x2d825e3c0e910f1)) (q (w 0x17942b64b61879e 0xd9449843a38746 0x3a41af82c49793 0x2f3622483c49797) (w 0x1dd63d387750951 0x5a6074835f02d1 0xb0a3d3c2090441 0xb1a5e7c35d03ee)))) (q (q (q (w 0x1b8c51d8bd183f2 0x162251dc71f0e36 0x17a222ac45508a2 0xfec49647bd8f7a) (w 0x7725e9c391071e 0x19dc1f04bd58482 0x24fe2dc893e87c3 0x19bc2cc82cd0b35)) (q (w 0x164c23083ee859b 0x2f5e05a81468b27 0x5e40bb826d012d 0x19e45714097885e) (w 0x2f6e36788dc97b3 0x9325eec5eb0d69 0x180c5914bdf8bde 0x41c2644be18cea))) (q (q (w 0x17b43164be389ba 0x2f9e36688dc97cb 0x23525f4c10b0991 0xeba5f5c8cb0b56) (w 0x12ca3a5c6d70e96 0x7ac2bc4bed8932 0x15942bc4bef8bde 0x2fce36888dc97e3)) (q (w 0x16225fac34913e1 0x16325fbc4c11436 0xe7c2554bf99436 0x2ff6337894c97f7) (w 0x12aa5ffca0711b9 0x300e2728c01876e 0x2bfe4da8a7d15fd 0x2ab2602c4830c59))))) (q (q (q (q (w 0xb2416280e303ee 0x301e26c8a46955b 0x30260e381c90585 0x200a605c0f1097d) (w 0x121c1fe8c0d80aa 0x303e1c7839108ce 0x6d4606cc0d0239 0x26e43e74c1182fe)) (q (w 0x305617d88c69827 0x4cc60bc0cb1099 0x144c26488270222 0x24c260ccc150ce6) (w 0x30764138c1b81a6 0x306260fc4e309aa 0x144c60f84c9016a 0x197c2574c198ce6))) (q (q (w 0x308617b88c6983f 0xbc44634c23922a 0x3064613c8e3184b 0x30a60dd85569833) (w 0x21c2615c52306c9 0x32c3fc884d0266 0xbc44714c2d853a 0x2ca2616c8c7185a)) (q (w 0x1cdc0788515053a 0xe441c98c0b0f02 0x155a594c935184e 0x13c42ab4c2782fe) (w 0x30c62788a00985f 0x2452619c5cb118d 0x30544134c358da2 0x23f460c8b29186f)))) (q (q (q (w 0xe4c1c88c0a9653 0x30e627a85569833 0x1b1a594c66f1651 0x30f61b78c3b8c16) (w 0x9c6363827102f5 0x231a61fc5f3171d 0x13a451a4c4185ea 0x310e17488c6946b)) (q (w 0x31162d584e51259 0x2cac33a8941095e 0x1e043bd87370c76 0xe4c1c880f11816) (w 0x442623c29d072a 0x27540d68c49816a 0x312e28984d10aae 0x26d4626c7cf0d05))) (q (q (w 0xe446058c47189f 0x2cac31d4c478726 0x1e043bd863d0e6e 0x24d40788c0b188e) (w 0xe541c983911896 0x310c471829d0a26 0x251c47e8c41104e 0x310c4718c1b1652)) (q (w 0x154a623cc41104e 0x24d2625c48309b2 0x12b2628c4d11816 0x3a44384c538772) (w 0x1aec31e8c3e98ab 0x30f44a581170d72 0x226462389390d9a 0x2ca44a38515128a)))))) (q (q (q (q (q (w 0x24f42d6856c987f 0xe541c785e30bd6 0x1a0c5ae856c988f 0x19d44a085a718af) (w 0xe541c7860b0d82 0x17ac11b8c59927a 0x1ad418882530bc6 0x14544a288990d72)) (q (w 0x156262ec94b18b7 0x4dc4644c5f890e 0x2132630c0d9109a 0x3186630813301b2) (w 0x154c631c4831259 0x24c463088e298cb 0x317431e86650cce 0x30fc59489471296))) (q (q (w 0x319e367894698bb 0x2762634c2ef118d 0x31724ecc3930722 0x251c61f89150d9e) (w 0x30ec5cf4b299652 0x30fe34b89451132 0x317633a86030d81 0x1e02635c6d31229)) (q (w 0x1b4c49c4b4b9696 0x252a637c91518db 0x1dc4e24c718d9e 0x25141c68141001a) (w 0x275426280b50aaa 0x1de33b8be309ba 0x6c40a080b513a9 0x19dc26e8be300ee)))) (q (q (q (w 0x6c40d3814080ef 0x1dc24f81418aae 0x2d2c261407789ba 0x252a261c3930722) (w 0x273c36788e3140a 0x252a2aac35f0e6e 0x1e0425f49c598ce 0x21c418880f90aaa)) (q (w 0xe440d881a70286 0x1de03b89350726 0x322aac4f30aad 0x25142ac847f08f2) (w 0x23f4637891500ee 0x11e400b4b4b9652 0xe344a2855908fe 0x245463780771696))) (q (q (w 0x1b1a03bc8fd1652 0x27dc1b24b4b8c12 0x341c649d993b2 0x319e23c8be3802e) (w 0x28ca637c6cd1295 0x93c0f74c738bd6 0x1de620807698eb 0x1ae263bc3490d75)) (q (w 0x11fc6334c798692 0x1b34503894a98cf 0x15d62ba84b298f7 0x9aa63ecc4f1815) (w 0xc54362426b8b62 0x2d0c14983008b63 0x1a043668939035a 0x1af633286bc98ff))))) (q (q (q (q (w 0x24b449a85ad18f9 0x155c640c4e509a2 0xe443668939036e 0x311c4964c838726) (w 0x32163328bf4988f 0x320e49e8c831296 0x32061c983911901 0x1dc4138c83182d)) (q (w 0x306c62188e311fa 0x310c4718077104e 0x45c5e181429907 0x19dc63983110692) (w 0x1b344a586630d2e 0x1ada639c9451132 0x198c34b8c87868e 0x133c60383ee9913))) (q (q (w 0x51c5eb81b70172 0xdc430486030286 0x322e33b86c50d82 0xe2c07483590589) (w 0x32365a681b710e2 0x209c6468c7f0285 0x31fe47e88e3053a 0x1cc463f8345182d)) (q (w 0x252c645868d0c76 0x8ac14885ef1912 0x251444c8677171e 0x1dc41383950726) (w 0x310c47188fd053a 0x2ca46418c731272 0x31fe2fc8c8898e7 0x24ec2ab8c451281)))) (q (q (q (w 0x213446381b70526 0x1a9c49c8bc90196 0x21325e4c8990d9a 0x198c622c0cb17ea) (w 0x1a0c1ac8bc91296 0x287c31d87cf058a 0x1e043bd89b50e6e 0x31cc49a8c0b01e2)) (q (w 0x209c1ca83930722 0x238c47e829d00ee 0x1ae25e4cc831886 0x1c340ef4c738622) (w 0x1c366078c6283bf 0x303e5e48c711229 0x27c2631c69714cd 0x30fa641c1430622))) (q (q (w 0x320c09c8b9f06f6 0x199c4a288990d2e 0x201640287808273 0x4e25cfc5ab1281) (w 0x4e66078b2918c6 0x2a7c3328c51095d 0x2f2c06987351262 0xe4c1c8812f10e2)) (q (w 0x270261fc29d0172 0x30fc60b4c5189a2 0x4e447186d31272 0x245447e8077104e) (w 0x24f209ccc0f1792 0x12bc25983c11902 0x32045ee893c982f 0x311c25a4c3f8cca))))))) (q (q (q (q (q (q (w 0x1dec4d58c3f0fc2 0x194424b89351816 0x22641c88665182e 0x1ad23f0c38d0726) (w 0x299c4264c178be2 0x1a5c06980cd11c6 0x1dc41387e11262 0x31b409c8c0f11fa)) (q (w 0x51203bcbc9122a 0x4e634b865b18e6 0xc4454e8bc3028d 0x19bc34b81390d72) (w 0x4e632d89451132 0x130e07c853b0985 0x2f0a3f0c31d13e1 0x303e3378bc98d2e))) (q (q (w 0x2ca403b8139128d 0x311e32d89f08273 0x24c2639c5c91789 0x320e4138c81819a) (w 0x273a644c29d1691 0x19c43454c8b8e6e 0x2d405c84c8991b 0x34c4714c8f8ce6)) (q (w 0x2132649c34f1923 0x324e6498c95819a 0x323e64784d51262 0x32c607834d11c5) (w 0x21340a189451132 0x130c49c41438622 0x12bc1af818b09ce 0x24c40a1812f10e2)))) (q (q (q (w 0x49464789351926 0x12ba05cc0b90cb6 0x238a0a1c65b09ce 0xd241a1884d0196) (w 0x305441380b9122a 0x2ca447e8139188e 0x251a05cc077128e 0x231a09cc077182a)) (q (w 0x1b444a544c38b9e 0x251c61189390172 0x308461a40b980ee 0x251444c8a129653) (w 0x16c618c85b09427 0x1dbc4da8c19186d 0x25146334c359856 0x19c42da868a988f))) (q (q (w 0x323e0db855898cf 0x209c345865f1835 0x1dc4a3866f0272 0x325e2738c1a9927) (w 0x324a5d7c65f175d 0x209c4718c971866 0x1dc4a380b90272 0x1de03b8947184a)) (q (w 0x12743628371028d 0x132205cc5b10ca2 0x1354022c4c5008a 0x209a09cc673092e) (w 0xbc46484c2585f6 0x209c64bc8c71927 0x190c34544e389c6 0x24c42718673008a))))) (q (q (q (q (w 0x19cc34541398272 0x4e403b44e38cb6 0x136c34541399866 0x17ac2bc4c998ce6) (w 0x32761e1857c9937 0x2e9264fc1a30aad 0x325c4984ca18ce2 0x13d441384e7192f)) (q (w 0x1a2a652c9391947 0x12d4256864b0ae6 0x329e02a811c8ae7 0x155c0bf81ab1819) (w 0x3c460587810e06 0x209a606c3930722 0x1d22606cc0d0faa 0x4fc11583150cde))) (q (q (w 0x154a654c8990362 0x1df4655c7570e1a 0x155c65488271816 0x3c1c98391181a) (w 0x303649a8ca51272 0x3294654ca011271 0x4e403b8c0d125a 0x30d44984c0d91fa)) (q (w 0x130c61acbc50cbe 0x130c5044ca59296 0x23f409c8935194a 0x325c41344c3981a) (w 0x130e26184f709d6 0x18aa612cc191849 0x11c42ff8803052a 0xe441fd858908ce)))) (q (q (q (w 0x47264bc395071e 0x2454413819901e2 0x1c0c1fc8c2105f6 0x1ebc6198c970f02) (w 0xfe6612877d0eae 0x18b42f58b291295 0x200c02a8c369653 0x30b448a4c21852a)) (q (w 0x120423d801305ee 0xbec41380551006 0xfe41fe8c211652 0x30cc64b85a9127a) (w 0x1df439b87570f5e 0x24b44638c250f02 0xe3c4a283910986 0x23f409c893500ee))) (q (q (w 0x4e66068ca11282 0x133a1fcc6691801 0x14540a243e987d2 0x310463543fd8d36) (w 0x2452261c139128e 0x31144a54b299882 0x209c63d88e30d9a 0x30043328c6e9803)) (q (w 0x1b345fa894a9803 0x3242606c931192a 0x1b344a58c0d0cce 0x30064138c011262) (w 0x30362f185eb18b1 0x251c2618c0118d5 0x316c0a244c38272 0x19941fe86b90622)))))) (q (q (q (q (q (w 0x4e44a38077001e 0x2f763318bdc9803 0x69c082837b02f5 0xc441a6813f0122) (w 0x238c00789451132 0x1ae4426893101b2 0xff406c88e30cce 0x21340668827001e)) (q (w 0x1dc60089391262 0xd4435d40918986 0x15640a38a130c2a 0x238c63085b10d82) (w 0x3c31e863f0cce 0x24e404881b100ee 0x2a721fec37f0986 0x1a5c4f886b5181a))) (q (q (w 0x2444a2889907fa 0xff65948139128e 0x24c4509c4e90aad 0x24e404881b107fa) (w 0x30fc2a943fd8986 0x299c47180d31262 0x1df43ab86970e1a 0x2ca61c883931816)) (q (w 0x209a600c6510d71 0x251c04883fd1652 0x130c49c88fd0272 0x238c3328c1a8123) (w 0xc5459a43fd8d72 0x306e0078145181b 0x306c610c51313a9 0x3c606813f021e)))) (q (q (q (w 0x2e6e33b8b9a9837 0x134449880d311c6 0x2264606813f1836 0x3036413800f128a) (w 0x306e34b8a671921 0x303441384d11262 0x24e403b8091126a 0x19440224c258986)) (q (w 0x5341fe4c2d8c8e 0x3094616855714ce 0x24449a8c0d104e 0xff603b84c31272) (w 0x308426e800f0281 0x24d41fe84dd0212 0x130c49c80770122 0x50614e863a8123))) (q (q (w 0x24609c80911389 0x155a1fec4c31951 0x32ac37f49c5836e 0x6f44018055023a) (w 0x24b442681810aae 0x19dc2d8418190e2 0x3a44e28180981b 0x209c1fe8a0d10e2)) (q (w 0x24e404889151882 0x12820c0c8fd0986 0x1c344a087530b56 0x1b042ac85ff0c06) (w 0x303433b81470a2a 0x51e49683950722 0x1df42ac87570e19 0xe440a389351816))))) (q (q (q (q (w 0x6dc4a388270726 0xff62418558828f 0x32020a3c1b7028e 0x2e7c34144a189ca) (w 0x2e3c3e78675141b 0x134449a8c0b136a 0x8ac250892d1906 0xe440a3884d027e)) (q (w 0x209c1c989451132 0x180c5064147928e 0x26d41b886c70f9e 0xe4426889351816) (w 0x10426744a18726 0x43c33b89bf0172 0x209c49684a109fe 0x3c4a38c41028e))) (q (q (w 0x6040a381ad07fa 0x24e404889151882 0x1dc00781390986 0xd040aa407791fa) (w 0x2ca44a54091836e 0x24448a80b98d9e 0x33442680d311c6 0x136427289351262)) (q (w 0x304209cc8fd00ee 0x24d20a3c1a318aa 0x252a05cc4d10172 0x2e449886cf1836) (w 0x1a5c61f40b991fa 0x213464086cf1296 0x213205cc8fd0172 0x34c06688e30122)))) (q (q (q (w 0xa4c5b241819262 0x16942d588c71282 0x1d5c3e7870d0d06 0x24d4605877d136a) (w 0x24b41c9839109a2 0x4e447e80770302 0x156205cc0b9122a 0x2f4c4388467034e)) (q (w 0x1f644da8abb13b6 0x24d41c886830f9e 0x13a449884f309ba 0x4e647e80b9104e) (w 0x60633185eb13a1 0x4e42d6893d18e2 0x13cc4968c41122a 0x245205cc0b9104e))) (q (q (w 0xba448a41398d9e 0x15e42f5894b0d9e 0x128633588c703ca 0x12b2261c013188d) (w 0x51c64a470d876e 0x16ac34187db0e06 0x12842b2894118ca 0x2e463488270aae)) (q (w 0x12bc498414791fa 0x2e42508655028e 0x170446341478cd6 0x126c2574147828e) (w 0x250605c8a008943 0x15441381bb0271 0x1d943dc8473062e 0x106420e870f0e22))))))))) (q (q (q (q (q (q (q (q (w 0x119c2ae81dd0a86 0x15b45e983ff0482 0x1f644d58abb0ae2 0x24b42d686830fa2) (w 0xe440a3893d1282 0x2e41ca838f0002 0x310c48a40018562 0x51e0098be28273)) (q (w 0x130a1c7c5eb1731 0x51a1ffc479128a 0x98c3144147928a 0x18e03183ba8833) (w 0x2c4a1ddc7d10d05 0x6c40aa441d8cc6 0x130e0d8855688e7 0x34c06c8827109a))) (q (q (w 0x24c400088e30172 0x1c4634e85168003 0x600080770932 0x51c3b2c47f0aa5) (w 0x605c800111fe 0x1cc205cc45f0d8d 0x194435a41478c76 0x1274022493d8956)) (q (w 0x18fc32185169283 0x251c03b85cb0d16 0x154c1ff88c70002 0x11fc00089470cde) (w 0x44a38ca30aa6 0x238c2758c1c8003 0xffe178868b05f6 0x30624dfc327056d)))) (q (q (q (w 0x24c44138c2b13ee 0x4368893893a3 0x19cc345865b1296 0x283661184df0b92) (w 0x23f427b84eb13a1 0x283449a80011272 0x17240008939186a 0x274647e8a0d126a)) (q (w 0x231a506c5c91411 0x196c506868507fe 0xffe2e489d11296 0x1204056c0750159) (w 0x8840a8874893a3 0x21344018ab9052a 0x32c438804900aa 0x6645e5866f023a))) (q (q (w 0x7d41ac82f7122a 0x238c14e8ab5058a 0xe4c44c839105e2 0x1c0c39b80f100ee) (w 0x209c60c8c330f02 0x24e41ff892d182a 0x1de46388fd0002 0xffe34b834f0839)) (q (w 0x172c03b85951269 0x324c4984077918e 0x305441388c700ee 0x34c62188e280ef) (w 0x251c0008c6c9007 0x200c48a484d80ee 0x11dc3154803909a 0x200c5408930909b))))) (q (q (q (q (w 0x200c61e81169007 0x24544a288991296 0x251c00089390d9a 0x19dc5e4480380ee) (w 0x1dc369894690e3 0x200e00089391006 0x18aa47ec60d0c49 0xfbc262492d8c12)) (q (w 0x200c6208826928b 0x449c86d3122a 0x1322000c077128e 0xb8c4634077893a) (w 0x283632a85769007 0x19542be8c750aed 0x120c20a4ab58c86 0x2c4e12e85e89573))) (q (q (w 0x12aa594cb710ad9 0xa346024b718cca 0x26ac1dd4b998bde 0x200e4018000973f) (w 0x2f4e33c837905a5 0xf225f1c34f0571 0x2eee2068bbb0892 0x2ef621284791779)) (q (w 0x10743128287022d 0x272c1634c0d8bd6 0x3400b878e9823 0x2a4a60ac96b0026) (w 0x2bc3964a9386ea 0xb0c5e782c706b6 0x9fe13f8288815f 0x2a7430382830c49)))) (q (q (q (w 0xec13442898d76 0x1036206841508c2 0xfb2396c6750b31 0x30662cd859d0cf6) (w 0x180c2d0c6750b41 0x282e2738a0a9837 0x34c4258a6711c1 0x9c0f74c1d819a)) (q (w 0x15e436f824b03df 0x17ac52686b50c9e 0x163412e81fa8dbf 0x6645474c218b12) (w 0x308e0d68b42951f 0x309606380db0dc9 0x3400980170f8d 0x127453f4c2b9072))) (q (q (w 0x194432586c49867 0x2f661b98bd8986b 0x3c461bc9cb0589 0x8da61fc9b51372) (w 0x1ad41298c41861e 0x19dc5804c438d72 0x77e0ef871a988b 0x26d41638033097d)) (q (w 0x3ec3ed87cf0e6e 0x31561788886988f 0x26fe0e281c9137d 0x316639a8a9f1351) (w 0x221a62dc9cf01f2 0x12343bc4c6185f6 0x2b6450d84c08ef3 0xf442c64a1b87a2)))))) (q (q (q (q (q (w 0x22e2632c1cb038e 0xe942b84c698d9e 0x31b60e581c518d7 0x2d1a637c6d31125) (w 0x16b444e4c718bc6 0x189e241862698eb 0x221a63dc2d7110d 0x17ac5f84c8185de)) (q (w 0x16ac45688b103ca 0x320e2d286670b5a 0x324660483591669 0x71c3418c13058d) (w 0x5c39f4c938392 0x229239fc00d0026 0x71c64882c701e2 0x3344204c958392))) (q (q (w 0x320440d869714ce 0x328e2728a00992f 0x221a64bcc971142 0x1a0c64b889d1906) (w 0x206c64a89b90f9e 0x31ee63d888f1902 0x320644982e9110d 0x31ee63d8c551171)) (q (w 0x31ba641c0f1058d 0x31ec454888705d2 0x2b8a637cc551172 0x324a63dc6030cea) (w 0x1c1e24c9381e2 0x325e2ff86c6992b 0x72c0e4848d0c75 0x7240e38c82994b)))) (q (q (q (w 0x32ae36888929953 0x17fc30185911161 0x32b633a86c48b23 0x31bc45e8c5518d1) (w 0x7fc5ce4c559902 0x167422e8c18973b 0x30663018ac28b3b 0x224c637c2f5110d)) (q (w 0x315444583271903 0x315415b888a995f 0x32bc0e4872b038a 0x32c636688a8995f) (w 0x26fe62a89bf1115 0x32ce33483b70965 0x224c65ac2dd110d 0x221a65bc72b137e))) (q (q (w 0x324e64988b905ee 0xa4c49d8bdf116d 0x16ac2d688b1115a 0x22d40e182f71172) (w 0x6dc2ae4bdf910e 0x1b34454848309ca 0x227444382f71172 0x32c4208c9317be)) (q (w 0x26fc4498cb7111e 0x31544458caf1036 0x21324dfc72b1142 0x13ac5e2484d8c12) (w 0x172c4434bdf8cbe 0x32be35482b69927 0x221a65bc4eb18e5 0x1b3c45c8cb985ca))))) (q (q (q (q (w 0x223a65accb51126 0x7240e38cb51906 0x1b1a641c9bf0e62 0x2a0c32f8bc50c32) (w 0x1b3c45488b909d2 0x206c45088930da2 0x219460483591906 0x1cc444782c701f2)) (q (w 0x26fe0e481c7137e 0x26fa541c4831505 0x26fe641881b18de 0x206c4df82e3110d) (w 0x80c1f649bf9906 0x18ac396859b08f2 0x224c33a860317c2 0x221c45685650d9e))) (q (q (w 0x22742d585ad1162 0x169425b88b50386 0xb32637c6cd1152 0xbe465542cd8c06) (w 0x19bc5328bc49907 0x22a427a8a9b06b2 0x315444581c71906 0x13cc5414a659926)) (q (w 0x219436688a91507 0x299445c82c701f2 0x22c2641c1c9038e 0x29f43468c65195a) (w 0x1a0c3e887cf194a 0xd64641889d18de 0x26fc53288b91812 0x1cac6578ca494cb)))) (q (q (q (w 0x7140e48a650e62 0x29964df8c551116 0x223c36782df1125 0xb9c45c4c6594ca) (w 0x2996532888f18ca 0x319662a80d31115 0x223a637c4f10d15 0x34c40d4c839972)) (q (w 0x315444589bf14ca 0x223c1c08a9a937f 0x71c17a82e31126 0xadc1c0cc551116) (w 0x72434187db0dd6 0x299662a888b038a 0x22c445685eb0511 0x155444e85ab0b5a))) (q (q (w 0x22a406c88410362 0x169417a88930da6 0x22d40e1888714ca 0x222c4dc89bf117a) (w 0xa26632881b18aa 0x94225841d0791 0x22e2532c4a302b6 0x155463a42898512)) (q (w 0x1a5c20e81b1115a 0x210464086d31152 0x1a0c40d80d9063a 0x1ca43e780d3056e) (w 0x22f40e281c90512 0x22e462a888b137e 0x206c1c088868513 0x7140e480d3056e))))))) (q (q (q (q (q (q (w 0x1cdc3758c551116 0x31d653182b68703 0x315444581c50392 0x3194630881a9927) (w 0x282a144c28918c3 0x1a5c63a4c658cde 0x72465487310e56 0x199462a888b038a)) (q (w 0x26fc45e82891142 0x19bc57b881b1906 0x12ca63ac2891142 0xe7c35e8c838ca2) (w 0x2d1c2b8831d0bc6 0x1eb437589ab056e 0x22b44588ad90f66 0x173c2e285bb113a))) (q (q (w 0x72c0e281c9038e 0x22843328c551116 0x16944df88bd0512 0x298a2ddc88718ea) (w 0x13a43ea45c58cca 0x228436988a90d7b 0x21942dd88b90512 0x7240e382c701f2)) (q (w 0x219630581168f67 0x70c34b8c0d083a 0x1ecc6404a63916a 0x2d1e03581228f67) (w 0x12ba3d9c7b31035 0x19942748c019802 0x93463d88b0981b 0x28cc45685f30b4e)))) (q (q (q (w 0x1a0c44985a514c6 0xc7460688a90da6 0x26e439587cf056e 0x70c0e487b30e62) (w 0x228433281c5116a 0x22e44df88bd0512 0x206c62a888b0b76 0x1ece18e8c0c8b77)) (q (w 0x274c12983731299 0x22d40e1867913e2 0x26fc45e8c0d8cca 0x16ec44782891142) (w 0x31d6272855c8b77 0x30344474ca58906 0xadc39489b91952 0x7140e489f1063a))) (q (q (w 0x22f414488a10cca 0x16ec62a888b137e 0xb362da82cc8513 0x228444385cb0b29) (w 0x16ee14488a518c2 0x22e436984c31151 0x228406c88410b76 0x320462a888b0cca)) (q (w 0x1cfe45a873e910f 0x16ec45c85ad18d9 0x42c163888e937f 0x22940e481c701be) (w 0x19442644c0d8512 0xa244528c930c8e 0xa2459a88a48c8f 0x1cc4395864698c3))))) (q (q (q (q (w 0x315444581c71536 0x1b0453e859098db 0x191c26387290796 0x31b4447867f0d2e) (w 0xa2445281cb038e 0xd646304591910e 0x1cf463045918b22 0x22d40e186d31126)) (q (w 0x11ca323c5bb1172 0x1a6c34c884117ae 0x1ecc4508c9301b2 0xadc18e86471152) (w 0x41c60687310e56 0x7140e488870b22 0x31544458289114a 0x26fc1c087a888e7))) (q (q (w 0x1b4c4498a63115a 0x137445485bb1172 0x138444e84d71142 0xe0614488a508e6) (w 0x22822c8c0270785 0xadc069831d14be 0x315444581c50392 0x1ea62f986ba8e7b)) (q (w 0x2cd41bb8373153a 0xa2445288b50386 0x324450e873c8f67 0x22943d9888f0d2e) (w 0x1cf61c0881b0512 0x1ece2f8847f0c59 0x206c39e80cb1081 0xe0662a888b0702)))) (q (q (q (w 0x1cf62dd86d31171 0x194420e8c710d6d 0xadc44384c9063a 0x1cdc37589ab181a) (w 0x7140e487db0fa2 0x31544458289114a 0x22e434183810b4a 0x221e1c085a50b76)) (q (w 0x229250ec3490839 0xe2a52fc2890cee 0x198c1c781af1762 0x36418e88ad1082) (w 0x302415b89bf06b2 0x1f4439b86eb1356 0x1cf434188930fb6 0x71445a81c30392))) (q (q (w 0x315444585bb1172 0x228445483810b4a 0x11cc270889d09ae 0x22c20e1c289114a) (w 0x10742d78651161e 0xadc4df831d115a 0x1f3c37589ab14fa 0x42c34187db0fa2)) (q (w 0x7240e381c3111e 0x16ec45c81cb038a 0xe042d28c551116 0x2284270889d14be) (w 0x11cc14488a509ae 0x229426e88868387 0x156a0e3c1c30512 0x13742ab41cb890e)))))) (q (q (q (q (q (w 0xa2445281c308e7 0x223c33f81c68e7b 0x229439489b91922 0x210419282b70512) (w 0x1cf40dd81b11126 0x222c0e281c90386 0x125c62841c398aa 0x229406988a1038f)) (q (w 0x1cf662a888b0512 0x228445486650c8d 0xadc069873d063a 0x70c40d81c50392) (w 0xeea0e1cc551116 0x16ec45c81c30e56 0x29c20e1c3810b4a 0x70c45e41c58692))) (q (q (w 0x70c2dd8c688387 0xe0630183ee8393 0x1a7462289410d82 0x156c3d8847f0e7e) (w 0x6ec26e8c070c8f 0x16ec45c86cd1152 0x19dc0e488930386 0x191a39ec289114a)) (q (w 0xa244528c070cee 0x134406988a08c8f 0x206c14488a50c8e 0x32c462a888b0e7a) (w 0xa262dd88b90386 0x32c42081b71961 0x315444585bb1172 0x70c39e881b0512)))) (q (q (q (w 0x209a0e1c1c91126 0xe542b141c99006 0xe5632d8a328513 0x2c722b1c4e50fc9) (w 0x169c58c45bb8b4e 0x1cf62d38b6e8c8f 0x24fa0d4c2970351 0x19a4601473f8cea)) (q (w 0xe3e331838e8fcb 0x2e72031c4f300c5 0x6143ef48038b72 0x1f7e2d38b5e830b) (w 0x2ef20b4c18b02d1 0x19e45c4481b8862 0x210633a8b94904f 0x210236fc65d0dbd))) (q (q (w 0x14ac5ac48418856 0x1b7e2de86de910f 0x222e46d80691025 0x223e28c85210845) (w 0x224e0e180c9167d 0x1aec5a886510ae9 0x2e822bac34f0d72 0x18ac306889d802e)) (q (w 0xf1410c82150812 0x8dc013844903e2 0x73412784af0966 0x1784328869b0d32) (w 0xd3c5338b510d76 0x4a42c441f18cca 0x1eb431f863d07a2 0x8660e1874a8253))))) (q (q (q (q (w 0x1aea3a5c69914cd 0x119c20048a18892 0x26e44da8c10914b 0x125407284be9153) (w 0x120c27f48ad87a2 0x2d52458c5570ab2 0xf442c448b58cf2 0x263c5b945898ac2)) (q (w 0x1a5c33c86589173 0x20f416c8912917b 0x39425e493f91f2 0x1a0c60982c4937f) (w 0x1e242a04a5f81d2 0x12fa587c71914c7 0x2ea41634b1d87a2 0x12742674b3f95b2))) (q (q (w 0xa841634b518cee 0x1bd406e4b5581ea 0x26a237ac1c30dae 0xf142594b59989e) (w 0x1b2e30886ca96bf 0x3c407a80fb0de9 0x2dbe23f85588deb 0x31025b8c4d116e1)) (q (w 0x54c0aa826d04a2 0x3fa522c179148a 0x3fe16282c3005e 0x2dce075853d0979) (w 0x1b945c4c75107b5 0x4740168b9581a2 0x2e525cec1c30182 0x57c16480e30066)))) (q (q (q (w 0x1c0c4da8c0b173a 0x2d643ed87cf0e6e 0x70c075848d0d06 0x190432a84b2972b) (w 0x3ac0c5811c973b 0x1ba637487d09743 0x4aa093c1c3024d 0x70c36b412b8386)) (q (w 0x160e180048daf 0x250a36dc1c30db5 0x70c37249438386 0x1b760e186dc8dcb) (w 0x1c7a371c1c30dc5 0x70c49b471f8386 0x1c6e0e1871a926f 0x2952370c1c30dc1))) (q (q (w 0x70c29a4a558386 0xeb60e183ac8a6b 0x892390c1c30e41 0x70c51d42258386) (w 0x2ab60e18aac9477 0x3092057c1c3015d 0x70c0ef4bbd8386 0x77e38b81fc8387)) (q (w 0xb8c4894bd78dc6 0x1b8c38f4c03907a 0x30365de84229813 0x304602b86d70de1) (w 0x1f2a612c66f1521 0x261400b800d0026 0x313e37284229883 0x11a4628c3cd07f5)))))))) (q (q (q (q (q (q (q (w 0x31860d9838a98ab 0x29f416386370b15 0x31a63ed87cf0e6e 0x1a0a636c37f1459) (w 0x273c40c4c719826 0xd641b583711046 0x21964328ae29903 0x34c648c0cb10a5)) (q (w 0x6ec26e855c9927 0x954129815a9953 0x2b2e0e78aca9957 0x742c04cad8b42) (w 0x11741c04581856e 0xf4c5de82888703 0x8c41a9428987a2 0xfac2cf4caf844e))) (q (q (w 0x1d821f5c67b0406 0x12b2658c5390a6e 0xb121dcc3b909da 0x188a276c29d01e2) (w 0x32d62ed85dd0906 0x10ac2bb85910af1 0x168a2c8c5df0bb6 0x1b346204cb983ea)) (q (w 0x10ae21a84310856 0x166221ac5af0b35 0x177c2ee859b008e 0x1d843a783da9977) (w 0x178433386b68e9f 0x62408e46b78bb6 0x32fe50f84a8997b 0x2362660c5dd0d8d)))) (q (q (q (w 0x32c42f4cc38526 0x268c58286b690bf 0x6f42ae42338466 0x2c1633a86c28d6f) (w 0x302a5c4c6e51711 0x15da662c2c70c72 0x12f2663c57903de 0x1b3c4d14cc981ea)) (q (w 0x333618e82b89997 0x1ad2667c6d3133d 0x33462ed85e10cca 0x1cdc0788b391815) (w 0x2ce63e789b50fb6 0x2dc2669c20f0b35 0x125c2574b71892e 0x335e2dc88d899ab))) (q (q (w 0x177c2ee8047162a 0x336e369898499b3 0x177c2ee8cd719a5 0x33641f6867b11b2) (w 0x335c2d04cd38862 0x8443964cd78bba 0x23642ef85dd19ae 0x2c5410788d88423)) (q (w 0x17741088cd30b6e 0x85415c42118bbe 0x8fc121856e842b 0x178433b86c0847f) (w 0x18f42c842438bba 0xfec1d28a91131e 0x256c2ee87d91576 0x119c668868312d6))))) (q (q (q (q (w 0x32d42ee85db0c46 0x16ac121897907a2 0x268c4c28cb512b6 0x330c49386cf0da6) (w 0x2eca108c211132e 0x8444cf85918cde 0x251602289448423 0x2c261ec80fb1611)) (q (w 0x846108821d11b1 0xada10ec04707dd 0x176c35a4bb383aa 0x26d458e4cc38bc2) (w 0x3084371871699a3 0x15b456a83fa99a7 0x335e02083ee95ab 0x8442ed88b711b1))) (q (q (w 0x1aec1a4885e99b3 0x176c4d1823311ea 0x178433c8adc8467 0xf444bc45e18bba) (w 0x204402a82430802 0x10aa42fc95b08ce 0x1f6455d885f090e 0x16942e682330d06)) (q (w 0x176c2ee86290c4a 0x267c66c89970422 0x13b2119c8d90b22 0x2fc51d442b86b2) (w 0x20e4119892690bf 0x2b765ba84008467 0x2dd62b88bd50ad9 0x2e325eac70f03b9)))) (q (q (q (w 0x308266cc3a50a3a 0x158439e84b901e2 0x33761ec85ba9843 0x16444cf86cf0465) (w 0xc1e332830699bf 0xf444b58b7112f1 0x100c200839f074a 0x119c243881100aa)) (q (w 0x1a0c3ec8abb19b6 0x17044ad8997131e 0x18a42d285cd0b72 0x337c4d188d90c4a) (w 0x8442ed85dd0466 0x8ce41c8591133e 0x39607280ef0dc9 0x3c4016802b1989))) (q (q (w 0x20e601986e49023 0x25ae11982ef11b1 0x1774548863d1985 0x16444cf89271996) (w 0xdc44e78880931f 0x1f6c39b8cc106b2 0x263c2f0890f0d06 0x16444cf896b11ea)) (q (w 0x90e12189788bc3 0x189c4ad45e18bc2 0x8442ed85dd0b56 0x16944c28591133e) (w 0x32d41f642118bc2 0x32ec4c28431096e 0x265c2ef86750e5a 0x17842d285dd0422)))))) (q (q (q (q (q (w 0x272c3fc42118486 0x1b72121c53b01f2 0xd6c38d443181f6 0x8442c88cce8bb7) (w 0x84417a89268423 0x2c22108c8d90466 0x97c2c5423383f2 0x1437c459184b6)) (q (w 0x7d454d40ff81fe 0x36c36e45dd86b2 0x1b941ec84be8bbf 0xd3c35c45e181ca) (w 0x216c631899a8c4f 0xeac22084a89103 0x21245e9883e8883 0x23d60d188b091b3))) (q (q (w 0x1e1638e87850a65 0x1044207848309f9 0x249e33a8a90921f 0x107c299495b8c06) (w 0x25e61bc86c692d7 0x1d442118cd907b5 0x1d461a789f087b7 0x2f6a1edc6e507b5)) (q (w 0x2616066884518c6 0x108c4c7c3ab0951 0x267e16a88c2932f 0x8da4d1c985118a) (w 0x1c7c11c8ab31622 0x9942ff8b1903ee 0xa7c1b8838b0d8e 0x21a43e481b70536)))) (q (q (q (w 0x14dc5b9850f11a2 0xf6422084230dc6 0x235c46385610bc2 0x302c22b8a7d1112) (w 0x26d407889a9091a 0x6dc45842658422 0x2c261b88c7a9397 0x272c468853b10d2)) (q (w 0x19d45c24b11896e 0xf4c5ca88691112 0x1234605845707b6 0x99446a8b1111ba) (w 0x21144d580d10182 0x235c3e88a1f019a 0x26d407889a9118e 0x128c08d86830f9e))) (q (q (w 0x2c4446e88870d02 0x21141a0826511aa 0x26a406680d10182 0x26ac4da89a301e2) (w 0x1a0c3e887cf143e 0x128c3408985118a 0xa945e942658236 0x21ea1edc8fb10de)) (q (w 0x243a4c2c1a1036e 0x3c44cf49a38b7e 0x230c45a8bda933f 0x105c20d85409623) (w 0x14ce367853297a7 0x267c4628b1110d1 0x9aa4cfc0f101d6 0xf6446a85650cea))))) (q (q (q (q (w 0x232c10c826b8052 0x8661e588d3118e 0x1a0458882bb0605 0x1b6c5314303918a) (w 0x46c181886894c7 0xfdc4d188ca8607 0xe7c1818ba10092 0x46c25b84a30d02)) (q (w 0x1f6c381826511a6 0x26d44cf84bf0796 0x231424686830f9e 0x1bbc3c185328607) (w 0x12fc22b88d7118e 0xfde28388c5136a 0xfdc295875111b9 0x234c33583030952))) (q (q (w 0x21143e88a1f04ca 0x26d44cf89a9019a 0x1b4c24686830f9e 0x13fc2ab4303918a) (w 0x128c340821907ea 0x304068811b096e 0x26d44cf848d097e 0x99416a86830f9e)) (q (w 0x211418188d1036e 0x7b43b44219819a 0xa6c43482b9025e 0xa41e98c47172a) (w 0x24421186e50bc2 0x231c10c84a90a0e 0x3443e88a1f11ae 0x123425f84570182)))) (q (q (q (w 0x1f3c4da899f1352 0xd0416a88c30d06 0x234c33580cd108a 0x246468830304ca) (w 0x86622b88c714c5 0xe2a135c3cb04d5 0x2ab411c824d052e 0x231c0c4815f0ff6)) (q (w 0xfde108888911ae 0xfdc08e80491345 0x232c1358b890432 0x128c340839f0742) (w 0x1cdc463811b096e 0x30406887db0e06 0x123425f84570796 0x1f3c4da899f1352))) (q (q (w 0xd0416a88c30d06 0x23440db826511a6 0x106c06688450606 0x121403d42198122) (w 0x155c2ac81ed09fe 0x237463b8b6b1956 0x864254852b02b6 0x23440db80910872)) (q (w 0x123425b84a30d02 0x287c13288d30236 0xc0c1a086830fa2 0x2f9a048c0cd108a) (w 0x334422809107fe 0x23e2048c26511a6 0x86646f886b116a 0x1d22132c6e30545))))))) (q (q (q (q (q (q (w 0x1ea135cb85068a 0x13fc23a8485001a 0x155c12a85f70d32 0x198c35c855902b6) (w 0x8440db8c770692 0x24406988c08547 0x205c631883c8123 0x22d443a43039042)) (q (w 0x97c58c43419202 0x23e40c088ee87ef 0xe9c1e68c4e8837 0x604533885888eb) (w 0x31b441044858d2e 0x147c2968c4e8a67 0x299c424451f81ae 0x175c3e446ef8d2e))) (q (q (w 0x16dc60d47518bb2 0x298e0c08ac8933f 0x2b2630185650e59 0x22d443e4b118b5e) (w 0x6c42aa4b6b9212 0xb4e33c82d2970b 0x2f6e424834911f5 0x2b8c5ec836b1129)) (q (w 0xdca636c2110cf2 0x32d6108836b112a 0x32ee295851d0ec1 0x15ea169ccb505a5) (w 0x25aa65ac5eb0b7e 0xc243e44417882e 0x308c40c496b8586 0x24ac0c089209847)))) (q (q (q (w 0xf345de888e9983 0x287650e88469987 0x1aea5b5c18116d5 0x15643058615153a) (w 0x216433c81b11522 0x25fc41988af1212 0xf4c23a4cc58422 0xc3c52b4ccb8742)) (q (w 0x92c32487491522 0x16fc65a8577039a 0x1a5c20e85eb0cc6 0x3dc5de424b8422) (w 0xe846658423097e 0x14f452bc0c7091a 0x22d443d4cb58a7e 0x69c41f4ccf920e))) (q (q (w 0x333c2aa8b8519b3 0x60466243418682 0x205c1518832998b 0x19e41b5894c999f) (w 0x333e667883099b7 0x247c48c8a790aa9 0x10d266fc8251096 0x10d633a85650c06)) (q (w 0x12fa581c6791605 0x1be422b853f01fa 0x12345de80050846 0x3f606380db0392) (w 0x1e8a37cc8b11061 0x2bb4657869b039a 0x278433186bb0d6a 0x21423d1c21111de))))) (q (q (q (q (w 0x15da576c83f1506 0x19242bb4ce18c9e 0x316062851e99c7 0x147e33a86111521) (w 0x2cca672c5af0aed 0x15946724b3381ea 0x936108824c99cb 0x191211bc211046d)) (q (w 0x84403e46458422 0xd9e108836680fb 0x2a72561c2111585 0x8445664a9d8422) (w 0xcce1088332959b 0x2ac219ac2110669 0x84456b4ab18422 0xdce108837295af))) (q (q (w 0xd3208bc211022d 0x844598434d8422 0x36108800c9663 0x4a147c211051d) (w 0x84400b40138422 0x209e1088826802f 0x2c8a5cdc2111735 0x8445c74b238422)) (q (w 0x2e8e1088ba2971f 0x2ed25d8c2111761 0x8445f04bb58422 0x310e1088c4297c3) (w 0x9fa5ecc21117b1 0x844522427f8422 0x2276108889c948b 0x32b260cc2111831)))) (q (q (q (w 0x8445654cad8422 0x84610888649597 0x23c2432c29f12d5 0x25ae43588e11612) (w 0x73c45784351165 0x20c40d688189613 0x343e649fb93f6 0x33a61ae871e99cf)) (q (w 0x20d211fc23f0661 0xcc640e881915ae 0x33ae00680170f75 0x23c2676c3730d89) (w 0x317c3ff4cef8c06 0x33ce00b879a99e3 0x3400b80130f81 0x246048881e99eb))) (q (q (w 0x108a67bc6cd1079 0xd9406083ab0bc2 0x33e624680d10952 0x33ee48582d51245) (w 0x19d42dc8603174d 0x47267eccfb174f 0xf2c67e45498a92 0xeac21180e5097e)) (q (w 0x26d406884a919f2 0x1f443e78a1f0272 0x14dc29c848d0d06 0x1522072c09119ee) (w 0x302c1d5874f005a 0x26d455e84a919f2 0x1f443e78703143e 0x33dc07886830fb6)))))) (q (q (q (q (q (w 0x14dc07282bb0002 0xdb2072c48d0a72 0x2c3c22b845b1702 0x123425483650756) (w 0x15b42f286d486cb 0x12fc1c88b0f0756 0x1d9c38a87f31842 0x158424685410f1a)) (q (w 0x115c22d836c8a93 0x26d453e87a50a92 0xd961b2876f0ee6 0x33ec1748adf07b5) (w 0x2cdc5b443db81be 0x115c1ed84be8a93 0x26d425483ab161e 0x1f443e78a1f0272))) (q (q (w 0x4e624683650d06 0x99438b822303f5 0xdb42c583d90dc6 0x337413241fb8ac2) (w 0x7ec2f4822304ba 0x34405885e10f8a 0x1f443e7863b14fa 0x1f3c4da8561091a)) (q (w 0x23ea0fdc2b10d06 0x33ec2a4826585ae 0xf6e174892a86cb 0x108428781fb06c9) (w 0x2445148139083e 0xaf41fb413981ca 0x1ac42f38aad0e3e 0x1b8c14f873b047e)))) (q (q (q (w 0x15841ec863b0dae 0x26ac07882bb0002 0x2dbc5a041fb937a 0x212c2e681a31036) (w 0xba4437891f1232 0x287c0668abd0ad2 0x141424686830fa2 0x302c1d58457161e)) (q (w 0x1f3c50f89b50952 0x451686830fa2 0x123407281390576 0x26d467c40e58122) (w 0x4e63e887cf143e 0x2e5211fc2e90121 0x287c4da8abd19f2 0x276434187d10f9e))) (q (q (w 0x16e460d4365891a 0xd9411f826487ef 0x14f429f8091145a 0x1b3447c40e581ca) (w 0x108667b80d304cb 0xb7446f454981ca 0x287c1dd458b81a6 0x2442c58a288777)) (q (w 0x128c4fd86f88e77 0x33ba3a7c681096e 0xdc428786c703f6 0x115c47c886b161e) (w 0x34c06680c10756 0x29f406884a91816 0x1f3c39b8a1f136a 0x1d3c34187db0fa2))))) (q (q (q (q (w 0x123439d82bb0002 0x20920fdc54901ca 0x1cee470854981a6 0x311c3e888871819) (w 0x1d3e514829d0d06 0x12340e4883d1042 0x1dcc1b2858a8ee7 0x1cec0fd853f0a7a)) (q (w 0x311a072c09101ca 0xbd446e41fb853a 0x232a2c5c0e50d9a 0x287c55e87738aaa) (w 0xbd434188d10fa2 0x162c08d89fb091a 0x114c1fd458b81ca 0xeec55e47a588ae))) (q (q (w 0x238406c8cdf091a 0x162c5bc811b13d2 0x7ec5de458b81ca 0xb7c0fd88c28fe7) (w 0x1f444438423177a 0x123446e88c10d06 0x2c724ecc11b0392 0xbd44ec49f793ee)) (q (w 0x14f429f80e513d2 0x173455c49d98b16 0x12343a74ab980d6 0x27a4470811b0392) (w 0x14fc29e89d91256 0x1fb2072c0e50b16 0x182c19a458b8c16 0xdc414986c7169a)))) (q (q (q (w 0x27660db86f88e9f 0x2b7e06c88171062 0x1a0425b84a31042 0x339a5c0c23f0842) (w 0x22c25cac0170026 0x23b40db84b70946 0x10845c08abf01a6 0x15e211fc23f0d02)) (q (w 0x1704210c1e30bde 0x185c30d85769703 0x192430583351686 0xdc413586c70c7a) (w 0x32d43b988d08c37 0x72430d88690a76 0x6bc1cf88890236 0x27a446080d9108a))) (q (q (w 0x1f3c50f89b50952 0x123446986830fa2 0x15ea0d7c23f01ca 0x186e2e081e30bde) (w 0x6ba3b9cc8b0fb5 0x1ac20d7c23f05ea 0x178c59582b9063a 0x15f42bd86490cae)) (q (w 0xe7c33581e50b82 0x1cdc50f89bd0952 0x3c434187db0fa2 0x209449582d711f6) (w 0x2484246873b118a 0x2c3a11fc0e5035e 0x18be317850f16c2 0xadc2c082410d61)))))))))) (q (q (w 0xdd4326831a9687 0x8dc5598b310262 0xc84196871b04b2 0x248c3178b43063a) (w 0x32d41d0886f15ae 0x7ec4258cdf0dba 0x28a406c80c7053a 0xe7c00f861b14a2)) (q (w 0x26f44da8a7d0952 0x1f443e786eb143e 0x231448a848d0fb6 0x46c490892b112a) (w 0x6bc072823f16f2 0xe58d06 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(26,128450951049373550557331463),(31,113260906021007),(34,1108004270019068039),(49,1031448023216103557),(55,126035128835749417312296977),(59,1108005919353659542),(62,4422080338314117699579800034803847),(67,7010483411371250819207),(69,9224443999131689926814),(72,6198790622437203173461),(75,66194592298161547586437254),(83,1949907),(84,62870636653085369849487502),(86,62871706577752443885592712),(87,421967749342159461738282148311800177803268),(91,100067639189659),(92,14027448510),(93,968373436358566035),(98,32039965697034236815712262),(113,1396149973036507155),(114,5111466833650099579308785602830400),(126,465523892145839736004465362548655567077382),(127,421964425521710937570674693505602948218884),(137,963859941059395735),(138,963870386419859607),(139,1139516821281816738),(140,963870386419851397),(147,389300641935207681905832873525591345864708),(148,125737324612948544522477641),(149,2150128559605231334346751075393563),(154,137453651599507),(156,62642019491828324451996733503710019609),(160,15385134050509878386741),(161,1139547610023633106),(163,1400686560898859058),(168,779213455983091866),(171,6936818032816711508108),(180,86441664383096057816621070),(192,2072805),(194,26296534901074886576562205),(212,106115489849489),(225,32040223829836485148057604),(226,139101979811997),(227,139103322169557),(228,548888),(229,123709554950289),(238,1315079681447600132),(239,1819510327638024198),(247,887308094182588581),(248,1139536064345972893),(249,1026919682631049348),(253,13909236889828251312135),(254,1324114368627269638),(258,9076843046387410460847),(259,819750800968704134),(260,1035927981531652230),(264,9335160492920990572706),(266,9002857884217955983529),(268,810716106271916062),(270,1035941177416278183),(274,32038895686789422668677150),(278,8781695134059420057773),(281,108211478896886720403791879),(283,102266259734690),(289,103374594995273491332653087),(292,130857454665901),(293,139103590490308),(294,106115691282594),(306,1135006070264832052),(308,1035945575865442438),(309,9076667383457659478173),(312,855780147206545558),(319,869296994543542434),(324,247617931981227831982626979893),(327,869296994543485073),(337,5132063717202663337532575534260376),(342,9076897086833086128275),(343,756683907134595081),(357,2109625640725028670359478737354774),(358,16711999714),(361,6752310066280509128768),(385,684615316571127832),(387,139102651064521),(390,126035017979635242799349786),(395,1639378441399271468),(407,7084252354570109820981),(408,774702705636786200),(409,869298644079460514),(410,869298643609600157),(416,76470203226697000693252124),(422,1139514621721690274),(434,1349339381516689874353465862358704813160783897),(435,869299742987010207),(438,13208364209916567396422),(441,105015642783906),(448,1076475223330054278),(454,80273342496835),(455,139103590383803),(458,139104932954300),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,107599010100150317097787465),(470,3099395317541934088198),(471,11953940561512800755716),(474,70125667467949770584162437),(476,117111478493317),(477,22885113960),(481,954875284611965060),(482,1026932878649892996),(483,1026937276696404100),(484,1026937276964839556),(493,1135006623242092608),(494,972895731106570441),(496,127008761372873),(500,9076766473647597731975),(501,8560329705974398263431),(502,963883583378350214),(503,1035941177416278150),(504,1035945575462789254),(505,15436906723),(507,127006881947814),(508,1031443076219551945),(510,15101141152),(511,139103590326429),(518,591805464962424588981524570308),(523,12839492374438441771036),(524,1071986467646464175),(525,98964368818228),(526,139105000005820),(528,9003056068993060544681),(529,15053020595190753755202),(531,923326993851793540),(533,11437841561061196996633),(534,932334193106534532),(536,119989097627488584571437060),(537,986377388634980484),(538,15504023718),(539,119860593524899),(544,881516070503235683983752314957),(545,130567973429475023482552332),(554,13208337187768711651407),(569,123709487841433),(570,144294679154210597108698960016868626284550),(578,139100368437276),(592,134154915848339),(598,14497259716),(602,139104060375253),(609,123709554925721),(611,118761685827734),(614,12618009843414641926169),(625,1139547610493419735),(630,11437373172956055117849),(645,12986944727088527310875),(648,106113342316572),(655,16980435119),(664,122407650373614628820762655),(665,106113073053720),(666,20605184100368234123130393486581350404),(676,864774697043623989),(682,123708548317337),(689,1031448024021803144),(691,1135037413527748780),(697,76473745668178220313911507),(698,9335151505514488570013),(701,1062977070777794724),(704,6247229765882061438279230744051718),(708,108202919607636520111628361),(709,1031448023216292015),(712,13208337187768711503919),(713,1076488417469587590),(714,136904768676053),(718,589329584920792349826102902918),(720,1071984270166769830),(728,16510312603),(733,13208413748962578186278),(738,139104999874621),(745,1603340298196131876),(749,119687567144360528807575596),(750,1396220899052937269),(751,14647097636781151109126),(752,8296352310013454361379438493581316),(756,201218077605934),(766,126456656355462),(768,16980025517),(781,125907236135081),(787,1139548161054253213),(797,1878068121400131634),(802,9335115451425279418518),(803,13208413752811003355174),(842,1819522427433730106),(848,74357940935341591244529842),(859,1013428677374386321),(861,16980476092),(862,123709353615513),(863,7084401004151520624668),(867,1949886),(868,9298185943824139460677),(869,1126035162276544687),(875,1751936540138848260),(876,1265559329550417942),(877,1769950938648330244),(878,1787965337157812228),(879,1139547610291798184),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,945855437886111891),(884,113945243463828613737652292),(885,3547445),(886,1860016886029533206),(887,1139510773430009884),(889,3481873),(890,26296571794562482897608708),(891,3219733),(892,74961296977421648653975576),(896,3514649),(897,3547417),(899,3514655),(900,3547423),(902,125908578640073),(904,14698561690),(906,3285287),(908,14499618272979467206722),(909,1783483730447679532),(910,14794766178158820032578),(911,1819512527466643500),(912,37480722140567033904218156),(915,14942340130748496445506),(917,3416373),(918,1071984270166999238),(919,1481701871268839432),(923,3547447),(924,8412616117600708796470),(925,864790094702878784),(926,13208413748962577801223),(927,127008761110697),(931,3547457),(932,135252682309794),(933,139102919237789),(935,869287647687991453),(936,227056332455986),(939,3481929),(940,2941257),(942,1801508028924248122),(943,1837536825943212090),(944,14610298737421724516418),(945,3187055),(946,15101264077),(947,3318111),(948,92368775725188),(949,1026900988382969956),(950,900800198816596040),(952,2941269),(953,13909236878833135034399),(954,1607835650211070020),(956,31133566489239492302766102),(959,12581165904211053658180),(962,2515281263158786803703400460992540),(967,954843394345042004),(968,864771401797632064),(971,15348127970173423058976),(972,3514721),(973,1134987379439861884),(975,963850593599782998),(977,626456904327923993936141254708),(978,12101532538946816909380),(979,4706088535477877643381044008779910),(980,16980082861),(981,1139538263033618601),(983,3481959),(984,123709555335328),(985,1139538264174731440),(986,37480722203628425615786028),(989,819735405523927094),(990,215511728767022),(992,1035908187637710950),(995,684627416702812184),(996,1860053722890649650),(997,1008886589873487968),(998,810728206269186100),(1001,3449209),(1002,123709554942105),(1003,3088743),(1006,657604719426961424),(1007,544994935452770340),(1008,16980541501),(1009,1134992872366907445),(1010,1031448024021876937),(1012,3121473),(1013,1117012568181407864),(1014,1071982620496699568),(1017,1012748896604056063545394520117),(1020,11437373174605322534943),(1025,1108012515215138985),(1026,1544768760739938326),(1032,103374594950219900188172295),(1037,1135034664748851407),(1043,139100503318690),(1044,1071984270032773325),(1052,15089756444154457636868),(1056,1040444227354894498),(1062,127557242003632),(1063,1139548161054711981),(1071,3456759802610970293228846919682433648594984964),(1074,124833028297934009629335590),(1080,139102650753183),(1081,711649014467035166),(1088,1035927428419862556),(1091,15385147564608570695757),(1093,1117003217701371920),(1095,123314344747336099095494722),(1097,1823994134915129350),(1099,8302007721203017785480),(1101,8486403092793753395252),(1102,981897982156251301),(1104,139101979844796),(1106,12102005421855090458632),(1108,15237433991081509568534),(1110,12618036865012607426579),(1112,9150598488138068525208),(1114,16980041887),(1115,129757875667113),(1116,1026940575633997924),(1118,9335151503865019818162),(1124,9335160492370966266014),(1132,53803323994527478711566364),(1138,8412670170691841892436),(1146,74961702814827057291436184),(1150,1062977069301235887),(1151,15101264079),(1158,10268532790),(1159,5030612050569196355788775116439688),(1163,8412616116501197168692),(1171,16980492519),(1174,127557309161648),(1175,9298185943824139755625),(1177,881487060305446038810458366050),(1179,3189150858733424164177580376726053472253952017),(1181,8523427190833897873570),(1182,9335151509362980856004),(1183,1134975279442591768),(1184,1108005919353659527),(1185,262468981064678267941168398340),(1186,74357424381469331744735432),(1188,1116972980930379896),(1190,16980558014),(1197,2072807),(1205,9334863205309348216862),(1212,15973408927),(1218,869283249305419806),(1223,12544240884268099321933),(1227,67797524066769768186090470068779073602),(1231,127007083511974),(1233,5030604622928960643507125721694344),(1235,12618036870511105556559),(1236,1540282755446382614),(1237,3416421),(1238,28412966809682178847457288),(1239,3579060201952221798408),(1240,108313439240333),(1241,118761685926086),(1242,3383639),(1243,2810185),(1244,3383607),(1245,18740379517029239962648584),(1246,3416445),(1247,12617996332616565071891),(1248,139102718173394),(1249,139102919524565),(1250,123709555220637),(1251,26297162157928486757777430),(1252,232759024547822918320613670929),(1253,74961702814827059573137560),(1254,1396149973036736534),(1255,11437373172956055117855),(1256,7563957791726800871560),(1257,16980476117),(1258,118761685926038),(1259,9002857884217955917961),(1260,5030594719408646324413586568118296),(1261,12617964806318856790047),(1262,10268639296),(1263,16980582636),(1264,1067452076055625780),(1265,1067469668241670228),(1266,134702322122872),(1267,139104798802156),(1268,12147957824),(1269,8006751685094735937600),(1270,977347095474798616),(1271,977347096280104984),(1272,16980541628),(1273,136901278507060),(1274,98966315139124),(1275,12581143376865792696342),(1276,8560320698775009566884),(1277,869283245211238424),(1278,92367299051604),(1279,136352395108472),(1280,15101264073),(1281,977373488384573524),(1282,16980082869),(1283,16980123829),(1284,139104932921560),(1285,1121531562716569813),(1286,9003074085041039106244),(1287,12147957880),(1288,9335097462319832473764),(1289,123709353623705),(1290,977365238222061640),(1291,977365238222078024),(1292,137455463833759),(1293,31133566520765789206003734),(1294,76473782494092579695919132),(1295,3416405),(1296,8006751703236677795904),(1297,10268180534),(1298,12953264182),(1299,824251650742419480),(1300,4295409688),(1301,8053587992),(1302,12147228696),(1303,8006751703237483102272),(1304,10268639284),(1305,139104597409980),(1306,1013427028241064089),(1307,8412724170455587283040),(1308,7121168378863580069916),(1309,3456759802610970293228846808983953707041439748),(1310,85772175147036),(1311,106113476534302),(1312,954869236693827668),(1313,118761551667401),(1314,48967399368654731382825110),(1315,123709555286176),(1316,8006589573650897764380),(1317,136905640345652),(1318,16980418748),(1319,139104663568468),(1320,10268180532),(1321,139104663273524),(1322,262470492037476332793191841836),(1323,465523892044420259741250120420371722575903),(1324,1139542110317813922),(1325,626473226745202418460998893730),(1326,7933005284632488460420),(1327,36573843245363280944029721),(1328,139104999710901),(1329,9334953321283770163254),(1330,76473782349974641499676757),(1331,139104999612573),(1332,10268098612),(1333,85772175065116),(1334,574473094970082794893887996036),(1335,92919001186358),(1336,16980222140),(1337,1121524414547656776),(1338,6641553030194527731764),(1339,7895931627206777421888),(1340,725165861937872960),(1341,725165861937872926),(1342,3383655),(1343,139102919475354),(1344,16980287676),(1345,123708548309145),(1346,1071984268623323333),(1347,136903560208470),(1348,1121512861085368344),(1349,136899398647832),(1350,9187586568371679437001),(1351,711652310518341665),(1352,16980558062),(1353,9224218816401206665373),(1354,136902151143476),(1355,1387141674270367780),(1356,1126020317460029597),(1357,1396149973036736550),(1358,1139514621251829917),(1359,3514711),(1360,2810167),(1361,76473634987712128990462130),(1362,16510787822),(1363,8412616123095850721344),(1364,136903560536150),(1365,1540282755446382662),(1366,421967749342159460831587756568784098344964),(1367,1400671166997774358),(1368,9298230997419579539660),(1369,138000387637410),(1370,70126147096801536703266948),(1371,28412966809694825110355993),(1372,8302007721202883567769),(1373,3514697),(1374,12544240884268099321929),(1375,98966516178969),(1376,869298093920936096),(1377,9298230997419579277484),(1378,7010605009111549714582),(1379,8412616116498780954676),(1380,127558852845766),(1381,1040433780048076967),(1382,851279847053607069),(1383,8560320698775009263749),(1384,120410617405597),(1385,16510730459),(1386,267426484283635819374929559620),(1388,13208332683068834390054),(1389,864776896871931929),(1390,13909313449923613081608),(1391,5030567484122617975284298913587224),(1392,11437373174605322436639),(1393,139104731644094),(1394,1396220891536605206),(1395,6715326459403781218327),(1396,12101951365465422479368),(1397,812162418105464728020863991816),(1398,8301737478828639633436),(1399,1540278906014556182),(1400,986391683225870493),(1401,1108009217821417622),(1402,1400667318371532822),(1403,1121531562716471449),(1404,9003056068993060806820),(1405,1098997070764351684),(1406,130857454641328),(1407,124825649627337670324174870),(1408,1108005919353659590),(1409,16778797239),(1410,137454927274174),(1411,1126020317795573917),(1412,10939580516),(1413,12654934849062871531528),(1414,1697908742404227094),(1415,262472306053458110236139733022),(1416,15504023750),(1417,201218077605927),(1418,1071984270166999206),(1419,108202919607636519171989542),(1420,13208364209916567396390),(1421,8301827554674377588872),(1422,12618036865013211799574),(1423,1139531116677685405),(1424,8781587041620981964945),(1425,1108016363170308258),(1426,9076870068535266418886),(1427,16779231295),(1428,881489781753752353368714264644),(1429,1396251132669911062),(1430,9297978755151536250903),(1431,9150454357554480742416),(1432,1107981177388810399),(1433,1396163717401862163),(1434,16980304062),(1435,106115690315806),(1436,13909236883231651323929),(1437,139104597016763),(1438,139102650900639),(1439,255046176679795867854066466838),(1440,981897982156210240),(1442,53199119357155448965939336),(1443,7969898756287098986646),(1444,11437260579116744433689),(1445,1695934),(1446,869298093987979421),(1447,127008023158985),(1448,120410953269398),(1449,1108003720128962710),(1450,1396163716931960851),(1451,108312969494662),(1452,4464580491881843695638),(1453,13208337187768711176199),(1454,3088741),(1455,73752887671172174255292548),(1456,108202698242201286787850313),(1457,4464580457792821968904),(1458,127558852673712),(1459,13134568226422474448964),(1460,1892542),(1461,139094932242462),(1462,134702322122836),(1463,15101173920),(1464,1139534415213011140),(1465,12617982821817683009561),(1466,881501563393400308432514744324),(1467,65893578449967793822720146),(1468,138551350992993),(1469,9298285048309339881502),(1470,11437229051169768464409),(1471,16980558031),(1472,1099004218327802025),(1473,9076653868811560337447),(1474,123708548292761),(1475,981902380337037398),(1476,252563344724350999821138575364),(1477,1108003720128938134),(1478,1531274456948449348),(1479,135252883636386),(1480,10367538587771379154952),(1481,99135754586070623149162501),(1482,981897982156111924),(1483,1117012568382709880),(1484,8560320698224448217257),(1485,1139528915372753055),(1486,15235457220),(1487,23958855784),(1488,10330568530181138620424),(1489,8412697195593711812805),(1490,16712122599),(1491,15503769769),(1492,2941239),(1493,1107981727144624287),(1494,19647073881740212246355976),(1495,16711868629),(1496,106115355779234),(1497,1387199398966370354),(1498,1139516821416091810),(1499,1108003719926571031),(1500,15385071003414905503812),(1501,586853704731496090487578239174),(1502,1842018981268332550),(1503,137455463809199),(1504,16980287693),(1505,137455463686303),(1506,136905574121688),(1507,7895918079571503816727),(1508,139104731127967),(1509,11437274089915626545177),(1510,1067478469435760772),(1511,11437445232199360462895),(1512,11437445226701466550279),(1513,1576312652513779742),(1514,1819482839713095684),(1515,30830043577577798159613956),(1516,1139541559890772130),(1517,9334903781686459678748),(1518,16980590821),(1519,136904768659657),(1520,127006546469026),(1521,9335151479123860553885),(1522,1044961021591658672),(1523,138549740380257),(1524,9076770979996205768857),(1525,1035937876733272169),(1526,134155117174980),(1527,9003056068993060610221),(1528,9003074085041173471396),(1529,138549740183617),(1530,139104597057693),(1531,272378244514564324466885181462),(1532,12654934865557425012774),(1533,1098997070630109253),(1534,16980582590),(1535,106115020161148),(1536,1139544860640583868),(1537,1135000023151853592),(1538,1062977070509400240),(1539,123709488177312),(1540,262463237744553761983627837444),(1541,12617964804669589348377),(1542,262470492295739762522475372550),(1543,139104932454559),(1544,21763099804354644795244548),(1545,3088695),(1546,981901280825409620),(1547,139105000128717),(1548,9298203975272059240620),(1549,127558852591782),(1550,9335178506762696785945),(1551,136903694917842),(1553,68009198643308840133836824),(1554,16980582638),(1555,15101263905),(1556,123709555220633),(1557,981897982155882520),(1558,138003206561927),(1559,136904298799264),(1560,16711950537),(1561,139102919516314),(1562,1728702),(1563,103374594981762692249214998),(1564,136904298463385),(1565,1556655),(1566,1581231),(1567,15237433991081979469849),(1568,1008926177124515936),(1569,9335178535357113548962),(1570,120411020517574),(1572,6715326496793754263686),(1573,15101255881),(1574,27649843304),(1575,262470492037476332790507159556),(1576,99135754523024077261185092),(1577,118761551634565),(1578,99135754568063921825587268),(1579,4464598511778850947140),(1580,1400671166997897238),(1581,28412966877252667945951263),(1582,2048231),(1583,15100805265),(1584,7121298999746992775313),(1585,16980025501),(1586,136904768757973),(1587,136905574113496),(1588,113945317250806005604073494),(1589,107598235323386772274618404),(1590,1139541559890772032),(1591,9187586568371679535305),(1592,20871848040),(1593,136905573990601),(1594,1013427028107010208),(1595,139104060186781),(1596,1139548161054351517),(1597,16980435134),(1598,36573843357968116377640985),(1599,139103590424749),(1600,93698872323617310477033496),(1601,138005085593796),(1602,139102516682909),(1603,9335178535360133603501),(1604,11437260579116945760281),(1606,1121530463204991192),(1607,123709018349725),(1608,954848888547090457),(1609,116558701961241),(1610,1026932878649892999),(1611,1556591),(1612,1121530463204942039),(1613,9335151507164830122148),(1614,4949482416688578056024804088381572),(1615,123709554942109),(1616,2040039),(1617,15101239497),(1618,123709353959584),(1619,10330505461644010897425),(1620,1013428127618572441),(1621,130303739035805),(1622,71939646596761015184359593),(1623,864795044384989340),(1624,119687567288493311217205314),(1625,125908377288905),(1626,56826646990458045380776853892007108639),(1627,136905573966025),(1628,9076870067985174806567),(1629,119688268305299409180672066),(1630,10330316306611169271816),(1631,1878051627853299780),(1632,105561438584896),(1633,17614238568164834107939210088390500358),(1634,9334502914039952408600),(1635,604186074354943536044875022504),(1636,12617996332616565317651),(1637,2150158273491421285300415744196626),(1638,1098977826827436093),(1639,42041865934182087098558184780040732696),(1640,15237474523479968129046),(1641,59485062437019034444379789088444694532),(1642,134154915864789),(1643,1035941177416278159),(1644,8301759998481479745564),(1645,16980123831),(1647,7083982109455409184792),(1648,9261364533069216522436),(1649,9113790580479540109508),(1650,1099008066954502340),(1652,122105418783589787358388268),(1653,8043708269823003770934),(1654,1126035159055171746),(1656,1013409982454349840),(1657,76170370343991457789018236),(1658,1035947774888738918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba4341813912d5 0x265a09cc0910a66 0x7ec3e88bbd143e 0x4e406988230d06) (w 0x1a5c5818001091a 0x39429d85390a6e 0x6be29e83648273 0x128c47689cb157d)) (q (w 0x1a0425b853305d2 0x34c56f423f8122 0x1a0425b84a3047e 0x1d3c40b41398272) (w 0x2074299881901b2 0x23ba11fc53b0122 0x33406982e9143a 0x4e434b8091047e))) (q (q (w 0x364299423f81ca 0xd962518ccf0637 0x23bc47682a3157d 0xd9417480d30946) (w 0x39434084b7047e 0x294209cc1390122 0xeac1ec8423177a 0x17fc25488d506da)) (q (w 0x1b1c50f8a7d0cea 0xdc43e887cf129a 0x72424688690d06 0x14dc29c853b0236) (w 0x8fe072813905ea 0xa8e00680170ed1 0x232c1b2c4f31851 0x1a0c3e88a1f157a)))) (q (q (q (w 0x8fc17a848d11a2 0x69451c423f8272 0x3645fa88448c5f 0x234c33182eb1182) (w 0x4e4072823f05ea 0x8fe066884a8273 0x1a5c412873b14ce 0x2cc239dc0e50272)) (q (w 0xdec61d474f9786 0x8da4cbc34d12d7 0x92c48c49cb86f6 0x108c1d583a11242) (w 0x287c2548bbd073e 0x28a434187d103f6 0x123429c853714a2 0x46c09c891501ca))) (q (q (w 0xa9c464424b8e76 0x18545484a1d8c9a 0x1a5c35c86bb0c7a 0x111c35a4a398ab2) (w 0x2e4568863d1682 0x1a5c1bd8c35129a 0x1f3c668892295af 0x232434180f90cea)) (q (w 0x2a7456b886f11f6 0x155c51c8a2f067a 0x3644258a790ab2 0x92c48f8a5105c6) (w 0x4e446288950e76 0x208a072c48d01ca 0x92e46f813981a6 0x1cee40c80d310d5))))) (q (q (q (q (w 0x12fa3f9c48d0fe5 0x242517c6e5005a 0x39216cc2d905ae 0x28bc5d04a798da6) (w 0x28be24680c101d6 0x2b845998839097d 0x2c3c211835f01f2 0x340098cf29073)) (q (w 0x1e6c032890e95af 0x5cc27f86e70b9a 0x29c2ad809302ea 0x182423c84650d8e) (w 0x22140d18b6f15ae 0x115c41c85050a7a 0x33460588630796 0x123425b84a3107a))) (q (q (w 0x2212049c9890d02 0x193c0e98ba10e9e 0x268c2be80490c92 0x79433585c10c36) (w 0xe841e5899312be 0x20f40498c0b0756 0x12a41cf801f05de 0x1cdc3818a1f136a)) (q (w 0x1a0c3ed87d10f9e 0x128c36788dd1226 0x394340848d096e 0x2d1a049c00114f2) (w 0x161c0fe417389e6 0xb14163835d0b0f 0xdd41aa46e78972 0x37c099815502f2)))) (q (q (q (w 0x11d422784bf15ae 0x22141bf848d1072 0x11d647c829d0ff2 0xdec1ba88bf046d) (w 0x141456b86090d8e 0x1b244af861b08ea 0x22145e98b6f0aaa 0x218c3c987f90362)) (q (w 0x1fcc0fd829d107a 0x262406980d9018e 0x1b3c46e891311f2 0x26d4254839f003e) (w 0x1f443e78737143e 0x404986830fb6 0x24e53c80e5091a 0x11d65878a2f0845))) (q (q (w 0x23b24d1c32b1089 0x392517c83101a6 0x1ac44b4adf8d9e 0xb640494b4389e6) (w 0x23e40698c02968f 0xaec56f88dd168e 0x184462140938126 0x2b7e33a8a91129a)) (q (w 0x275c315860b0699 0x207456f4b478436 0xdb41984adf8d2e 0x300e22b845b0a7e) (w 0x16ea5a3c667168d 0x243c1e584bf057e 0x1584326863b168e 0x143c40c83310e9e)))))) (q (q (q (q (q (w 0x120c60188390a7a 0x1b4c41886010b9a 0x7c1cf83ab1056 0x26d453e84a9157a) (w 0x1f443e78737143e 0x207434b86830fb6 0x123425b84a31046 0x24404980e50d02)) (q (w 0x275c48742bf8002 0xcc57286c48663 0x243e42d8b890cea 0x17341a7864d0661) (w 0x254c43d88570e9e 0x180434b86671156 0x4740ca87f68663 0x120c207804900d2))) (q (q (w 0xcc453388510b9a 0x3c41e58457035e 0x128c34b86ef1816 0x1c0c0488681096e) (w 0x2af43e789b50fb6 0x287c254839f019a 0x1b4c24686830fa2 0x1a604980e5057e)) (q (w 0x6be2e085eb0af5 0x1f4450f84a9073e 0x123441981e50d06 0xafe03480910126) (w 0xafc06684850125 0x18ea034c2d900d2 0x12fc373835b0d2a 0x1bd400180b11666)))) (q (q (q (w 0x12fa001c1c901ba 0x14f441c40b187a6 0x13cc50040dd8a7e 0x1a446888cb057f) (w 0x1a41d282ef14f2 0x1bd62798ab88663 0x12a23fbc5610ae1 0xcc624683310776)) (q (w 0x262a138c37b04e1 0x6044694839963a 0x1a4049833105de 0x205c06c882080d3) (w 0x34c4194331957e 0x37255cc8ef13af 0x68c55c873b0756 0x28bc19888b10302))) (q (q (w 0x12dc251824b0da6 0x1cdc00080930d02 0x7c3e789b50fb6 0x1a0c3e88a1f0952) (w 0x2b9624680e500d2 0x1b2e33a837b0d95 0x6c42ab84f314c5 0x237c48380d91092)) (q (w 0x1a0c3e88a1f0952 0x24c572848d00d2 0x2e145634b4794f2 0x2e144654c0391da) (w 0x256c4c04c2191a2 0xdb4614c0df02e6 0x311e22b845b097e 0x1b9c2b08c29097d))))) (q (q (q (q (w 0x311c587850f0c76 0xdb40fe46e78ff2 0x88c432845708b6 0x1f242878695161e) (w 0x254a111c71714fa 0xadc18e86e71472 0x2af461082230ad6 0x26d437580930d46)) (q (w 0x1e4c5e987cf14fa 0x7ec37187170fe6 0x31c00084a9003e 0x29ec24687d1143e) (w 0x1cdc5a3829d0ff2 0x29e407286830fb6 0x37c41c422395ca 0x28e454e82710d96))) (q (q (w 0x25fc457887d075e 0x1fe45e98a7b0446 0x1fcc14e874d0f26 0x1f6c39b80011806) (w 0x12a400f87cf136a 0x1a434187d1143e 0x1a5c572848d01ca 0x88e5a38a790126)) (q (w 0xeac06e87d510d5 0x23b456388ef09e6 0x2af457643af891a 0x3643fc885910ae) (w 0x411183af053a 0x1f3c4da87db0e6e 0x1f4450f84a9003e 0x123407280690d06)))) (q (q (q (w 0x7e5a38a7915ca 0x24a111c0fb0161 0x215a00fc01f0302 0x1d3a1d7ca7b19b2) (w 0x17ac2e0861b19c6 0x21ec45586630d2e 0x143e54e86ba88b7 0x22341b985f30662)) (q (w 0x2a743d4456b86ee 0x34c40e869586e6 0x25341bb856b0662 0x1dc42c446cb8cf2) (w 0x123456388e70952 0x173460246e78ad2 0xa3447886e70e2f 0x106c1b986030be6))) (q (q (w 0x1a8c46088ed111a 0x6c453546e78bfe 0x1d3417188d08e9b 0x215a3b8c0d90576) (w 0x20e61bb88ab0d2a 0xd061a08abd16d5 0xeac1b683d901f9 0x180c2aa8957198a)) (q (w 0x20e41a0853d196a 0x29f425480d90ee2 0x1f443e78a1f136a 0x25342ff86e70d06) (w 0x19e415d848d1522 0x1b4c365811b0392 0x3940498069003e 0x1a66108844803f))))))) (q (q (q (q (q (q (w 0x34408e88110a69 0x281c631884a8127 0x3f64cb8a0481cb 0x23ea1a0c545003d) (w 0x123463e453585d2 0x24451685350d97 0x141c58784570d9e 0x1b9e00f852b0002)) (q (w 0x34438189b508e9 0x141c34187db0f9e 0x11d629f8001003e 0x1dc604888230a6a) (w 0x30406888110dc9 0x1b72432c0f9023a 0x2ccc164803301a2 0x1c0c4da886502be))) (q (q (w 0x1a0c3ed87cf0e6e 0x20920afc0f90d96 0x1be40db88658d9e 0x128c3b8815f1062) (w 0x108c3b08681096e 0x141c29580010a7e 0x57c40b46f9803e 0x1d8421186f91092)) (q (w 0x141c29586e70a7e 0x2212373c001003e 0x262434084b711ea 0x79466646f990c6) (w 0x9e44c983830cd6 0xa6c31b8aad0882 0x1541af87f91712 0x47449588151022)))) (q (q (q (w 0x12340bf81b7036a 0x1cdc3a380f10d96 0x26ac50f87db0e06 0x1a0c3e789b50fa2) (w 0x34406086f91162 0x218c36584570f0a 0x1b9c489883d1312 0x141c34084b70946)) (q (w 0x1b9e0488001003e 0x1b9c29780cd1079 0x224407e46e7803e 0x243a37cc6e710da) (w 0x30436e85e10446 0x1e2c39b89b501a2 0x15043ed87cf0f26 0x1b2c07884570d06))) (q (q (w 0x7c283848d0606 0x20623b8c6970d46 0x115c365881d01fa 0x318c3b8852d161e) (w 0x400f85070df2 0x11d237cc3410dce 0x208c37788fb0a5a 0x11d600f86e7140e)) (q (w 0x1fe431b84410909 0x1cdc50f89ab183a 0x1e1434187db0fa2 0xd04283848d0606) (w 0x7c50386970d46 0x35c06e43038a7e 0x1f6c3e78737136a 0x108c0af88250d06))))) (q (q (q (q (w 0x11d4181852d0ec2 0x1b9c50386f90a7e 0xd0400f8507091a 0x1b3c29a40d78002) (w 0x46c46186ef127e 0x3f4489430381ae 0x21b444883030a5e 0xf6c46e4303803e)) (q (w 0xbbc03443db81ca 0x2aec001801b0806 0x1f3c3ec8737136a 0xf6c34187db0fa2) (w 0x1e343b386f70e2a 0x14ac21d843d0f12 0x141c2468b0f0a82 0xc0c08d8001003e))) (q (q (w 0x2942001c0d70682 0x318c46e40698d9e 0xe9c1fd43db85de 0xf6c42b85571492) (w 0x12fc07d80f50dae 0x1f3c3ec89b51576 0x1a420b87830d06 0xebc001845708a6)) (q (w 0x41a0801f091a 0x2312001c30301ae 0x3f4434430397fe 0xe9e177888911ba) (w 0x35c00f80030a5e 0xf6e367891e8007 0x35a21dc06901ad 0xcc062443d94d2)))) (q (q (q (w 0x26d44228ae1097e 0x1f6c3e78a670e6e 0x237418186830d2e 0x3e429f801f091a) (w 0xc21d843d05de 0x21ba001c00101ae 0x1b3c3c840d78d9e 0xe16c80028607)) (q (w 0x32ec211815f161d 0x7c28385230a56 0x24a0afc6cb08ae 0x3c428385470a42) (w 0x1c0c39b86cb08ae 0x1a0c3e789b50fb6 0x18dc220841a8127 0x6dc43588e11796))) (q (q (w 0x33419887850346 0x1b2c22b8507091a 0x26ac50f87db0e6e 0x24c47686830fa2) (w 0x7c471882102be 0x57c04988ed1162 0x1a0425b84a31042 0x24e00188e3003e)) (q (w 0x24a21dc6cf11c1 0x1514476443d80d2 0x2d0a23ac003003e 0x317425f889b0796) (w 0x3e434187cf136a 0x230424681a710d6 0x14b617a88e0890b 0x276c06f827110d5)))))) (q (q (q (q (q (w 0x147c478889b163a 0x28e22a3c8e7091a 0x88c06246cb953a 0xe943d146e7891a) (w 0x211c37387a5073e 0x1f6455d837f11c6 0x14b434187cf136a 0x155c27988e71182)) (q (w 0x10f447c8697090a 0xc23a8093003e 0x1f3c4da85470d96 0x12142ab84f30d06) (w 0x10f447c869708ea 0x24e001888d0126 0x1b94381804b0239 0x108c06880c10fb6))) (q (q (w 0x1ff429f80eb0d06 0x5fc0d181b510d6 0x128c41088b111c6 0x23b42838681096e) (w 0x14bc423852b0682 0x10ea21ec003003e 0x24c46f843d05be 0x15ac36242df8006)) (q (w 0x4a221ec6790d2e 0xb8c21e4475943e 0x24c46f82df11f2 0x28ba001c0031182) (w 0x148c00180938562 0xbd446842df803e 0xf6c00f852305be 0x8da16fc01f0a46)))) (q (q (q (w 0x8841edc283051a 0xd04517443d8b9a 0x21ba242c0030562 0x212a296c62f033a) (w 0xb8c483452f85ea 0x12141a0854791a2 0x15045de87928ad7 0x1fcc3c345418a0e)) (q (w 0x12340fd8541082e 0x1b9e17a891e8c5f 0x46c0e4862f0ff2 0x3643ed8737053a) (w 0xd04468856b0d06 0xc00f82df090a 0x68c0db886e85bf 0x121651388228683))) (q (q (w 0x12122b5c0d30005 0x1bde048856b0d9e 0x20f44a683770d29 0x205c41186790dee) (w 0xc06c856b103a 0x6ec0d8884a8ad7 0x1b3c511856a8d2b 0xfec01685408def)) (q (w 0x1f6455d87a50806 0x1c5653189128df3 0xf44365851f1215 0x119c480871507f6) (w 0x244c2ab855909e6 0x1f6455d88910dee 0xb7c2b5874d0d06 0x2c607b80b08e2b))))) (q (q (q (q (w 0x23744a683770d95 0x1bdc17186791112 0xb7c2b5874d0e2a 0xa07bc56b14d6) (w 0x209207bc0f701b2 0x12dc251881713b2 0x1be22b5c5430d02 0xd8c0ef46f7894e)) (q (w 0x273c29882c7163a 0x119c46586f701f2 0x150c2ab855909e6 0x1cdc14e848d03f6) (w 0x1a0c3e789b50fb6 0x57c2b586950a56 0xc07b82bb0002 0x24620efc2df003e))) (q (q (w 0x1bdc34146f985ea 0xaec0008b0f08a6 0x155437c852b0a0e 0x57c2b586950a86) (w 0xc07b82bb0002 0x57e0ef82df003e 0x141c29f87f30845 0x14ac34182bb0002)) (q (w 0x77c367815e83bf 0x57e00180f7003e 0x1d7c38985870f91 0x36c06387f30db6) (w 0xb1c25f836306c2 0x57c31780f9139e 0xb7c2a1801f0a0e 0x414e848d03f6)))) (q (q (q (w 0x26d43ed87370576 0xc07b86830f9e 0x2092001c00301b2 0xb6429a401f8a66) (w 0x57e16e88e081ef 0x3de04880f711be 0x34c51441df8da6 0xd24149838a85bf)) (q (w 0x1b4c16f81de8a67 0xb7e0788b5883bf 0x24436685331079 0x36440b88190342) (w 0x1cdc07c8c81104a 0x7c34187db16b2 0x77c36982df104a 0x118436041df8006))) (q (q (w 0x191229ac2690a67 0x173420845558be6 0x1854305850e8823 0xe2c5628bb08a1f) (w 0x230406c88450692 0x222436688dd13d2 0x231443481a506e2 0x288c5ac80df01f2)) (q (w 0x9a20d2c00303be 0x77a2b5c0470b2e 0x305a2c3c1a505ea 0x18be33385978d2e) (w 0x11f45a081331489 0x1ac2e6840f08ee 0x85c0d74645912a 0x191427c8aa70246)))))))) (q (q (q (q (q (q (q (w 0xe7c42583cb0a5a 0x26d425480d90976 0x1a0c3e887cf143e 0x37c07c886f14a2) (w 0x12dc2518b7916b2 0x288c2a18681091a 0x161c0d2800303be 0x248c3058cac835f)) (q (w 0x269c3d5833d153a 0x1914447840914ca 0x1ac2e687f30246 0x14b41e58cc31232) (w 0x37c07c84bb10de 0x7ec3e78b59136a 0x1a5c07288e10d06 0x148c292892b1096))) (q (q (w 0x6942c38895035e 0x724001848d1446 0x2e0a072c1df0236 0x235411b8b190556) (w 0x2f6463d85ff0c16 0x6042aa88d306e6 0x31ea0d2c6791112 0x3920d7c99f0bba)) (q (w 0xb7c00f40e58da6 0x2b8a00fc00301ee 0x1ae207bc6750c22 0x85e33381df869a) (w 0x1bba00fca51003d 0xaae4118913019a 0x86607586cf0431 0xaae16c86cf0555)))) (q (q (q (w 0x2d6415582191041 0x20f210cc01f0006 0x3e440c86cf01fa 0xb7c40e882116b2) (w 0x86600f80030432 0x2d6453480f9074d 0xc00f82190d9e 0x123455e841a8557)) (q (w 0x21ac0d3817311ce 0x1f4406f80f9143e 0x23b4534868316b2 0x86436782ab1182) (w 0xb6600180e5003e 0xe9e24185cd0c55 0x312296ca690431 0x1b2c42340c5879a))) (q (q (w 0x12ec27988e7018a 0x69c4da855704e2 0x3ec341886b0f9e 0x2d6406f852d01f2) (w 0xaac44688ed11f2 0x46c0e486cf05b2 0xc246801f0432 0xb7448f401f81ca)) (q (w 0x24c00f40c591a2 0x1b9c468421981ca 0x3942a382188557 0x18ec349871e85b3) (w 0xf5c2b08bcf0846 0xc8c0eb82b68a5b 0x14b40d789808647 0x1f4424683ab0646))))) (q (q (q (q (w 0x1a0c3ed86eb0e6e 0x1b8c5de829d0796 0x25fa0d7c93901b6 0x23441cf81af08b6) (w 0x110429641af9312 0x1cdc24683230ac2 0x26ac50f87db0dd6 0x116e14e86830fa2)) (q (w 0x25fa284c5090c75 0x105c5c4845b0302 0x12341fa81af0952 0x3644c487d1143e) (w 0x1e1c06d86e30d06 0x26020d7c939177a 0xf4410f82131836 0x6bc27c89530246))) (q (q (w 0x234434084b70946 0x3d406c83af0796 0xc436782d901f2 0x1f3c06f89b50976) (w 0x864155868316b2 0x7c0728003091a 0x2440698484835f 0x9fc1c54213803e)) (q (w 0x9c419883350262 0x20644fd8c8102f2 0x1f6c06f80f90e6e 0x1a0c40e882516b2) (w 0x394001821305be 0x246048801f0562 0x2532109c81d0aa9 0x19e4109821986e6)))) (q (q (q (w 0x92c198881d107a 0x1b3c06f82b101a6 0x7c048800316b2 0x24636780908427) (w 0x20f413fc2710d95 0x68c40e80df0122 0x20640d780d9102e 0xb7c00f8b5901f2)) (q (w 0x288c048c0030426 0x8dc123815a8427 0x5e419a81310716 0x21a4422837104e2) (w 0x18ea098c889118a 0x2af466582890d1e 0x1be41e68cbb0952 0x26d425d813102e6))) (q (q (w 0x1f3c36e80df01f2 0x1a0c0fd8b590fa2 0xc2468213053a 0x36c063811b0392) (w 0x24400f80d90d2a 0x1b2a0fdc3bb035e 0x24ac49182138a3e 0x14bc34a82f5112a)) (q (w 0x12ec0b986f907a2 0x37c07c89b50262 0x288c3418b590f9e 0x123406c869503f6) (w 0x2440d7801f0006 0x23740d288448263 0x7fc54e41a59186 0x16cc2b289f10b3e)))))) (q (q (q (q (q (w 0x310a0fdc6750cc6 0x180c401872d0c82 0x242c33a8c7b0b72 0x244c480869707a2) (w 0x5cc17183cb1122 0x29f406f81a50e9a 0x36436786830f9e 0x21a413f8844834b)) (q (w 0x18920ffc88911ba 0x91e2dc8603051a 0x257c1e88ba71335 0xa2606f81730796) (w 0x21d4138889f0d95 0x55418a8c7a85b3 0x2a6a16fca9d046e 0xeee0fe871f06b6))) (q (q (w 0x96454e87a905bd 0x7ec43e83230776 0x7ee14e827f10fe 0xf440fd8c5d1165) (w 0x1cdc144869705b2 0x1b8c1e587db0dd6 0xc406d86db0e26 0x5cc063811b0392)) (q (w 0xebc06f86cf03fe 0x26d425d81a501f2 0x6bc24686830f9e 0x364001813116b2) (w 0xc604880e5003e 0x1a5c1e88c5d10b5 0x5cc018886310a2 0x69407c83af03fe)))) (q (q (q (w 0x12ec36780df01b2 0x123434187cf136a 0x244098800316b2 0xe072801f035e) (w 0x33aa00fc0130545 0x7f2018c2e30026 0x344372409184b6 0x158422040e58182)) (q (w 0x1562098c9ab143e 0x1b7465d417388f2 0x69625480c701b6 0x6be1e88b0b0975) (w 0x17042f5866319c1 0x174c4c641fb97ba 0x21720fec1d503ca 0x199c06682b9069e))) (q (q (w 0xa6c0fe86cf1342 0x24943e889ab0c76 0xbbc1748683106e 0x235c2eb85d9091a) (w 0x1f3a0fec00311e6 0xa2614e86830ea2 0xa2448680d3106d 0xe246800303fa)) (q (w 0x7f643080cd1075 0x2af2144c39f081d 0x78c50842a388ea 0x404082894885b3) (w 0x416303859a8203 0xb7e11b8ab31525 0x26e44da80d101b9 0x2e8437e86fb110e))))) (q (q (q (q (w 0x3c424680551392 0x6d40e540dd8316 0xebe1248ab28397 0x21821ddcbf91815) (w 0x2af2220c52514ce 0x15e222dc48d13ee 0x8da23ac5eb0b82 0x8cc37244858bf2)) (q (w 0x15c228fc9a70846 0xcc5c4452d8eea 0x14be39882c48067 0xb2e1ec81f90595) (w 0x147e4da8a7d0a3d 0x108a2a3c77f0951 0x3c4165852b01ca 0x327c4414555891a))) (q (q (w 0x13fc0e5881301ba 0x261c25b84a312ba 0x376001883b03fa 0x9241418ab318b9) (w 0xbc445d8603074e 0x2ab22c3c5cd0906 0x26ac2b680d10bce 0x302c3c0877b0e6e)) (q (w 0x1234165855507ae 0x129c2b0851d01e2 0x266447a888306be 0x128c0fe80dd0b0e) (w 0x20ec1748929096e 0xc17889871322 0x167e06688608aab 0x27944d286970c4e)))) (q (q (q (w 0xc178883b0aaa 0x88c1e98b0a8aab 0x22340bf82128b67 0x2e4408e45d391f2) (w 0x17661378a9c8baf 0x2cc22eec1e70785 0x123415145f99756 0xb5c48842a38ac2)) (q (w 0x2ee2313c2f10006 0xa8c09486458d56 0x2662094c3a50ac2 0x183c49342a398ba) (w 0xf2c60d89988d1f 0x26ec6058b1d03ea 0x220c37d835f136a 0x65402a81a3023a))) (q (q (w 0x72c2e088130aae 0x257406e84ff1322 0x424684b70946 0x7f407889870576) (w 0x1ac206ec0031076 0x2ab431983290bce 0x1e043f387371796 0xaec00089a9187e)) (q (w 0x72e07880d106be 0x108c1d585e50a8d 0x3940e5853f0a7a 0x1584441835f0596) (w 0x128c4c8855511ea 0xaec000848d096e 0x7f42c3899901e2 0x20ec4c382e91252))))))) (q (q (q (q (q (q (w 0xa0c3f640e58006 0xdf436241cb8c16 0xae43268653054e 0x22ec0fe8acd0576) (w 0x19ac0f288f50396 0x128c0fe80dd01ca 0xba44948987096e 0x299c0fe40dd8006)) (q (w 0x3744d280e58d2e 0x37600186271462 0xc36882e91251 0x155622d82a28a8f) (w 0x167a2c3c37507b5 0x193410a43ff87fe 0x1fac304884d1522 0x25741a7874b0b9a))) (q (q (w 0xffc4c8855503fa 0x1104177883b01e2 0x26944f2862f0d2e 0xc31380dd0a8e) (w 0x856322877a81bb 0x2b0a06ec2f101b9 0xcd41a2834f8c16 0x4a450088e687ff)) (q (w 0x190434482cd11e2 0xc36888ed11ee 0x116c10a8b1c8253 0x23c210ac48d0ac2) (w 0x239c5638215174a 0x23bc0948bc509e2 0x208407888f70cde 0x1b4447680031462)))) (q (q (q (w 0x154200412991f2 0x156462f84670ffa 0x2c743be87570883 0x1ff222dc48d01e2) (w 0x6d408e854780aa 0x1c0c22d859f82fe 0x23c444d8b1d0f02 0x28c441080f1157e)) (q (w 0x2f1427888e7091a 0xb9446f81290cba 0x238436888ed0b96 0xc47b88f905ee) (w 0x1594166445b81ba 0x23842e5812908b6 0x23dc17282f711be 0x412094c00301ba))) (q (q (w 0x2a42166c2371596 0x1ae43378a9d0c16 0x23dc32d8697111a 0x28c44108abf0006) (w 0x37606e80030252 0x2f12094cc0f1191 0x310c4a6445b89e2 0x18ec15985708c4f)) (q (w 0xf3458745719356 0x18be24684bf1352 0x191631e86490af9 0x26a416384570065) (w 0xce14e848d097e 0xf4c2d9802b138d 0x31544db89a888af 0x2ef436e888f1962))))) (q (q (q (q (w 0x115c29080c701b6 0x16ce246829d074a 0x14ec326c35f18b5 0xb1c12d82248d13) (w 0xc171883a844b 0x295c05881a48d27 0x14fc29e8a1f153e 0x273c62d87310e6a)) (q (w 0x155a058c48d06be 0x36443081b10242 0x696001898701ba 0x1a564f78a4712b9) (w 0x69600181a51075 0x1faa373c3751589 0x29142ac813308f2 0x261c0d88b6f1176))) (q (q (w 0x251c05880031106 0x1a4c48880d910c2 0x20ec06e89a51252 0x6c434a81a50006) (w 0x3744c380d910c2 0x24a436880031076 0x3720d2c003134a 0x6960d2869381a6)) (q (w 0x69434ac37f1455 0x11f431641a58006 0x37406981a48ddf 0x54a37bc2e5034b) (w 0x4cc3a7815504a2 0x207440d8c2b0d3a 0x3144211425196de 0x119c3be8bbd0eae)))) (q (q (q (w 0x129c2ac862f08ae 0x150c246852b0a3a 0xf2c564462f853a 0x1be658e84bf106a) (w 0xd6c1ae82410385 0xb1459582b70d62 0x1dec39b86eb137a 0x123431786f90f02)) (q (w 0x36c2b48327053a 0x1c01187a68387 0x78c2f783c3048e 0x1b9c59883db0c36) (w 0x37c0e1427184e2 0x128c1fa825104e2 0x40ae866f0b96 0x36440b8b6f103a))) (q (q (w 0xbec06e82e51046 0x27bc52341c3834a 0xc41281c31056 0x34c0d282fb0a86) (w 0x30bc41541c381ba 0x206437b88230162 0xbec06e81c9104a 0x70e34981c3034a)) (q (w 0xf2c13a8bbb1809 0x1d0432e84bf0706 0x26e42418bc5153e 0x3e441589ef0e6a) (w 0x206405887f906be 0xa7406c88170346 0x209437b83271046 0xc24684a30392)))))) (q (q (q (q (q (w 0xbec2e5854301ba 0x34c0e1817f034a 0xa743fc40b181ba 0x946069883c8387) (w 0x69406e82fb0162 0x276c55087f88163 0x12fe17d883c84e3 0x27ba317c13302a5)) (q (w 0x1b444a946938da2 0x1b4417d88308def 0x2c406e80d3034a 0x2c40018a2a8163) (w 0x692058c0dd01a6 0x37406980b1097e 0x313a058c1a505ee 0x30ba0d2c3d907ae))) (q (q (w 0x7e460443d78346 0x1c5601584008df3 0x1d741ad82cb1779 0x4c431d84230e3a) (w 0xa7405886a3091a 0x1fe2098c56101ba 0x14ba165c53b18b2 0x4c606e829d0262)) (q (w 0x1c52165c0f90595 0xf4c3be89c70eae 0xa0411b42238446 0x20144d442818516) (w 0x15041af81308517 0x123455e8507082e 0x27dc05886a301ba 0x2c424682131332)))) (q (q (q (w 0x21844c388bb128e 0x88c5de87870006 0x244423389ef053a 0x6c417185590aae) (w 0x37424680d910c2 0xc4c3883b128e 0x3e413f88828263 0x6c4111c2e31222)) (q (w 0xc45d80d910c2 0x261c515813101be 0xc41d80b101ba 0x7e41ec89c68263) (w 0x2ef420bc2a304ff 0x1a5c4a3848d111e 0x141e45a8911053a 0x8cc1ad835d1811))) (q (q (w 0x29f416283230066 0x1dbc39b86eb136a 0x251c28384a90eee 0x2c445a8911053a) (w 0x36c0638003091a 0x16cc2aa403381ba 0x244434b894701ba 0x14ec44180b1116a)) (q (w 0x105c36e45078006 0x141c01983ab1962 0x14e44a380c701b6 0x22d4488829d0d2e) (w 0x37429d88830162 0x17a2019c003091a 0x266420bc36d179e 0x1dbc39b8a7d18ba))))) (q (q (q (q (w 0x108c1d584a90eee 0xa744a387c5111e 0xcc25c80fb177a 0x1a5c45a89111456) (w 0x14ec29c85371106 0x2c406e848d0262 0x176a019c003128e 0x1de414586dd03ae)) (q (w 0x9644cc829d08ae 0xb8c36582131222 0x12342ab89ef074a 0x31c01988bb128e) (w 0x21840d880b101b6 0x20ec4c380dd01b2 0x4c60018a2b0006 0x115e44180f914dd))) (q (q (w 0x6c406f88bb0445 0x2c406e80d910c2 0x4c400189871076 0x9fc63d89988263) (w 0x123406380db0dc6 0xc8c38f829d128e 0xd641ad835d0dd6 0xa744d4828b0f02)) (q (w 0x37400182e31222 0xc41d8a2b0162 0xc5c2b642238066 0x147c39487a10646) (w 0x1464253829d0ac2 0x2c4351848d0a42 0xa2e06e80db018e 0x2b8a25cc35b19d1)))) (q (q (q (w 0x141e33a861106f6 0x48c02481af0545 0x12344ae84f9074a 0x6be25b84a30006) (w 0x1c7c0fa83050879 0x75c39b8bcf015e 0x12a4296877703aa 0x36c06386e3053a)) (q (w 0x75421e44f98ac2 0x1d742b781f5060a 0x1cdc31d8317015e 0x1e843c0877b0646) (w 0x108c28f89a70e52 0x15843dc8005053a 0x1cdc3d78416800b 0xf2c55587810efa))) (q (q (w 0x107c2828b97081e 0x13e41cf83ab000a 0x17344ad89990516 0x1ee43e281af00d6) (w 0x29bc14e80fb177a 0x22ec4a386a3091a 0x1a5c06f85430006 0x37406d80c70162)) (q (w 0x140ce8456800b 0xc06e80d910c2 0xcc09882231456 0x2642002c0031076) (w 0x2a744f840338302 0x2c40028032815f 0x193c23a40058006 0x27c2098c66317ba))))))))) (q (q (q (q (q (q (q (q (w 0x32bc31341af8c82 0x37406980048447 0xa2e17d8822800b 0x317a182c4f50ab5) (w 0xbec27d43ab8356 0xa2e172828a882f 0x26ac2b8868d1651 0x14069828a883f)) (q (w 0x2a7435c428b81ba 0xdee1bd8c4288af 0x13e6198881d015d 0x196c17d8adf1069) (w 0x14b62ff8a908a3f 0xe9420f87ad0b12 0x19bc32d848d0ac2 0x13e4607873a8a5f))) (q (q (w 0xac41e8827105f6 0x20aa27cc29d0cb6 0x27bc34582fb0b9e 0xc28f866f09f2) (w 0x2f0c22b44f98cb6 0x19bc29bc81d0d2e 0xbec40b88190cb6 0x2c427c80d90596)) (q (w 0x374145829d000a 0x107a058c0dd01a6 0x11d2145c561074a 0x1c1e1441f839a) (w 0x1b141378c4289f3 0x1a5c33785398d82 0x196c17b88950a83 0x3ee07d827e8aab)))) (q (q (q (w 0x93213fc4f71195 0xc4c32c44f798fe 0xb8617088c28ae3 0x196c4f883851299) (w 0x170c63743858cde 0x15541c288c48b67 0x155617b881e870b 0x24022e1c5f30499)) (q (w 0x207a2edc90709e2 0x6b4434427f84fe 0x1906302862a8c23 0x2282365c11713e1) (w 0x9c0f783c3068e 0x17ac2d785770af2 0x236a0f7c5650cc6 0x1c561c28003000a))) (q (q (w 0x180c63d85c30c49 0x22841e145c397c2 0x236a0f6c1ed0e3b 0x170c41a474b85d2) (w 0x1d3638a85a5103a 0xecc44e84770c59 0x15e42bb86991762 0x1d763318c9a8ea3)) (q (w 0x10741c7864f0ea1 0x23523a8c5eb0cc6 0x22242e1475f85ea 0x1d343af82f50b4a) (w 0xbd440e47158e2a 0x1d9e2d285c28e9b 0x15e42bb834303d9 0x198c2b285eb03de))))) (q (q (q (q (w 0x7b62d28beb11a6 0x17ac0f3871d0aed 0x7be331856508ea 0x1c5441b82f511ad) (w 0x20ac3a888328e2b 0x1d44469471d903a 0xbd43a8c8cb1112 0x169c00185a50e3a)) (q (w 0x1c7638a8a2b0006 0xd2406c8a3d102d 0x2944410476f8e3a 0x1c7638e83430ede) (w 0x1c7451585ab0005 0x16dc2e147158e2a 0x1d2e3a588f68e3b 0x45c1a3824d01ed))) (q (q (w 0x1dbe331899081ef 0x236c06982e911ed 0x1db23b8c3850e2a 0x1dd600b800d0026) (w 0x1d9c3bbc5a711a9 0x1d462d288890ea2 0x2e3a3b3ccdb0601 0x1aec2f989f10c7a)) (q (w 0x1df6069888c8ef3 0x1d423bcc7150ef2 0x22223a8c00305d2 0x1d443bc477f85d2) (w 0xd0c55f47518ee2 0x1d4638a87510692 0x7bc3128607022d 0x245c47889e10526)))) (q (q (q (w 0x7be2d286a3111a 0x7ba1c7c38f1761 0x7b42d5871501a6 0xc3a883f50b5a) (w 0x7b417484a30ee2 0xfd43b880030b5a 0x33020f6c4a30ea2 0x256c49181ef8b4e)) (q (w 0xe1449480030d46 0x17cc12341ed83da 0xb3633a82cc848f 0x8da1c2c4770c81) (w 0xdd411b46418be6 0xe5463d85070be6 0x4cc03c87ea8a0f 0x145a03cc15502b6))) (q (q (w 0x556321863f026e 0x2a741a8860b17b1 0x34c13f8bc486a3 0x232c2e4865b1182) (w 0x116e32d845a84ff 0x272a13fc27f11b5 0xf2c56a471586ea 0xbf23a8c4670bc6)) (q (w 0x16d62da8c8d09ea 0xb9c3b8c0d3103d 0x21a444485068ef3 0x1de446181ed0d12) (w 0x141c5e48a9c8a0f 0x36442288890ce2 0x230c0f6868910d2 0x16a429745078ef2)))))) (q (q (q (q (q (w 0x14bc28388d48a5f 0x69c23383048a0f 0x9c43aa886907f6 0x23542d483d10516) (w 0x207c28388d10b6a 0x1de4461829d01a6 0x7b41bf848d074a 0x234a145c8c10cb6)) (q (w 0x9fe13f828b0dbe 0x236a145c5af17e1 0x1a6c242427f84fe 0xc1654e86b90d76) (w 0x2a7411b85fb0d75 0x141e3358574890b 0x11d2297c65d0b65 0x74c20f44758cc6))) (q (q (w 0x81633e8204883f 0x1c821c9c3931285 0x124c5b94575847a 0xb7e56682de8b67) (w 0x2872182c6630609 0xe440d245b5854a 0xe460ce8a44834b 0x24da135c37104d5)) (q (w 0x141c0f841838306 0x107e331841e83e3 0xffa283c5a90b11 0xbcc40f43ff8692) (w 0x17ee16d88c28b13 0x16942e789590161 0x13c406988e68ce3 0x7b4338865b178a)))) (q (q (q (w 0x11dc306862a8ce3 0x1a261e1857a8cfb 0x20dc05885a90a3d 0x604419451f83da) (w 0xdcc3a446df85f6 0x1b1a3bcc6790e43 0x161e304884d0b0e 0x16323c1c96b015d)) (q (w 0x16a401947859752 0x1bea019cc5d1332 0x155c4c346ed8dda 0x1e2606688448f0f) (w 0x3c41dd8637138d 0x4c59888728777 0x182c21b800d002e 0x1e2e3378a910c12))) (q (q (w 0x1e3640e80cd1085 0x207a3c9c2670869 0x1e8e17987898f12 0x18aa3d2c1a30ab1) (w 0x1e8a3d6cc4304c6 0x9fe13f869714ce 0x1e8e47780d910b1 0x32bc4a6830f06f9)) (q (w 0x9fe13f88da8f73 0x14dc069888d015d 0x1a5c198865b1786 0x319c47845378cde) (w 0x9fc47980dd0b52 0x27c28547ed8cb6 0x1c14378812d00ae 0x59401586dd0dae))))) (q (q (q (q (w 0x1c245d08ae102d2 0x1e0437d87950e6e 0xb2c25e8c3f053e 0x1234172824b06be) (w 0x7b454783310292 0x3040688a2f0a76 0x238c29b873b01d6 0x92a02bc0d304fe)) (q (w 0x9fc410864d05ca 0x14dc39d853b03da 0xfd402b409f945e 0x13ec5044057813e) (w 0x3742d2805709f7 0x12dc04f80d311e6 0x19c202bc27f0946 0x27e02b827f07ea))) (q (q (w 0x174c3fe8703194d 0x18ac60584870f02 0x1a1440186070796 0x16a447880af0506) (w 0x12343518ab90fda 0x92c078888d0662 0x23cc06e85a505ca 0x239c32d805704fe)) (q (w 0x4a204fc0d3013e 0x27c18282310cde 0x9fc069888d05ca 0x27e19881ed06fe) (w 0x169422d851f1055 0x9fc0f688370162 0x9fa02bc09f00ae 0xbec02b809f0dbe)))) (q (q (q (w 0x33442d405784fe 0xbc402b409f906a 0x22ec057405784fe 0x161c03c874e8163) (w 0x25ac54e80b10c7a 0x142d288bb0d2e 0x220c0ce895d133a 0x29bc0f6829d0596)) (q (w 0x20ec06c886104fe 0x23dc4c3805701a6 0x283c072407980ae 0x1e603c80b180ae) (w 0x9fc00286970065 0xce02b8079133a 0x6c42a189ef0f0d 0x20ec01980d910c2))) (q (q (w 0x266203cc05701a6 0x2f744c885a90426 0x6c44ce80051176 0x9fc01980d910c2) (w 0x1a5c03c80d31076 0x2c402b88f700ae 0xce3bb88d2800b 0x15e46585ad11a5)) (q (w 0x14001895b0065 0x91c1b940798302 0x8b416640b198f6 0x74c39f40e587b6) (w 0x169c47840b18162 0x28dc4c0412991de 0x7b400186d3048f 0x216a0f6c95b000a))))))) (q (q (q (q (q (q (w 0x34c41a8b8501b2 0xc2d685a712ae 0x2e143d1424b800a 0x16ac06989551066) (w 0x4a40f6824b1316 0x7b6002800312b6 0xa2c21a820b116d 0x7b2125c5eb0cc6)) (q (w 0x169c41a41ed8302 0x169c42c427f9066 0xd3459d82368597 0x169c45943058cce) (w 0x169c4ab4373915e 0x16ac4c5450b8b5a 0x2c5228fc50b12aa 0x14de0e781d30c06))) (q (q (w 0x1a8c63182cb1101 0xc4ad827f019a 0x1e417781ed000a 0x794098400583da) (w 0x1603c81ed000a 0x3dc4f84079919a 0x1a5c42789d281ef 0x98c11b41318cca)) (q (w 0x15940f38ace83db 0x161e22283c48597 0x212a22bc66508ad 0x6d462f43418682) (w 0x4c00b83968ba7 0x19c61e083bd086e 0x5c36fc39b0965 0x10dc009800d1746)))) (q (q (q (w 0x13c1e989ac8de3 0x2a623bbc0ef0e7f 0x329a3c3c6990932 0x4d400b47a3832a) (w 0x1fce1a88a708fdb 0x3322402c0f115cd 0x224052484f892a 0xa2e331828a8113)) (q (w 0x88402184a11291 0xe0c08c81d504ea 0x1cac3a08123056e 0xd7c4e787311372) (w 0x173433284b702ba 0x466488829d00d6 0x40411b831102f1 0xee409886b91886))) (q (q (w 0x25ac34b88bb0cca 0x40408c88828203 0x1fac24c84ae8203 0x199442689d30be2) (w 0x185c36341198b9a 0x115c0e0837513a6 0x46414a828307b6 0xdfc08086971176)) (q (w 0x40646d86970b8a 0x236a08cc4991179 0x28341fc41c185c6 0x19942f583b70b7e) (w 0xfe6065883a86eb 0x1286642886113fe 0x122e25e848b1381 0x14ec5e58735153e))))) (q (q (q (q (w 0x218243ec29d01e2 0x21f444180cb0f06 0x21823c1c8bb0cca 0x24444f883510196) (w 0x24a445d86650f06 0xf44080895c8f07 0x1fe439a8a9f0982 0x150c29d818f01f2)) (q (w 0x1b1a080c29d0576 0x270c3f5860906f6 0x220c34b88bb0cca 0x1faa080cbc10202) (w 0x1b1c32586090a2e 0x21f65e08697129a 0x26643c181011075 0x310a080c4a11252))) (q (q (w 0x220633288bb0d2e 0x20ec08081c11221 0x2202080c4a10f06 0x4020e0c91106ee) (w 0xad43ef410192b6 0x107451988590bc6 0x28ea1bbc697063a 0xadc2c8836103ae)) (q (w 0x1cdc3758a7d187e 0x158434187db0f9e 0x2fc0c088590b4e 0x20fc29d8377019e) (w 0xa7433280cb10ba 0xdde15d8c850002 0xddc2c8c0cb10b5 0x16143414377990a)))) (q (q (q (w 0x26d445487d10982 0x12ba3c1c7290e56 0xd1c12682110c96 0x210a3efc6651502) (w 0x216640e883f8196 0x234a3efcc850fbe 0x1c7c46581d706ea 0xd8437183d111ae)) (q (w 0x273c11984c103ee 0x1cdc4da8a7d1152 0x434187db0f9e 0xca42ec0f90576) (w 0x35442e8beb06ea 0xbd43f082b70186 0x199429d80f90f06 0x14443af8a3f053a))) (q (q (w 0x29643634511990a 0x1d7e1b8866513e2 0x1d3444445118a22 0x1f7c08d85110f07) (w 0x1f3c4da848a8a23 0xdd448c448b8d06 0x122c2d385ab1242 0xd4a1bac0f90a76)) (q (w 0x145c09886b9027a 0x2d2c3628b410c96 0x2f044b584570cca 0x310c3efc8950d2e) (w 0xdd443787e192d6 0x199428888951246 0x21221bac6970562 0x84433c88230196)))))) (q (q (q (q (q (w 0x224408982d28a23 0x217611481d1039e 0x27c41a3824d0a21 0x12dc42e8c850cca) (w 0x21761ba8a250a23 0x74c4488119086d 0xdc45a5875f03a2 0xdd45e0866510ba)) (q (w 0x7be35181ee8233 0x122e29d80eb0915 0x19e444a86970c4d 0x209417188c48c4f) (w 0x248c43781ef0916 0x7be1ba811911f6 0x23ec0f783790fbd 0x317415883750232))) (q (q (w 0x40634b81010da6 0x46648882dd11b5 0x30ea0f7c7730d05 0xdd61a38117049a) (w 0xbd41ba80cb1039 0x1442245c66513e2 0x32141bf881706ee 0x27c21bbc48b05ea)) (q (w 0x22241bac66506ea 0x1d7a1bbc95b06ee 0x32c3a6448b9112 0x3214245875f1086) (w 0x1a0a1bbc4a106ee 0x128607c848b961a 0x23ec1a88caf0c4d 0x248c1e885ab0942)))) (q (q (q (w 0x21bc44a82b10cca 0x23ec2d681ee8943 0x92c05883591242 0x92e43784a118f6) (w 0x18ac5a0840917d9 0x2bc141860b0cfa 0x20942e680cb1096 0x23141258a211232)) (q (w 0x2f0444a8665000a 0x199435c886f0a76 0x1b4c44a87e10d2e 0x1a5c08082b10cca) (w 0x2abc3fc424b86ee 0x2532250c29d01f2 0x19e41a88caf1102 0x26641e884a11222))) (q (q (w 0x220c49488bb0562 0xf2c40188da8a23 0x24a415d84a106fa 0x70463d86751106) (w 0x9f20e0cc7b061e 0xc8c3918169013a 0x1b6c38383831742 0x1cd43a086fb0e52)) (q (w 0x12844e78c3f07b2 0x9644c8829d06be 0xd4405781811222 0x32c05f80cf10c2) (w 0x7044cc851113da 0x22ec4a38665000a 0x220c34b89290b8a 0x220c29d818f0d72))))) (q (q (q (q (w 0x27634b89290cca 0x310c11b831110f9 0x22ec34b86650262 0x274540896b02d3) (w 0x27608083770496 0x40607c83d10915 0x12cc0c7c4090c55 0x40447388c10b9a)) (q (w 0x19e446f81810252 0x14ec108860b0c96 0x23c41268bb1046e 0xd1c19b888d10d6) (w 0x27c4332895b0686 0xe7c62b41c18cca 0x12ac09485610bc6 0x192c0c0841b13a6))) (q (q (w 0x2234478824d0422 0x256c3518343068e 0x19940e089f10cca 0x102425941c1813a) (w 0x173431584af1232 0x2b8c080864b1232 0xa0c2d3860b0cca 0x22541a6886f118a)) (q (w 0x1cdc4da8c368203 0x92e34187db0f9e 0x92a1bbc3a90db5 0x14ec2d3810106b2) (w 0x3304470886f01f2 0x52c2a741018d46 0x26d4384879502ca 0xf2c23384c10f02)))) (q (q (q (w 0x23142dc8cad0c56 0x248c63d835904c6 0xcec1a6860b0202 0x61c29d8601112a) (w 0x3e447081f11096 0x4064708a0510de 0x52e5ec860b0609 0x2254300810111f6)) (q (w 0x1b4c04e81c111c2 0x22344b582368203 0x27c41a18347066e 0x31a434141878cca) (w 0x40404e81868383 0x238444a80fc830f 0x2743698101030e 0x26e44da82428203))) (q (q (w 0x14042e6818e830f 0x25720c7c4b3095e 0x63a121c81300aa 0x12dc518824b814e) (w 0x182c19d83db0cca 0x23dc1a6854311b6 0x40404e8a811176 0x1f601d807c813b)) (q (w 0x4061a3824d0421 0x10dc108c4990cb1 0xe5219bc1d103a6 0x19bc080824d0be6) (w 0xe5442c888c872b 0x19bc64282f9129a 0xe6c2b84395813a 0x5c00680131192)))))))) (q (q (q (q (q (q (w 0x253434b8665066e 0x106e3048c248753 0x16f44e183f30752 0x13bc57b8c6705ce) (w 0xea65e0866f0cca 0x88a245cbcd0965 0xcdc1d482fd06a2 0x199434b866f1782)) (q (w 0xbf60048bcc8447 0x1ee41d4c33d1191 0x19bc11182e509df 0x106c34b86650d72) (w 0x2062111c395013a 0x1e2a1cac0f901e2 0x2ff46218337085e 0x57434b86650262))) (q (q (w 0x106e3378bc91782 0x1b7a111c223013a 0x10dc00b800d0026 0x140633285f70ce2) (w 0x2a321bdc69706f5 0x199463c45118b92 0x192c3428c1e8ae3 0x17de39784008b8b)) (q (w 0x2f740fd86990ce1 0x19f634c8bdc8c4f 0x271c16386350f09 0xa6c108801e8d0b) (w 0xd642f482c5089e 0x224c39b8ae30f86 0x286c3c085ff04ba 0x199439f84c117ee)))) (q (q (q (w 0xaec00080f10d2e 0x16a42c183f307a2 0x21a2108c8d30ac2 0x1b7e444853b0e9e) (w 0x211436f81810421 0x18045e0866f0d2e 0x162417681f115b6 0x199433785111196)) (q (w 0x84465088d48423 0x18e434242118bf6 0x84411143bb8776 0x27411182f1013a) (w 0x23442748766813b 0xc0430a8c6c8423 0xe244688a130aba 0x199409889d313e2))) (q (q (w 0x284a108c21106fe 0x27410842238376 0xc0604e88d08423 0x1a0a1c4c3890aad) (w 0x19e410c458995ba 0x7ba2fdc8ab0433 0x4540ff88c306be 0x5241a88787029a)) (q (w 0xc444e1835309d2 0x12dc35188c50e22 0x317401941158932 0x4562f986b3022a) (w 0x19d436385d10f59 0x23fc5bf860909ca 0x7c0ffc4790cca 0x222435985f1022a))))) (q (q (q (q (w 0x2304180821113a6 0x60433289f111b6 0x4fc004848a822b 0x7c24c87111946) (w 0x2f044e980fd03fe 0x7c433288890d2e 0x2dfc19b814a83ff 0x1a5c30086650cf2)) (q (w 0xcec0ff414b9782 0x454180866513e2 0x1435189fc822b 0x63a08ac1150ad2) (w 0x27c430581010c96 0x12dc33286cb0526 0x2d2a0c7c2f51156 0x63c08a41ff86e2))) (q (q (w 0x1264499418f813a 0x2d2c4c08c410ac2 0x1fe443d837b18f6 0x1f6c3e887371356) (w 0x2f0445586650d06 0x84614e89d30bc6 0xc3c0f982670879 0x31ec03583b91886)) (q (w 0x22ac2d6824712a6 0x1a5c35c813112fe 0x17ec48382110cca 0x4c448f897f11da) (w 0x17ec17f41f385de 0x12dc12542118262 0x84418282830c16 0x7cc45586650262)))) (q (q (q (w 0x2744c38115031e 0xf6c47e8236831f 0x17ac327869b05b2 0xc3c1ed41f38b82) (w 0x182431186250172 0x170431381f3083a 0x22ac0c781f38bd6 0x1b1a0c7c115013a)) (q (w 0x20fc446421186de 0x88c40e82e9190a 0x92e0c7811506ea 0x199425a85f10de1) (w 0xee627482d99386 0x8dc3fc896b1031 0x1c443ed83110e6e 0x16b461586830932))) (q (q (w 0x20ac5e089f10262 0x19941dc88251066 0x1c421dccca3053a 0x2e541a984990622) (w 0x6c45e089f10262 0xee433288211426 0x270c5e080308773 0x4c410c403189d2)) (q (w 0xc61dc80311046 0x1f6c36387370855 0x147c11b86830c16 0x12643888c5d0622) (w 0x53422043b98de2 0xc4455d889b06a6 0x126438887d918ba 0x245c4738b950d06)))))) (q (q (w 0x2f044f881310772 0x1b8a1dcc6650d2e 0x10ae05f80cf1022 0x2e821dccca30771) (w 0x2404678870300aa 0x5343ed886d17b6 0x1a0c4b5814906a2 0xc4428f823706a6)) (w 0x1a5c24c871118ba 0x10f6098866513e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(2,16979255381),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,119860593524904),(24,2821354642521613768068614956859109237875990552),(25,1035953269896061033),(26,128450951049373550557331463),(31,113260906021007),(34,1108004270019068039),(43,1026930677478531177),(49,1031448023216103557),(52,84121029124148),(55,126035128835749417312296977),(59,1108005919353659542),(60,139102449369175),(62,4422080338314966267830386014953607),(67,7010483411371250819207),(68,53199193144125146398785671),(69,9224443999131689926814),(72,1324114369768120326),(73,1008889885857849397),(75,66194592298161547586437254),(78,139102515896407),(79,1035913686403563605),(83,1949907),(84,62870636653085369849487502),(86,62871706577752443885592712),(87,1139544857821593757),(88,139103724560553),(91,100067639189659),(92,14027448510),(93,968373436358566035),(98,123157584019520),(107,864777998263328798),(110,6235476935654773530676),(113,1396149973036507155),(114,4827787959671130970307283213688994),(123,1139544861647052962),(125,3800421137435417001991),(126,139100368945311),(127,421964425521710937570674693505602948218884),(128,1139545958608511138),(130,9076843046387410395302),(137,963859941059395735),(138,1139547059462144087),(139,1139516821281816738),(140,136352394838070),(147,389300641935207681905832873525591345864708),(148,8486529193585601749044),(149,2150128559605231334346751075393563),(152,16980287661),(154,137453651599507),(156,819738700769837109),(160,15385134050509878386741),(161,1139547610023633106),(163,1400686560898859058),(165,139102516601013),(168,779213455983091866),(170,134704872775837),(171,6936818032816711508108),(175,824257699197222964),(180,9335169511115294359672),(185,15101190304),(192,2072805),(193,389300641935232441916208542080267184160785),(194,26296534901074886576562205),(195,15237447501881062907935),(199,1139547060200710231),(210,262474421489161483201370275844),(212,106115489849489),(215,16980402364),(224,36574064795469738422878230),(225,11437373174605322559519),(226,139101979811997),(227,139103322169557),(228,548888),(229,1031448023216283817),(238,1315079681447600132),(239,9335178535356442460322),(246,860289795288826018),(247,36573843357957120254713887),(248,139102516584605),(249,1139536614101688482),(253,139103590449321),(254,1116978479696379989),(255,13893116063),(258,1044962122311065775),(259,819750800968704134),(260,1035927981531652230),(264,15973490863),(265,9335092956516886773917),(266,2535558723118196651330077731618838),(267,1139548156826337442),(268,139100503244962),(270,1035941177416278183),(273,123709353894041),(274,51509734930558845013025570053903597590),(278,8781695134059420057773),(281,108211478896886720403791879),(283,102266259734690),(287,864776896066879513),(289,9150485859658302169097),(291,8486529217774857560160),(292,130857454665901),(293,1139547059462348887),(294,106115691282594),(296,1134990677303271477),(306,1135006070264832052),(308,1035945575865442438),(309,1107991622078161053),(312,26297272838398426908868639),(319,8486529178192438960152),(320,837766848812695697),(324,8560226109437932273733),(325,1139540463600836772),(327,869296994543485073),(337,137455597453414),(341,123155570753600),(342,9076897086833086128275),(343,756683907134595081),(351,15101141145),(357,8560329707623531487365),(358,70126220951326327857029282),(361,6752310066280509128768),(364,9335079440773625266376),(367,6678505075586893078685),(368,136902151045174),(382,1067478469435760787),(384,1139533865322610775),(385,7084207323526202368121),(386,1139510223205400738),(387,139102651064521),(390,126035017979635242799349786),(395,1639378441399271468),(397,869278296670707736),(401,11363649248705133297709),(407,7084252354570109820981),(408,98966516727893),(409,869298644079460514),(410,869298643609600157),(411,75566940622994009411387555),(416,8301899612812734611484),(422,1139514621721690274),(423,9298203973619302129836),(424,1139514621855809693),(434,123708548587673),(435,869299742987010207),(438,13208364209916567396422),(441,1035953269560516713),(442,139102516682914),(443,118780688348240916122845190),(445,1139544858962444447),(448,1076475223330054278),(450,1044962121036144816),(452,123709555220669),(454,80273342496835),(455,9335083931727190958242),(456,5977461238544645431446),(457,32039670540121858879045636),(458,711652309847171095),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,107599010100150317097787465),(467,1071980419862626473),(468,76473634753504604918628509),(469,15100797073),(470,3099395317541934088198),(471,9261337509270817980578),(474,70125667467949770584162437),(476,2821354642521613768068614956827561498214064153),(477,257522661221262924918764544022),(481,954875284611965060),(482,1026932878649892996),(483,1026937276696404100),(484,1026937276964839556),(491,1121520015763562653),(493,102266461036706),(494,972895731106570441),(496,127008761372873),(500,9076766473647597731975),(501,8560329705974398263431),(502,963883583378350214),(503,1035941177416278150),(504,1035945575462789254),(505,15436906723),(507,127006881947814),(508,1116976278525091869),(510,15101141152),(511,70126110122244747432312989),(518,591805464962424588981524570308),(520,7969898772232433639560),(523,75263897389754469116870825),(524,1071986467646464175),(525,139104932765855),(526,139105000005820),(527,139103590228131),(528,9003056068993060544681),(529,15053020595190753755202),(531,923326993851793540),(533,8215222734160758772677069806706697),(534,932334193106534532),(536,119989097627488584571437060),(537,986377388634980484),(538,15504023718),(539,119860593524899),(541,864790092891234356),(542,23112537231538057051011610306868046997513604349977),(545,130567973429475023482552332),(554,13208337187768711651407),(555,9335178518313542369437),(557,1139547610493493449),(569,123709487841433),(570,1139536614974103716),(578,9334975841486903722141),(592,28412966809700322802835487),(598,14497259716),(604,14905446628856175190060),(607,1135044006637436952),(609,123709554925721),(611,118761685827734),(614,12618009843414641926169),(625,1139547610493419735),(630,11437373172956055117849),(631,76473634753504604918808734),(635,1139536612759691426),(636,954875284611965063),(637,626472924070971603944818147480),(640,9335119980317432783054),(643,13208364209366677250121),(644,15385025961370646626354),(645,1035937873579024485),(647,1139542111391334557),(648,1121531563521777865),(655,1035953272043544681),(662,16980557935),(663,1121531562515243209),(664,122407650373614628820762655),(665,137455463948487),(666,9224480048821309071494),(667,15571148963),(668,1139548161188987042),(672,139104933019810),(675,6641476425017444212745),(676,864774697043623989),(682,136902150914072),(689,1031448024021803144),(691,1135037413527748780),(693,1076477972511776935),(696,1139548158973976733),(697,76473745668178220313911507),(698,4575283464424686755886),(701,1062977070777794724),(704,6247229765882061438279230744051718),(707,1026935627428962436),(708,4464580484184322654216),(709,1031448023216292015),(712,1035913683047718937),(713,1076488417469587590),(714,136904768676053),(715,16980541645),(718,589329584920792349826102902918),(719,5679631816447748581184259464830998),(720,1071984270166769830),(728,16510312603),(729,1540281106178498585),(730,1139516270989172894),(733,13208413748962578186278),(737,1139538264577286306),(738,16712130773),(745,15100780689),(747,257515709381282286892631638024),(748,9335128966624020021405),(749,9187455929888497270838),(750,69218825511269061470003365),(751,14647097636781151109126),(752,8296352310013454361379438493581316),(756,201218077605934),(763,257515709381291294091886379016),(764,135251474268319),(766,126456656355462),(768,16980025517),(776,1013416030306050078),(781,125907236135081),(791,986376289995956364),(797,1878068121400131634),(800,1139541010336301218),(802,1112516666678870180),(803,13208413752811003355174),(806,28412966877254317213392927),(824,1031444175731146949),(830,16980418779),(836,584377824689800799288105926788),(839,16980435151),(841,8006449943918896750616),(842,12952993816),(848,74357940935341591244529842),(859,1013428677374386321),(861,16980476092),(862,123709353615513),(863,7084401004151520624668),(867,1949886),(868,9298185943824139460677),(869,1139544859096760482),(875,1751936540138848260),(876,1265559329550417942),(877,1769950938648330244),(878,1787965337157812228),(880,1751958533056086060),(881,1823994134176776196),(882,1842008532686258180),(883,842261101920100502),(884,113945243463828613737652292),(885,3547445),(886,1265541735216627734),(887,1062977069167222960),(888,73752887693691821793837256),(889,3481873),(890,1013420430231675033),(891,1008916276082966593),(892,17614360195764928077432756408097587204),(896,3514649),(897,3547417),(899,3514655),(900,3547423),(902,125908578640073),(904,14698561690),(906,105014904504479),(907,1062973220607885481),(908,14499618272979467206722),(909,1783483730447679532),(910,1139537712808206498),(911,1819512527466643500),(912,135252212547746),(915,14942340130748496445506),(917,3416373),(918,1071984270166999238),(923,3547447),(924,8412616117600708796470),(925,810734804546527262),(926,13208413748962577801223),(931,3547457),(932,135252682309794),(933,136352394838068),(936,586846752337617685906125824068),(939,3481929),(940,2941257),(942,1139538264443338916),(944,14610298737421724516418),(945,3187055),(946,15101264077),(948,92368775725188),(949,1026900988382969956),(950,900800198816596040),(951,1139547061609234532),(952,92369177976885),(954,981897982156275784),(955,3468379739159299039239),(956,12282331298),(958,98966985941017),(959,12953493667),(961,12953346072),(964,92369446961237),(966,89620667891797),(967,954843394345042004),(968,864771401797632064),(969,127008962502831),(971,15348127970173423058976),(972,3514721),(973,1134987379439861884),(975,963850593599782998),(977,10330505479785952755729),(978,123709018071197),(979,4706088535477877643381044008779910),(980,16980082861),(981,1139538263033618601),(983,3481959),(984,123709555335328),(985,1139538264174731440),(986,37480722203628425615786028),(989,819735405523927094),(990,215511728767022),(992,1035908187637710950),(995,684627416702812184),(996,1860053722890649650),(997,1008886589873487968),(998,810728206269186100),(1001,3449209),(1002,123709554942105),(1003,3088743),(1006,657604719426961424),(1009,1134992872366907445),(1010,1031448024021876937),(1012,3121473),(1013,1117012568181407864),(1014,1126013170231779475),(1017,1139523417948831901),(1019,13134550211474074664996),(1020,11437373174605322534943),(1026,819741999438700567),(1032,103374594950219900188172295),(1037,1135034664748851407),(1043,139100503318690),(1044,1071984270032773325),(1052,9335061412629206269980),(1056,1040444227354894498),(1062,127557242003632),(1063,1540282755446136851),(1071,3456759802610970293228846919682433648594984964),(1074,864774699728445464),(1080,139102650753183),(1081,711649014467035166),(1091,15385147564608570695757),(1093,1117003217701371920),(1095,123314344747336099095494722),(1097,1823994134915129350),(1099,8302007721203017785480),(1101,8486403092793753395252),(1106,12102005421855090458632),(1108,15237433991081509568534),(1110,12618036865012607426579),(1112,9150598488138068525208),(1115,129757875667113),(1116,1026940575633997924),(1124,9335160492370966266014),(1132,53803323994527478711566364),(1138,8412670170691841892436),(1146,74961702814827057291436184),(1151,15101264079),(1163,8412616116501197168692),(1174,127557309161648),(1175,9298185943824139755625),(1181,8523427190833897873570),(1182,9335151509362980856004),(1184,1108005919353659527),(1186,74357424381469331744735432),(1188,1116972980930379896),(1190,16980558014),(1197,2072807),(1205,1433759),(1212,15973408927),(1218,869283249305419806),(1223,12544240884268099321933),(1227,1139514621721591967),(1233,756690507694350397),(1237,3416421),(1238,28412966809682178847457288),(1239,3579060201952221798408),(1240,108313439240333),(1241,118761685926086),(1242,3383639),(1244,3383607),(1245,18740379517029239962648584),(1246,3416445),(1247,12617996332616565071891),(1248,139102718173394),(1249,139102919524565),(1250,123709555220637),(1254,1396149973036736534),(1255,11437373172956055117855),(1256,7563957791726800871560),(1257,16980476117),(1258,118761685926038),(1259,1026904284635766837),(1262,10268639296),(1263,16980582636),(1265,1067469668241670228),(1266,134702322122872),(1267,139104798802156),(1269,8006751685094735937600),(1271,977347096280104984),(1272,16980541628),(1273,136901278507060),(1274,98966315139124),(1276,8560320698775009566884),(1280,15101264073),(1281,977373488384573524),(1282,16980082869),(1283,16980123829),(1284,139104932921560),(1285,1121531562716569813),(1289,123709353623705),(1290,977365238222061640),(1291,977365238222078024),(1292,137455463833759),(1295,3416405),(1301,8053587992),(1304,10268639284),(1306,1013427028241064089),(1308,139103321948320),(1309,3456759802610970293228846808983953707041439748),(1312,954869236693827668),(1313,118761551667401),(1315,123709555286176),(1317,136905640345652),(1318,16980418748),(1319,139104663568468),(1320,10268180532),(1321,139104663273524),(1322,262470492037476332793191841836),(1325,626473226745202418460998893730),(1326,7933005284632488460420),(1327,36573843245363280944029721),(1328,139104999710901),(1331,139104999612573),(1334,574473094970082794893887996036),(1336,16980222140),(1337,1121524414547656776),(1338,6641553030194527731764),(1339,7895931627206777421888),(1342,3383655),(1343,139102919475354),(1344,16980287676),(1345,123708548309145),(1346,1071984268623323333),(1347,136903560208470),(1348,1121512861085368344),(1349,136899398647832),(1351,711652310518341665),(1352,16980558062),(1354,136902151143476),(1355,1387141674270367780),(1357,1396149973036736550),(1358,1139514621251829917),(1359,3514711),(1361,76473634987712128990462130),(1362,16510787822),(1363,8412616123095850721344),(1364,136903560536150),(1368,9298230997419579539660),(1369,138000387637410),(1370,70126147096801536703266948),(1371,28412966809694825110355993),(1372,1026919681288339541),(1373,3514697),(1374,12544240884268099321929),(1375,98966516178969),(1376,869298093920936096),(1382,851279847053607069),(1384,120410617405597),(1385,16510730459),(1386,267426484283635819374929559620),(1387,1135026966690889852),(1388,13208332683068834390054),(1392,11437373174605322436639),(1393,139104731644094),(1396,12101951365465422479368),(1397,812162418105464728020863991816),(1399,1540278906014556182),(1400,986391683225870493),(1401,1108009217821417622),(1402,1400667318371532822),(1404,9003056068993060806820),(1405,1098997070764351684),(1406,130857454641328),(1407,124825649627337670324174870),(1408,1108005919353659590),(1409,16778797239),(1410,137454927274174),(1411,1126020317795573917),(1412,10939580516),(1416,15504023750),(1417,201218077605927),(1419,108202919607636519171989542),(1421,8301827554674377588872),(1422,12618036865013211799574),(1423,1139531116677685405),(1424,8781587041620981964945),(1425,1108016363170308258),(1426,9076870068535266418886),(1427,16779231295),(1430,9297978755151536250903),(1431,9150454357554480742416),(1432,1107981177388810399),(1433,1396163717401862163),(1434,16980304062),(1435,106115690315806),(1436,13909236883231651323929),(1438,139102650900639),(1439,255046176679795867854066466838),(1440,981897982156210240),(1441,1013420430365892761),(1442,53199119357155448965939336),(1444,11437260579116744433689),(1445,1695934),(1446,869298093987979421),(1447,127008023158985),(1448,120410953269398),(1449,1108003720128962710),(1450,1396163716931960851),(1451,108312969494662),(1453,13208337187768711176199),(1454,3088741),(1455,73752887671172174255292548),(1456,108202698242201286787850313),(1457,4464580457792821968904),(1458,127558852673712),(1459,13134568226422474448964),(1460,1892542),(1462,134702322122836),(1463,15101173920),(1464,1139534415213011140),(1466,881501563393400308432514744324),(1467,65893578449967793822720146),(1468,138551350992993),(1469,9298285048309339881502),(1470,11437229051169768464409),(1471,16980558031),(1472,1099004218327802025),(1474,123708548292761),(1475,981902380337037398),(1477,1108003720128938134),(1478,1531274456948449348),(1479,135252883636386),(1481,99135754586070623149162501),(1482,981897982156111924),(1484,8560320698224448217257),(1485,1139528915372753055),(1486,15235457220),(1487,23958855784),(1488,10330568530181138620424),(1489,8412697195593711812805),(1494,19647073881740212246355976),(1495,16711868629),(1496,106115355779234),(1497,1387199398966370354),(1498,1139516821416091810),(1499,1108003719926571031),(1501,586853704731496090487578239174),(1502,1842018981268332550),(1503,137455463809199),(1504,16980287693),(1506,136905574121688),(1507,7895918079571503816727),(1508,139104731127967),(1509,11437274089915626545177),(1510,1067478469435760772),(1511,11437445232199360462895),(1512,11437445226701466550279),(1514,1819482839713095684),(1515,30830043577577798159613956),(1516,1139541559890772130),(1518,16980590821),(1519,136904768659657),(1520,127006546469026),(1521,9335151479123860553885),(1522,1044961021591658672),(1523,138549740380257),(1524,9076770979996205768857),(1525,1035937876733272169),(1527,9003056068993060610221),(1529,138549740183617),(1530,139104597057693),(1533,1098997070630109253),(1536,1139544860640583868),(1538,1062977070509400240),(1539,123709488177312),(1541,12617964804669589348377),(1542,262470492295739762522475372550),(1544,21763099804354644795244548),(1545,3088695),(1546,981901280825409620),(1548,9298203975272059240620),(1549,127558852591782),(1553,68009198643308840133836824),(1555,15101263905),(1557,981897982155882520),(1558,138003206561927),(1560,16711950537),(1561,139102919516314),(1562,1728702),(1564,136904298463385),(1565,1556655),(1566,1581231),(1568,1008926177124515936),(1569,9335178535357113548962),(1570,120411020517574),(1572,6715326496793754263686),(1573,15101255881),(1574,27649843304),(1577,118761551634565),(1582,2048231),(1583,15100805265),(1584,7121298999746992775313),(1586,136904768757973),(1589,107598235323386772274618404),(1592,20871848040),(1593,136905573990601),(1594,1013427028107010208),(1595,139104060186781),(1597,16980435134),(1600,93698872323617310477033496),(1601,138005085593796),(1602,139102516682909),(1603,9335178535360133603501),(1604,11437260579116945760281),(1607,123709018349725),(1608,954848888547090457),(1609,116558701961241),(1610,1026932878649892999),(1611,1556591),(1612,1121530463204942039),(1614,4949482416688578056024804088381572),(1615,123709554942109),(1616,2040039),(1617,15101239497),(1618,123709353959584),(1619,10330505461644010897425),(1620,1013428127618572441),(1621,130303739035805),(1623,864795044384989340),(1624,119687567288493311217205314),(1625,125908377288905),(1627,136905573966025),(1628,9076870067985174806567),(1629,119688268305299409180672066),(1630,10330316306611169271816),(1631,1878051627853299780),(1635,604186074354943536044875022504),(1641,59485062437019034444379789088444694532),(1642,134154915864789),(1643,1035941177416278159),(1645,16980123831),(1647,7083982109455409184792),(1650,1099008066954502340),(1654,1126035159055171746),(1658,1035947774888738918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f0421e86650de1 0xc41dc8ca30062 0x192c6518b5e8063 0x2c34b8bc1066e) (w 0x2d7a018c6650062 0x1264388813f0012 0x2f0407e86f10773 0xc1411881f10cca)) (q (w 0x2f5c163443d8c02 0xe7c2b686370ac2 0x32405e88110966 0x1c0c39b80f1023a) (w 0x26d43e889ab0fb6 0xe9a220c6830f9e 0xc14141843d0c16 0xd7459c443d8c02))) (q (q (w 0x1a0c0c8844107a2 0xdcc651881d113e 0x192c33a8a351166 0x52c19b85e31122) (w 0x210c34b8bc113a6 0x10f444c8895115e 0xc6332803103e2 0x11941f88c950965)) (q (w 0x19d43638c4304da 0x1a5c5bf86090c96 0x52e23c84250cca 0xd741ad842b0e3d) (w 0x3c42768323023a 0x1bac3818737053a 0x1a0c3e789b50fb6 0x52e25b814a866f)))) (q (q (q (w 0xd4c04581a302e5 0x8d434b89f10c12 0x19940a58229045e 0x119403e83f086a7) (w 0x1b1c0b981bf04da 0x11e4217842501fa 0x16e430083050c1a 0xc14141860d0c56)) (q (w 0x1f63008479096e 0x5cc0b883f108c9 0x182436386750116 0x8bc11a869716fe) (w 0x7c4177807d0022 0x1f623c84b706a6 0x1f4045c4e511fd 0x7c41dc40318062))) (q (q (w 0x182c4b58bd905fe 0x270c0b4831109d2 0x4c43f584990e22 0x22ec3328bc113e2) (w 0x92c08a818f0062 0x52a03ec18f1946 0x92c018807d1176 0x63c6518115031e)) (q (w 0x1f620f81f28063 0xeea018c1150062 0x6ec2ae411581e2 0x184c108414b89d2) (w 0x2bfc1ac8c9682d3 0x5c607887cf1672 0x27401882f711a1 0x7c65bb8158831f))))) (q (q (q (q (w 0x106c17884ef0d71 0xaec33286970cde 0x63e0c783010062 0x63c48382e511a1) (w 0x300204ec09d0062 0xb620c7c6650712 0x27427385c516fe 0x15cc0a141f38062)) (q (w 0x2f12108c4e70cca 0x140449e424b89ce 0xe6a16cc6650ce2 0x8440f94301886e) (w 0x50a0f9c031013a 0x19940f985110c96 0x1e4018c031013a 0x2760b8882c80f3))) (q (q (w 0x1e42d6868305ea 0x246c4ad896707a2 0x50e01880050da6 0x1e40a182dd1205) (w 0xc400286d31236 0x29f429685068287 0x16e42e141f38f9e 0x105c504421192ce)) (q (w 0x50c4b684b70b96 0xc44a7896512c6 0x1c820a1c079000a 0x228c35c86b504a6) (w 0xfea1a9c6790d2e 0x2d8422a884f06ee 0x2b64119825d0bd2 0x8441e885610a0e)))) (q (q (q (w 0x1f644da8a7d1576 0x1fbc34187630f9e 0x1a8c1bf86d50fe2 0x1401888a31262) (w 0x18f41bd42118b5a 0xd764518a910d8e 0x3e43fc86391639 0x141c2ff835d10ee)) (q (w 0x259a1aec031000a 0x26d453e835d18ba 0x1a0c3ed87cf0e6e 0x1434b82111236) (w 0x8462d685430062 0x2c44b381f30d05 0x84448185ad0cf2 0x25b403c8031000a))) (q (q (w 0x140188965129e 0x180418241438286 0x196c451854083e7 0x50e0a180050062) (w 0xa4c34b85c114b5 0x1a8c369891b13c6 0x84633185691146 0x84610882f712d9)) (q (w 0x1e20a1c1810285 0xd24648430585ea 0x10440138a6c86bb 0x5fc08e80490442) (w 0xd640fa835d0716 0x5c427682c70796 0xc1441684fd01e2 0x1a0c3ed87370e06)))))) (q (q (q (q (q (w 0x240c4b3829d0b4e 0x1734149871d11d2 0x12dc4b682e905ba 0x259403c81431146) (w 0x1e417b80050062 0xc400289630422 0x1ca45d9402780f2 0x99c20581870442)) (q (w 0x2f24571862b10ee 0xcf454e83db0c16 0xa7433788a3063a 0x20b450480cb10a6) (w 0x23a4172890305f6 0x50c1fa8a7305e2 0x9c48d86d312da 0xc4002896300f2))) (q (q (w 0x1b4c52786970d72 0x144b180271236 0x18f436240278062 0x29041d3860b0d96) (w 0x1eac34b88a30526 0x154a0c3c5cd0906 0x120c2a183f5142a 0xcdc0bf88b08423)) (q (w 0x24c425b8211105a 0x246c340896512d2 0x50c0138079030e 0x240a108c031000a) (w 0x1445182110432 0x9c24187ab0062 0x84603c81430b9a 0x124207839f16e9)))) (q (q (q (w 0xf6436b811d0e16 0x2f438189ab0796 0x1f6c3e881710192 0x20b407881910d06) (w 0xd4c429890305de 0x8444748a5314ce 0x256c4b385610b4e 0x120c2e681871236)) (q (w 0x1e401381431262 0x1a5c018800512ca 0x25b42e7845a817b 0x50c0188005017a) (w 0x9e0c08079004e 0x331a018c5b70709 0x293432783470686 0x10c203cc5eb17ba))) (q (q (w 0x141c4ca40bd81ea 0x9743de40c98baa 0x3242838ad90e32 0x3d61e881708193) (w 0x50e06780bf0dc9 0x61e2e383b7081d 0x27e2028c0510349 0x11142bb41918b8e)) (q (w 0x16142604211888e 0x248210cc9b51152 0x239a182c9230b4e 0x231219ec8f10b56) (w 0xdec61a43438c22 0xd7624c8ad086a7 0x2f421bbc89b02e1 0x12e438d86e3017a))))) (q (q (q (q (w 0x11f4006435b86b6 0x14c5c9437b88ee 0x3bc1ec84c0870b 0xe2624a89be81df) (w 0xee61e888ad19a5 0x29f457f82c10b1d 0x166c02383ec8777 0x16b444f440b8b32)) (q (w 0x29f41dc440f915e 0x8b411b43b9936a 0x1a7434f82050b32 0x180c5f08b050c9e) (w 0x1344262441786d6 0x1814592441b892e 0x10ae32184c4883f 0x115422986350975))) (q (q (w 0x166402382068863 0x53409f42078b36 0x10de0b580b50622 0x2b5221ec9c312d9) (w 0xe942d485610bc6 0xf2c4c886b51332 0x131c5ee863d0cf6 0x28040b5895d00ee)) (q (w 0x10f4002897b1866 0x155c2a984670d32 0x2154066882e887b 0x1ad430f84e30883) (w 0x258222dc6990cb6 0x116c30f84e31386 0x116e34c865b0d6a 0x68c2a9843d004e)))) (q (q (q (w 0x162221ec557034e 0x30cc0b584c70796 0x20244b0805511ca 0x270c4a78bdd105a) (w 0x10f401384670d32 0x154c2ab81a70356 0x8da21ec5530906 0x8741f782730022)) (q (w 0x10bc03b84c70cf6 0x280431086150882 0x4f40b5816f02da 0x10f40d181a7004e) (w 0x1ae412985530aae 0xd4a0b6c6990d6a 0x5b46198517114e 0x11020b6c0270d32))) (q (q (w 0x190c28b816b0992 0x9c21e816d0c7a 0x155c34c81a3034e 0x131c00783ee82db) (w 0x5be1888437027e 0x251210ec04507dd 0x5be0b786b90c7a 0x1274619827398ba)) (q (w 0x10bc2ab81b102da 0x2d9a1a9ca010d32 0x25cc62e8975173e 0x199c35a85e317ba) (w 0x16b41d280d911d6 0xd4c4a8885512e6 0x155c34c81b117ba 0x8da1a9ca01000a))))))) (q (q (q (q (q (q (w 0xfbc2ce8205039e 0x1dc26280450222 0x18f42f9861f0c2a 0x5340d786b90d76) (w 0x10bc24e8c33026e 0x4d40b685530aae 0x34c47542058d32 0x814002843d905e)) (q (w 0x5b42ab81bf14ce 0x121c34c83531402 0xb3c2cd41bf8aa6 0x6bc35d861f0c2a) (w 0x11405a84370222 0x30cc0b7867b00ee 0x2d634c842f093a 0x6fc53081b70661))) (q (q (w 0x6fe1a985570d32 0x5b42a980b50aad 0x192c34540b5840a 0x155c0a685170c3e) (w 0x1ae435a845b0aa6 0x1a6405a897b0cb6 0x120c0df80050aa6 0x2a1c4bd42058aa6)) (q (w 0x19ec08f8076859f 0xb3c24e8c3302de 0x6fc10281b11402 0x155c34c842f000a) (w 0x6c4139416f82da 0x10bc24e8c33016a 0x2d60b685570d32 0x270c0b6c02712c1)))) (q (q (q (w 0x154c24180b502de 0x4745db8400816b 0x1f6c3ec87031576 0x253c02a868302df) (w 0x119c2a884831162 0x20240c48681016a 0x39c37241bf905a 0x474067842301c2)) (q (w 0x1540b7846b08da 0x24c44b484ff129e 0x1f6c381882d0312 0xcdc676890281c3) (w 0x1a0c07084d912c2 0x24c445189690d02 0x1aec2f9882d0312 0x15640db814d1236))) (q (q (w 0x2d42828965037e 0x202434c8a6711d2 0x5b2070c1810a26 0x5b2070c0e11866) (w 0x21dc2e980e10cee 0x38458f816c81c3 0x13645ee88e481c3 0x2d4070802712c2)) (q (w 0x22421940e18d32 0x233c1e0880b0502 0x100c4b9804900aa 0x1f644d58abb16ce) (w 0x25d42d586830fa2 0x12cc233839f0426 0x5340a785e30ab2 0x1ad428b84570622))))) (q (q (q (q (w 0x229c4a8882f0d72 0x1994272849909a2 0x1a6409a80e1004e 0x2f745e64089816a) (w 0x2f744b940e18966 0x20bc06588ea81cf 0x9c044814d90aa 0x6fe3258516829f)) (q (w 0x1a6435c88a7132d 0x4fc00480e0840b 0x139424c8517040a 0x1ad419d802712c2) (w 0x1a8c0a78b6d0d72 0x38604480b50d32 0x9bc62180cb14a5 0x228c33b8b351522))) (q (q (w 0x81633b8a18829f 0x1344416814f10a5 0x2d434c808901c2 0x13a426e816c8113) (w 0x1962044c0b50112 0x1aea070c1d103a6 0x23aa0a7c5f3068e 0x229a0b6c8e9000a)) (q (w 0xe945b34213804e 0x233400288ce84e7 0x2e1c0028c148503 0xcee6098a9a866f) (w 0x11ca1a3c6771521 0x18f44f343538376 0x10ae31e842a886f 0x110630783e70e59)))) (q (q (q (w 0x45222bc01b0239 0x15ba1ecc1f907b2 0x8c11041d983b2 0x10d222dc1e70afa) (w 0x12aa236cb11008e 0x1632245c6690ce2 0x1cf408e802b005a 0xe641cd84c48057)) (q (w 0x12d617d87688957 0x32225dc6d112dd 0x29f41d18b1d0a1a 0x1bec22989ab136a) (w 0x26b408e85f70dfa 0xf442d485610b06 0x136601388ea88a7 0x4400580150969))) (q (q (w 0xa2a25ac8bb103a 0x1994070428b8bd6 0x1b3c45f40e1892e 0x382280c02709df) (w 0xb8c3b440e18d2e 0x5428087908a0b 0x140625a80110016 0x115622a83cf07f5)) (q (w 0x1412070c67701c1 0x1416008800b002a 0x14363678b35117d 0x1b4c45584dd0fa9) (w 0x31c06d80fe8a27 0x144c1be40ff853a 0x1e443cf8235045e 0x1414008800b002a)))))) (q (q (q (q (q (w 0x143440e84b50a02 0x12d428087910f3e 0x8d600a80110016 0x163a25ac0c70bbd) (w 0x27e2280c1f907aa 0x14160e981cd0b7e 0x194430483ef099d 0x143633b86c50d8e)) (q (w 0x8d2289c45d07dd 0x73457c452d8f06 0x384109455183a6 0x1e345f1888c8427) (w 0x46c0e681d101a6 0x15cc333888c8ae7 0x6b42ad457381a6 0x132426281110a26))) (q (q (w 0x156e14e8a5e8993 0x1324230836b0d8d 0x1312264c67707de 0x1b8a2c4c67309b6) (w 0x4422c6c0c101a2 0x1cb22c7cb3d19b6 0x193c34e869f01ca 0x39662e86030b72)) (q (w 0x1ada2cec0271349 0xe944b045cf890e 0x17462a184e9142e 0xee22eac0bf0db5) (w 0x107a1dcc053009e 0x1bb408e43e787ce 0xb1220fc04f03f2 0x17746724225844a)))) (q (q (q (w 0x138a145c6630516 0x1dba26fc4df0b92 0x17d437744e38cb6 0x17b42e0862c8bbb) (w 0x17d608187cc8bbf 0x3174022881b07dd 0x18fc32186870856 0x4242fa45fb8ce6)) (q (w 0x17d603588c08213 0xa845aa8495028d 0x23e45d784d88c0b 0x184613782368c1f) (w 0x5b411888711191 0x310c47c866f0c1e 0x23e434b8a4b111a 0x2cd454a88c105ca))) (q (q (w 0x5b630788f902da 0x8c623c847f1729 0x17ee64c865d0bf5 0x194461685930b11) (w 0x18ac12986108b13 0x23da129c30f0c5a 0xcd41c54593952a 0x144632f85108c1f)) (q (w 0x2e52308c5bd0d15 0x11f45f246138266 0xa1c08b838e8c43 0xe3e3348cd4850f) (w 0x4a21f3c67b07cd 0xe3e1c78917169e 0x1f3421082ad0599 0x19a446083eb0596))))) (q (q (q (q (w 0xcf448b867b0aca 0x125c446838f09a6 0x25041f742ad8b4a 0x1b72166cc450597) (w 0x23a2027c053009e 0x137427488eb0006 0x6460f3819080a7 0xe3e47686d314a1)) (q (w 0xfae270867f17d1 0x1086588846d07d9 0x23e2313c33d122e 0x29c4d946378d9e) (w 0x184231cc45f08ba 0x2d6c5e846118cba 0x43608687cc8cff 0x23b2144c2890951))) (q (q (w 0x2382342c4d91896 0x1b4c34246878da6 0x1a16351816d11ee 0x19dc5c781010f51) (w 0x223434288e10d37 0x554320468589b2 0x29c45ca80af0d76 0x3182057c88d153a)) (q (w 0x18241a34641852e 0xf9e2d783e68d67 0x14c05a82310aa5 0x14e351816d11ee) (w 0x1a1e35d81010d0d 0x17cc34346b78be2 0x19dc53f85b1046e 0x223459a8c430c86)))) (q (q (q (w 0x1a5c26c83470c16 0x1a1e351816d11ee 0x223434386b71729 0x5b447b84d90cee) (w 0x14c1c746878d46 0x23bc34288e70b5a 0xe3e351816d11ee 0x99625b84d904c9)) (q (w 0x12a606883930951 0x21a35bc677171d 0x21ac3fe810f06e2 0x21e0bf818d032e) (w 0x61e02e83df030d 0x23b21efc5f511cd 0x1a44fa45f58da2 0x1a44e088f880d3))) (q (q (w 0x432034c4d7092e 0x65c653410d821e 0x5e4047861289af 0xd140ad417982f6) (w 0x5e41b3817b80e6 0x64c470886b108e 0x22340bf8199031a 0xa3c19a815682f3)) (q (w 0x17c4604157850a 0x4bc04687cd014a 0x22340ad8153066a 0xa162688556811b) (w 0x21c44681570119 0xa14476818d10d6 0x21e034882102fe 0x1d4038810d02f1)))))))) (q (q (q (q (q (q (q (w 0x23b40c6886b010e 0x1a4410817f050a 0x65c3fe8193108e 0x20840bf828511da) (w 0x1542fb408780d2 0x119c1e5882111ce 0x154c0de84830ffa 0x275420d855701be)) (q (w 0x19dc034849709a2 0x1a60438593055a 0x1994043c6970a71 0x2661368098811b) (w 0x20b2086c31503d9 0x1aec26e8a9d1922 0x294c23f85f10aa6 0x9bc0448087182a))) (q (q (w 0x2cd435983470cee 0x25bc4b1802712c2 0x55e45186cf0da6 0x96012844b0785) (w 0x17520bcc4bf11b9 0x1a7c1ed4285819e 0x10c2147c62b0d82 0x9140f642ad88a2)) (q (w 0x160c06441ed861e 0x9163358bee8193 0x20ba1b3c49d1545 0x24aa1edc82d000a) (w 0xcbe15b87e3065e 0x10c64b6800512f5 0x112e44a80e51189 0x114629b85b91111)))) (q (q (q (w 0x12fe4e6877f1119 0x16ac34187db0e6e 0x3a422888b30a73 0x31c407484be88a3) (w 0xf84282837386e6 0x3a429c43e183a6 0xf84228889e897f 0x1a0c1e58b3887c3)) (q (w 0x19d430185ad0b46 0x73c25f88b31612 0x16dc29b41d383a6 0x1db4282837308a3) (w 0x541f088a703a6 0x290429680110016 0x22441b8886706b2 0x1df20e9c36b049a))) (q (q (w 0x74c296888905d2 0x15cc45141d3849a 0x54013879f01c2 0x2c221b9c0110016) (w 0xdb21f0c5ad0b56 0x13ba25fc5bb1626 0xdce11a889506e6 0x2d9462e82631565)) (q (w 0x14de33b8af289df 0x2461628091058d 0x12340788af50591 0x168e34e8b028a73) (w 0x17422eac5bf0c41 0x19e420b45d189ba 0x94e0f68252882f 0x107a145c5eb0515))))) (q (q (q (q (w 0x13241f840ed81da 0x3fe0e480fe883f 0x266a015c5a70055 0x264a264c95f0b56) (w 0x2d92309c99b0b4e 0x16ac48546218906 0x34c47c46db9202 0x72c56646df907a)) (q (w 0x68c39d46ed90c6 0xe6458846ef8662 0x1c6600b8013001a 0x237238ec69d18b9) (w 0xba4198472185d2 0x323c066811b108a 0x91411b472d8906 0x1cbe15c8657054e))) (q (q (w 0x238433581e50d7e 0x72c11f814901a6 0x1b3c3968895118a 0x23820a4c0030b4a) (w 0x337c46282ef01b2 0xc6c40b423f904a 0xc6e2418365191e 0x52418d86cf047d)) (q (w 0x1cba0a4c3f50a86 0x1b7c376866b03ca 0xafc41e88bf019a 0x140a488dd0396) (w 0x27a0a4c0030b4a 0x27e2418365191e 0x27c2d382e91571 0x524001803306ca)))) (q (q (q (w 0xcc36783048067 0x52400280030c26 0x2d945f088c48067 0x27e2d288dd0d9e) (w 0x180c0e5ca851561 0x1694228809f0dea 0x2f845b2423f8906 0x20f440e86cf104a)) (q (w 0xc2d28005047e 0x52601981490906 0x1422880e5013d 0xce01984830006) (w 0x193c55982610b35 0x16b445c409f8cea 0x11e423f87750e32 0x1694301871d0492))) (q (q (w 0xb44362423f8452 0x1a7411082090bfa 0xf0c003800d0046 0x78c316847908fe) (w 0x147c14685ef0c36 0x1694113823f17d6 0x9861f0889e847f 0xc019823f0ef2)) (q (w 0x1e4c55942bf8946 0x39462e86c700ae 0x3272168c2610c06 0x188c31585ed0416) (w 0xf0c106857c8417 0x18f4324820b08fe 0x82455980070d82 0x82e36384a304ce)))))) (q (q (q (q (q (w 0x56c0d888651079 0xc541aa813f01a6 0x19140f2833d0e22 0xf0c03d869d0d82) (w 0x11e423f84870026 0x147c5f585a5000a 0x1c540e980a705a2 0xcc11f82610d8e)) (q (w 0x1c00784a30006 0x273c06b8b2c841b 0xcbc39489b9058a 0x156427f81b101af) (w 0xa74388801311fe 0x15f40ea81e5067a 0x43431e86490786 0x188c315828f0bda))) (q (q (w 0x1425b8007041a 0x147c5f585a50d02 0x29c15f82d10db6 0x1b1c38a81d306b2) (w 0xc019823f04c2 0x16ac3ba420d8946 0xa5404a428f99ea 0x11e4232862b04da)) (q (w 0xa7400280d6812b 0x79c19e84330fda 0x147c5f581d503ca 0xc019828f0db6) (w 0x116c086871081af 0x192406b857d0786 0xa3c34e86c10c7a 0x8341f88829012a)))) (q (q (q (w 0xd640e987150416 0x169425b86c7014e 0xb4428f8beb04c2 0xcc15f84a3047e) (w 0x16ac42d40958006 0xc06c80d790a2 0x15f40128158821b 0xc540aa87110caa)) (q (w 0x19ac15c420b861e 0x1694105810d067a 0xb44304828f0a3e 0x182c11b8313061e) (w 0x984251823f012a 0x562105c0030066 0xcf408685d300f6 0xc3c10581e503ce))) (q (q (w 0x8dc28f8beb062a 0xb4404a82610c16 0xc01984a3047e 0xcc09b810c8417) (w 0x2fac0f2833d0e22 0xa3c30582370a3e 0x192c16880950c12 0x128c11f820b0e92)) (q (w 0x836001803304c2 0x8c30b80070f4d 0x83432285790786 0x82c3a4863d0c92) (w 0x2fac15f82610b4a 0x128c11f82d10a3e 0x25430580330006 0x6c4086833c800f))))) (q (q (q (q (w 0x15642a984ff05de 0x1c23f84b70d02 0x128c11f82d117d6 0x15a003c0330006) (w 0x8ec2b740338526 0x246c003891c812b 0x19dc022410d9252 0x82e2de8c98808b)) (q (w 0x154a106c02712e9 0x874215426d89b6 0x292c0698178843b 0x1b7a147c65f12de) (w 0x172c64c42bf85e2 0xc4e02a881485a3 0x172c147824b12dd 0x237417d82bf11ba))) (q (q (w 0xa3e23f8ad68497 0x18ea15fc64f1971 0xa7c05980e30612 0x2dd438586e10dae) (w 0x1fdc5b3801d0482 0x205200ec9ab0ac2 0x1c4d240b3832e 0x1c8436f40e38496)) (q (w 0xb7446e43098236 0xc245bc431b9226 0xc264d280e31312 0x38c4c482f516f1) (w 0x38e184883d134a 0x22dc49d85ef03a5 0x38c46e43098526 0xcbe5e7835a81c7)))) (q (q (q (w 0x38a1aac69d0d89 0x5b21adc0d302f2 0x38c46e835b05e2 0x40c24f89d481c7) (w 0x11342b3435b89ba 0xcf4518425584aa 0x18da1f0c58307ea 0x924277444d89b2)) (q (w 0x180c38e86c70462 0xf7c2b14451911a 0xe6c4ea43df91d2 0x23ac1f1835b0212) (w 0x13cc46080071686 0x4a41f0806307be 0x169422888f1067a 0x18e4f988f7111a))) (q (q (w 0x392084c18910d5 0x2e043a4435b911a 0xd64593865d0c9e 0x226c2d4853911de) (w 0x22341fa835b11e2 0x282c47480dd11be 0x19bc36888ed0b96 0x1a042c988e102da)) (q (w 0x12444b40dd91e6 0x2c9c29c89bb0796 0x13c46398c270c7e 0x282c47480dd11ce) (w 0x23b446f80f10b96 0x164c470866f0da2 0x376460816d0d02 0x26e44da8aef0589))))))) (q (q (q (q (q (q (w 0xf862e58c6487bf 0x225c5dd821b0e2d 0x226c278852f0906 0xf2c1f085cb0b06) (w 0x86c07288f08437 0x1ff210dc66f111a 0x211c2cf87a318be 0x1a042c988e1019a)) (q (w 0x302c3c0870301e2 0xf84474848d0436 0xf8e46f89f31042 0x1c7c19482790705) (w 0x30460882c5053e 0x47422b8b270b1a 0x13c46398c270c7e 0x7e40fb83e311ce))) (q (q (w 0x1cdc381835b11e2 0x302c3c080dd0e8e 0x237c078866f0436 0x23840b688e311e6) (w 0x27cc41086810b26 0xb941f088e9091a 0x3ac36c8ba081bb 0xd6e30c85528437)) (q (w 0x23aa06ec0dd1181 0x82a136c0dd04da 0x190c10e420b8cba 0x145c0b58c48843b) (w 0x1274168863f05ca 0x23042ab80771282 0x19cc4f9826d0462 0x37606e88eb09b6)))) (q (q (q (w 0x17d20b5c58d0e3d 0x164c470816d01ba 0x2c431b40dd8d02 0x37447b82dd11c2) (w 0x33447440b19182 0x2084046816d908e 0xcf43058053015e 0x13641a386b30cf2)) (q (w 0x1b4c47c88ed0d0a 0x23dc058888d0d9e 0x115c0d240b181ba 0x63426680eb0712) (w 0x2c40af426d8a76 0x3ac26040b19182 0x23dc13288ec82bf 0x1acc343426581ba))) (q (q (w 0x37447b86cd11f2 0x99613288eb11da 0xf8e14985b916c9 0x23aa228ca1304c9) (w 0x1144474800708e6 0x114613280dd11ee 0x18c367805311f1 0x238413280dd11ee)) (q (w 0x18e1a384d880a7 0x23e404680af02d9 0x182c0298821111a 0x23da029c6770c12) (w 0x14e02980dd0876 0x14c06e844d11ed 0x18c31b405391c2 0x37447b88e100a6))))) (q (q (q (q (w 0x23dc19e837680a7 0x23c405888df01ba 0x5bc102810880c7 0x1ff424e869d00aa) (w 0x14c23384870462 0x992057c67704ca 0x151c5b1406980d2 0x239c0bf81bd0b4a)) (q (w 0x22c2ac8b230c56 0x14c44684790c12 0x22e06e88f704ca 0x328c03180e51181) (w 0x1a44758265111a 0x37447b868300a6 0x37431388f68213 0x99404581091946))) (q (q (w 0x2c446f88eb01e2 0x4a2045c05300d2 0x37447b833d0fca 0x328c03140b184ca) (w 0x23dc13280b10d06 0x22c325867501ba 0x18e029806911d6 0x169411f8b990251)) (q (w 0x23ac07280530d6e 0x37447b88e9000e 0x2afa034c265111a 0x312c47380af191e) (w 0x23ac46080690d06 0x14c03188e9000e 0x18e06e88f704ca 0x18c4108a7508a1)))) (q (q (q (w 0x9942a1805306fe 0x1540c48b6280a7 0x1a62318cd680c7 0xd641b88b4910f1) (w 0x2be06c88548117 0x10f2058c0d3105d 0x37646782e905ea 0x39e34b85a701cd)) (q (w 0x1ed424785091719 0xe3c22a81d70566 0x199c1d2827318d6 0x157435a896109fe) (w 0x10e423f85f11782 0x1a5c3518935170e 0x287c4b9856112a2 0x143c05741099356))) (q (q (w 0x10dc3338a9100a6 0x156413985e30d6a 0x229c0b981090112 0xff44a886970d02) (w 0x1f3c53e87d11356 0x25cc34187d91576 0x7b4314410981ce 0x2e1c23f85f10d76)) (q (w 0x31ec38e86030d1e 0x229c0c0810912ea 0x4a617580528213 0xffa0b6c36110bd) (w 0x2154363838b0c32 0xa7445380cb0116 0x1aac1c98abc8117 0x2d9c22a896103b6)))))) (q (q (q (q (q (w 0x20bc2e884e90fee 0x2aec1d1867f0116 0x1cdc50f89ab14fa 0x1f6c3e887cf0fb2) (w 0xa4c029829d0d06 0x24142ab897705d2 0x25f4367891d0b46 0x25d42d385610212)) (q (w 0x120c4a889730e3a 0x2dbc0b98b870ab2 0x34c029408b919e 0x15942d78206840b) (w 0x2582103c6750c06 0x1b3c48e80dd0446 0x14a06ec10912fa 0xcd40a642238666))) (q (q (w 0x233c17482930716 0x8c636388a70c16 0x121c2d580631015 0x2e644ba862d12a2) (w 0x3a446783090b82 0x241443c8bb10bde 0xdac1b88369049a 0x22c06e882f0462)) (q (w 0x4244be86cf123a 0x169c52f408b914e 0xbd445b882f12ea 0x2ec41b8887906b2) (w 0x17cc27b897306d2 0x2ed4029829d049a 0x233c1b58905114e 0x42619d868281bb)))) (q (q (q (w 0xa4c1c583490299 0x37446782f505d2 0x1b4c366891d12fa 0x15c2045c08b12e2) (w 0x233a06ec6651906 0x33442a423185d2 0x22c0dd882f036e 0x9941ba896084cb)) (q (w 0xe7c2594265914e 0x169c3258b9f16ce 0x27c42f189750202 0x229c33289d301ee) (w 0x2ba07bc18112e6 0x2be503805317ea 0xbd42e684fd0819 0x9cc5b38951073e))) (q (q (w 0xace4b08583119e 0x18541598c7b12e9 0x178c2f9824d0d86 0x2bc31e81010d76) (w 0x229c34187d11356 0x6044b986970d02 0x170c4ba40af92c2 0x3dc05785a50b4e)) (q (w 0x994453818112e6 0x29dc118814c815f 0x1b344b881b706fe 0x3de04580af12fa) (w 0x3a44a885ab00c5 0x8c61748052829b 0x6fe34b81bf1299 0x1b1c4a68617086d))))) (q (q (q (q (w 0x18f430b8a9084cb 0x98c34b8c430d76 0x25f4453826503da 0x98e07b891d0d9e) (w 0x1a0a07ec8a701f9 0xc741c187450fa6 0x25d4073817f1502 0x1b3c4be808b12b6)) (q (w 0x9ca132c0f7123a 0xe0c4a887431356 0x182c18e85e3074e 0x229c0f986b90d6a) (w 0x199c0c089730d2e 0x5fc467826512c2 0x22c4ad897501ce 0x3f443c835f04c6))) (q (q (w 0x1b3c4be86d312e2 0x9ca132c0f7123a 0xe9c4a8868316ba 0x7cc35a860b0bc6) (w 0x39c0c089730d2e 0x1b4c4b8895b12ea 0x25f4453866704c6 0xace07b891d0d9e)) (q (w 0xb1433f80f30dc5 0x1c2c38786e1053e 0x15b411d802103ba 0x1cdc4d58a7d0ade) (w 0x15843ed87d10f9e 0x7cc2f182590d06 0x229c159896113a6 0x6044b9893512ee)))) (q (q (q (w 0xd7c4ad897501ce 0x1b3c4be80fd10f2 0x14c13280f7123a 0x182c0ef4021919e) (w 0x1804010890517b2 0x1a5c45380530cce 0x3dc48e86cf12fa 0x2c2073c0d90043)) (q (w 0x25c407388550362 0x22c07b891d0da6 0x6fc5c340b18042 0x310c11b8b4b0622) (w 0x19945408bc10262 0x1a5c45380b112c2 0x3dc48e86cf12fa 0x21e40a6880a81cf))) (q (q (w 0x68c0da83a7105e 0x2a0465788cf0362 0x2f6448280b112c2 0xac407382270c16) (w 0x256c4ba82630042 0x1b3c369897d12e2 0x229c04580f7123a 0x15942d782448043)) (q (w 0x2c601389508117 0x39e4be80e312dd 0x2332079c2ed00a5 0x4c617b80fd81a6) (w 0x2f7a0a6c46f0a9d 0x3cc09881bf8b92 0xbe42aa82f71196 0x77613382088263))))))))) (q (q (q (q (q (q (q (q (w 0x77e34e813514b9 0x2734163825b0df1 0x1cdc00e4227853a 0x2afc648426383ee) (w 0xa442ee426580a6 0xba600388cc8567 0x5264168149105d 0xbae42a800710a5)) (q (w 0x259a199c4e51485 0x7c219dc975000e 0x145418c84b305fa 0x5660ac863f0ca2) (w 0x25c2057c027015d 0x9c4b941f1804e 0xc6621f83ac85fb 0x3219ec0bf0b01))) (q (q (w 0x92c4c44369877e 0x2c6058895e86eb 0xae21bbc2f100a5 0xf4c60642a98552) (w 0x1934138853d0a7e 0xe3e14e82bb0002 0x20f2017c02f01fd 0xbc16140ff8da2)) (q (w 0x32fa017c29d058a 0xe3c398852b0742 0x18aa161c48d0386 0x75454b438f88f6) (w 0xeb60788bc68743 0x2372180c00d0601 0x12ba1dfc8c51346 0x193c62e4437814e)))) (q (q (q (w 0xc0600983008877 0x2c627584d50161 0x4c221ec2f71199 0x136c2ab443f87ea) (w 0x10f621e891a889b 0x101c29a80470441 0xe9c602840d1776 0xadc1c181d504ea)) (q (w 0x1cc44dc872b0e82 0xa740c581c306be 0x9921d3c483096e 0xc9c1d3887707ae) (w 0x28245e2824b0c7e 0x253c48d84f10a5e 0xbc40298a0b1942 0x14c06981310cde))) (q (q (w 0x136c2fd426585e2 0x9943518c3112a2 0x3264278895085e3 0x92a1d3c65b1412) (w 0x92e13283a705e2 0x92c48085db1401 0x20aa125c2e50a86 0x1a0412589ef1402)) (q (w 0x1b1a125c2fb0a86 0x136c33786c50b12 0x10ac299821c84cb 0x172c12542f18c7e) (w 0xe9e0bf855c8497 0x30e2203c6731601 0x364029440d8362 0x103417988450857))))) (q (q (q (q (w 0x34c16d805288a3 0xbb4102445b903e 0x11965d788cc88c7 0xbc464c446388c6) (w 0xbc63378ca109b6 0x2224266826b10d1 0x19041a28b8e891f 0x3cc33784ed06b2)) (q (w 0x1cdc38184d70ff6 0x19bc444848f0f02 0x4c465088d507a2 0x3ce46888cf01e2) (w 0x123e17680cb00a5 0x2712079c0f3108a 0xbb402980fd09ce 0xb84079848f108a))) (q (q (w 0x3ce340837f1456 0x3cc17c8463103d 0x3f6273818e81e7 0x63e1bf83430aad) (w 0x19944678677010d 0x236c5f38889004e 0xa045f342e181e6 0xbb625180f311b6)) (q (w 0x1b3446e86010855 0x222407988db0d6e 0xb8446642ed85da 0x17cc35b42e185da) (w 0x32141a482810d76 0xa5c05642819112 0xa045f340ad8366 0x3cc46d82e1108a)))) (q (q (q (w 0x169420b8bea8503 0x18fc32884b0852f 0xbb6075806285c3 0x23542ac83d11149) (w 0x21a41a1837116d2 0x1a0c3ec8abb05da 0x234426888cf06fe 0xabc3fd80f311b6)) (q (w 0x128c1408a03103e 0x105e1338b6885f3 0x15c14b8435040e 0x18fc641405797d6) (w 0x121c0de8558852f 0x222402b82f9037b 0xa0446880f311b6 0x173c46842f99196))) (q (q (w 0x3a4031442b8502 0x1c744618beb08c7 0x10ac3fd818f0b46 0xbe42ab81bb103e) (w 0x236c465828111a2 0x15c176448f81e6 0x1fec0c78889119e 0x155c0dd881f0856)) (q (w 0x232c14088d105f2 0x8b202bc0f311b6 0x18c2d28beb0c06 0x131435b80df0522) (w 0x15c33b8537092e 0x155c0dd881f091e 0xbe40c7842b0ff6 0x234407988db1112)))))) (q (q (q (q (q (w 0x81202bc8cb0502 0x232c23188c305aa 0x233c44486b7047e 0x3cc46d88cd000e) (w 0x63e14088d100ae 0x5ae0fb81f902d5 0x23440c781bd0ff5 0x2dbc00f418f8502)) (q (w 0xd0c1b881ff06aa 0x19dc1bf818f10d2 0x15c4668007119e 0xa0446880f311b6) (w 0x25042898c44831f 0x1ec423f801f0e3a 0x207c26e81bb1952 0x1c4678677031e))) (q (q (w 0x3cc46d8057119a 0xd9402bc28111a2 0x233a0c7c28111a2 0x31d44668007180e) (w 0x63c3c441bd8906 0x236c02b81bd036e 0x63e14088d101e6 0x15c0c78ca31199)) (q (w 0x1ea02bc28111a2 0x684578862f068a 0xec289407b8852 0x1a403980a9014a) (w 0x139417488da80d3 0x16dc31040a589e2 0x13d408f85568153 0x2f143308204831f)))) (q (q (q (w 0x98c3bd41a1903e 0x302c1ec81150f02 0x1dc402982db1186 0x235c46383d1091a) (w 0xe9440f8ca111aa 0x98e0da844c837b 0x7dc0fc89b90039 0x1e8c4dd86fd0df6)) (q (w 0x98c3fd82af032a 0x231446b88c70f12 0x23541d2881f01e6 0x230c50088cb1942) (w 0x1b44468805305b6 0x29a00ec0f3118a 0x7406f89d506b6 0xd642de88d30b4a))) (q (q (w 0x1b444688a0104ca 0x233c06980f3118a 0x16942de88d3037a 0x232c40f88cd0342) (w 0x231436888d11402 0x2224043401d81e6 0x23720d0c65b0ce6 0x128c0d0801d803a)) (q (w 0x720dec4db08ca 0x25200ec8cf004e 0x224c392827d0bce 0xf7c3a087a10706) (w 0x21141df886906be 0x15415781b50356 0xf6408a845303ee 0x3cc46288c701e2))))) (q (q (q (q (w 0x158446e817f07a2 0x1b1a0d5cca111aa 0xaba131c37906b6 0x32c2298845036a) (w 0x14c131886901d6 0x234c0d588c305b6 0x155c2d285bd02fe 0x2804465801d1416)) (q (w 0x328446a88c7103e 0x233c01388dd0cde 0x14f429f8422803b 0x1c1c0fc81830dca) (w 0x1cd459f827900de 0x61406a80c30e62 0x21140e1835f01f2 0x6c446988690ff6))) (q (q (w 0x16f446581a70372 0x231c50585110aae 0x19bc65088d511ae 0x28c414e80f3118a) (w 0x60e17388c30d02 0x740c184511199 0x76467802711ba 0x1fc28e812d02c5)) (q (w 0x9d411e80ab0d62 0x5ac38283290706 0x18cc14f8049009e 0xd7c10d8ae10182) (w 0x1d1c078818b04e2 0x26f43c087090e6e 0xf44605877b019a 0x1e94434407f891a)))) (q (q (q (w 0x211424381b500fe 0x1c0c3d180cd0ff6 0x231c0788c0b0f02 0xf4407988c511ae) (w 0x23342468ca111aa 0x116c461407f919e 0x232c466881f00fe 0x7405284e709ea)) (q (w 0x76467802711ba 0x233420680d91089 0xbcc029818f0a6e 0x7a00ec01d037a) (w 0x237405a86b30eca 0x7e00e88db0d9e 0x7c02bc0571189 0x222410b8204803f))) (q (q (w 0x2cd41378697119a 0x134426e881f068e 0x1b3c02b401f803e 0x9c00f88ce80ff) (w 0x7446d807f11ba 0x23443698056803b 0x1064361401f803a 0x68446740578c16)) (q (w 0x2fcc00f88db004e 0x7c46d80f3118a 0xb3200ec01d11a2 0x18e4654401f885e) (w 0x2961a5805280ff 0x14a079c1e900a5 0xae4029412d867e 0x63e33380528307))))))) (q (q (q (q (q (q (w 0x14a0d0c66d00a5 0xbbc02941ab8cd6 0x7a616b8052837b 0xd5a102c2a500a5) (w 0xa9c02942178562 0x98e19c80528437 0x14a0f2c1e500a5 0xac417f41eb83d6)) (q (w 0x9c64f2805284cb 0x2da140c6bf00a5 0xd3402940b78562 0x2ee05d80528523) (w 0x14a152c82700a5 0x2e6c02942a78c02 0xae65028052855f 0x2ad2166ca0700a5))) (q (q (w 0x16d402942d58562 0xb6e158833085af 0x14a16fc2df00a5 0x91402941f383e6) (w 0xac615886ee848b 0x14a154c2a900a5 0x844bd40538116 0xb9e26e801e8117)) (q (w 0x15ea04cc1750131 0x5d62f6862d088a 0xba632d85c50d15 0xbb634f821b0cb1) (w 0x98e10d82630305 0x1c5a177c6771715 0x68c5b742f38526 0x25611e809485f3)))) (q (q (q (w 0xb1a11ec67715a5 0x1407142ff853a 0xbae175886081c7 0x8ac4098b2f1689) (w 0x17b42df85768457 0x7942bd43318766 0x1b444b843398b8e 0x2b8c0f68624867f)) (q (w 0x97412f810883db 0x1fdc05f831884bb 0x15842d380d30ade 0xc66554897a84bf) (w 0x61a1a1c91d0042 0xc0416a839b08ee 0x16fc1db85050936 0x20141d68904830f))) (q (q (w 0x2ce059883c85ab 0xc0624d84990601 0x1b3c4268b23123d 0x61c0f2434b8c12) (w 0x12644fc83310322 0x16fc3348cb30caa 0xd3638684e511a2 0xd5e2f781eb0af5)) (q (w 0xd6e38684d30041 0x1b1401381d316f1 0x193c1a6801d0c36 0xd361ad83b70c92) (w 0x61e6598499030d 0x6442df89f903ca 0x19a41a68331003a 0x1c34275874a8323))))) (q (q (q (q (w 0x1b444f543318322 0x128c1fa8331069b 0x13ac0c884e5130e 0xfd41a643318e1a) (w 0x13ac0c889870946 0x236a1a6c70d09ca 0xcc44d285eb0672 0x1c342758191076e)) (q (w 0xce6013897a8663 0x6444bd834d0b39 0xd3638684d309d6 0x61a03cc1fb00f1) (w 0xa4c0f383310baa 0x13ac0c888db069a 0x2e744fc41878e1a 0x61e1db85bf030e))) (q (q (w 0x8720f3c5b304d9 0xb437241fb8c7a 0x2940798182805b 0x8760f5818281e7) (w 0xba136c23b152d 0xb2c203402f81a6 0x3042165c67309b6 0x10bc165433184f2)) (q (w 0x7ac3bc42cb9942 0x29c402b8a9c869b 0x1aea1adc47d0be2 0xd961a38b350bb2) (w 0x1cf4068858d17a9 0x196c2a043798f46 0x19dc0c78086875b 0x5a419987ea8767)))) (q (q (q (w 0x2a042728117016a 0x45e21f84311176 0x45a0b4c00501ed 0xce208bcc4b015e) (w 0x2bc47f84e709a2 0x72199c8ff09a2 0xd4c05742f585ea 0x2bc35983da815f)) (q (w 0x721dbc6950666 0x34c4b643bf85ee 0x6dc1a48a38880f 0xcce19983b71926) (w 0x227c59a823f0499 0x45c00289510946 0x169432d8c98876f 0x10341db895c881b))) (q (q (w 0xede08b800512a2 0x1dd4019c0330f65 0x125c26880b50916 0x10362d2802712a2) (w 0x3f620680fd12b9 0x45c07e83b7129d 0x103c2e140fd8666 0xa4c3d981170516)) (q (w 0x33d2145c5a5003a 0x1ecc145851f0cfa 0x169419981170526 0xa2e07e801d0b56) (w 0x2e8a03ec07d05f9 0x134405a82d90066 0x74145807d16e2 0x169419981170b5a)))))) (q (q (q (q (q (w 0x328467a403381fa 0x1a64151407d8fd6 0xcc2d4807d0596 0x1ecc08b833301fa) (w 0x264203ec5a50526 0x7205ac4e31932 0xcc2d280b500fa 0x1ecc1b483c280fb)) (q (w 0x1ad414380790d32 0x198c10585eb1176 0xcc0e385a500fa 0xce203cc1170666) (w 0x74019807905ee 0x1e601383188067 0x1f603c88bb0d35 0x1f432d82d10039))) (q (q (w 0xb6c416407980f2 0x305203ec1c51926 0x41441a40898112 0x8dc139863d1582) (w 0x178c0d786b90c3e 0x31dc1a48c8f026e 0x2f7441982db036e 0x30ac6198699029e)) (q (w 0x45c069882b103a 0x1a0c3e889ab0666 0x2240b480790066 0x2bc03c833300fa) (w 0x71c07b403380f2 0xce03c8033004e 0xcc03cc2310039 0xddc013808a8067)))) (q (q (q (w 0x139c2e582e880fb 0x2582044c02712f6 0xbec1ed802701a6 0x8403e80890862) (w 0xb0424a8b1c80fb 0x22615d8001065e 0x1f600e802700f9 0x133a045c361139d)) (q (w 0x72057c4c50242 0x170400e40b583c6 0x16ac0c8882a81ef 0x7207ec58304fe) (w 0x80400e411783d2 0x396072801c826f 0xb20b4c5a904e5 0x6e20183fb0036))) (q (q (w 0x241c48180071209 0x19e033801c805b 0x720c8c2e50039 0x229c2a041af86ee) (w 0x16e400e41e38cb6 0x8062e6801c83d3 0x7202dc05b0039 0x79400e42038406)) (q (w 0x9ce17d801c83cb 0x9fe00e82930bbd 0xa1e1cb83990821 0x10845f0845d0c55) (w 0xa2e2d78b110c06 0x3104160c43b0881 0x22dc1f185b9088e 0x180c11e88ab17c2))))) (q (q (q (q (w 0xafc16442d1803a 0x2ce439b83cb18ba 0x4a441886830fb6 0x19d430185ad03de) (w 0x3e41ac8ca1130e 0xb444b8837110f6 0x3102094c36b120e 0x21045f080310e3a)) (q (w 0xc6455812912a6 0x81a094c2f51061 0xdac018897f0612 0x32844c388ab06de) (w 0x2d9405c8c408063 0x1a744558be115fa 0x180c33a80310d86 0x2e607c88a88063))) (q (q (w 0x72018c1e90061 0x137403f420785ba 0xafe2f98c8680ff 0x2a3c43d818b1061) (w 0x1fd40cc880c8593 0x6540cd883085b3 0x220c0c5883a8337 0x1ce414586da85bb)) (q (w 0x174c3ff428b9122 0x3ac06580631092 0x139414589051202 0x244401684e91046) (w 0xa1a174c543077e 0x1e6a143c06b09c2 0x34c0d542fb8d9e 0xe5c1de85510f1e)))) (q (q (q (w 0x106c20f837285fb 0xbf41e1849709a2 0x252462583970cee 0x73c21a811b0416) (w 0x3dc1cb852d072e 0xf1c268855285fb 0xbf662582fd0b0e 0x225436781911175)) (q (w 0xbf43cf80270f36 0xf8445d4309872e 0x16a41e881710d06 0x1eec00e83f70f82) (w 0xfb40e782350612 0x1e7c1d8876d084a 0xe5c1de876b05fa 0x252457f8c4c846b))) (q (q (w 0x16a41e885cb0bfe 0xa4c3e0862d0c52 0x1e7c00e80f107c6 0x6b42ac430985fa) (w 0x22441698113035b 0xdfc0a587c70612 0xef43b6876b046a 0x8a41d884450892)) (q (w 0xbf41cb81cf03a2 0x32c2e980188227 0x1704118822100da 0x44c5ab83f5078a) (w 0xe5c0e7801d0526 0xbca0a5c14b0f8e 0x52c44f81870ace 0x44c1cb8229003a)))))))) (q (q (q (q (q (q (w 0x1704110414b8066 0x46c00e806d0526 0x120c24383c50a5a 0xe5c0e78b570296) (w 0x88400e406d8226 0x44c65183c48297 0x7462de8c648227 0x7444a4802705f5)) (q (w 0xe5c03688950226 0xf0a036c2fd0f3e 0x16f432e85511862 0x1b43c780071176) (w 0x44e1cb82fd0f3e 0x157414c80a30825 0x4c4125862d04d2 0x13c42e484250892))) (q (q (w 0xf1c1e483f50906 0x1c45d8ca10226 0xbf43cf806d0f1e 0x1b61cb822f0452) (w 0x1f2c4ef86d10f35 0xfd4098889500da 0xf2422483c7072e 0x22fc06982cc8147)) (q (w 0x14b436986cd0f22 0xe5c3c780a31292 0x384051c06d0f96 0x1b341cb88bf0f3e) (w 0x28a070c06d0f96 0x1e7c07088bb175e 0x172c00e40e1872e 0x74629683968227)))) (q (q (q (w 0x1f2c01386cd0f35 0x227a114c0e100da 0xa543ee8055196e 0x73c5ab80490442) (w 0x172c051865f03a2 0xe5c11488bb003a 0x3c4229879a839f 0x1db45e687bb13be)) (q (w 0xe34337851105ca 0x28c0e880e10ed6 0x22ec65087c1003a 0x6640e783970452) (w 0x8a445d82f70f22 0x1b43e58397003a 0xefc3c840a383a2 0x1e6c03687cb0da2))) (q (q (w 0x2d5c05185bd0eba 0x11d400e40e1873a 0x28c5ab839d117e 0x1b43e586cd072e) (w 0x14b2036c0e11292 0x228a051c79b0ae6 0x28e3cd80a30426 0x2efc11b80cb05d9)) (q (w 0x934013879f0cee 0x1a5c64282bf0032 0x1994051839b073a 0xbd461540e18f36) (w 0x109c219842d01c2 0x1b4c4a440e18146 0x746013879a839f 0x2dc43e58baf039d))))) (q (q (q (q (w 0x1e6c03680e10f22 0x72070c1d10f3e 0x10cc0708337050e 0x1e6c051842d084e) (w 0x74606987c6839f 0x109c2198775039e 0x3843c780a3085a 0x132c1038110839f)) (q (w 0x1b4c3c88677167a 0x10cc19b839b0732 0x28c21684270f36 0xfd4070811b0a06) (w 0x4463408543039e 0x1b4c0e7c2f50f21 0x109c21981111856 0x742088c0a3085a))) (q (q (w 0xcdc33b84ab09ba 0x28c21684270866 0x4443e580e10f1e 0x9cc3f541118f36) (w 0x10b421384330222 0x34c3c741118146 0x4443e380e10427 0xf601e80988223)) (q (w 0x28a04cc02703c5 0x68415440a3802a 0x66e0cd82d88443 0x2b200fc677003d) (w 0xdbc5df40ad8902 0x8be33b82e68453 0x12fa118c6770bf1 0xb0c07142358b4e)))) (q (q (q (w 0xae2b0802a8497 0x8520acc15902b5 0x56e1d280e30b52 0x7210ac28d0039) (w 0xa4c00e41e183c2 0xa1e14a801c84d3 0x72141c2830039 0x1ac00e420f841e)) (q (w 0x186030801c80d7 0x7202fc05f0039 0x17400e405980b2 0xa36171801c80bb) (w 0x7210fc21f0039 0x6f400e406580ca 0x6f60d08436803b 0x10cc19b81110765))) (q (q (w 0x1e6c0518427085a 0x7942be40e181c2 0x1b3407041118356 0x3f607e882c8527) (w 0x1f2a14ac6cf01c1 0x1b3c0e742998526 0x3dc08841cf81c2 0x73c13989488223)) (q (w 0x1e3a0e8c1d1039f 0x2522154c1d1175e 0x2522149c2a90526 0x317214ac2a9052a) (w 0x1e3c268806d05c2 0xaa614987cb03a2 0x125c33b841f0835 0x1e4415484d11896)))))) (q (q (q (q (q (w 0x1e3c14987cb052a 0x12b20e8c1cf03a2 0x174c3ee429380da 0x73c3e380eb00c6) (w 0x7462d681d10f3e 0x11fc378863d1431 0xeac03d81ad08f2 0x1db43b581d110e6)) (q (w 0x32c00c806d052e 0x139c4a481cf0f8e 0x156203dc29309ca 0x7342be857f0c3e) (w 0x1ec33484b30736 0x641ce806d036e 0xc0c0e787c70196 0xa4c273894901c2))) (q (q (w 0x2522036c2990033 0x1b443c8806d077e 0x84c00c87cb01c2 0x6bc00cc1cf0f8e) (w 0x1e43c8406d9292 0x1b407080190d9e 0xdc45b4850c80db 0x124c2f087c480f7)) (q (w 0xf4453e80c9046a 0x2c6a070c9b5115a 0x191a0dac287036a 0x7364c986830fae) (w 0x73e10a80b50295 0x60a0d0c1a10305 0x18fc07941d1814a 0xa0c11b40f38ca6)))) (q (q (q (w 0x8042094213842a 0xf440af423580d6 0x23fa0afc95d12f6 0xef42bd429389b6) (w 0x11fc13f42958bda 0xa5e013883c84ff 0x31214cc207120d 0x77c62240c58d9e)) (q (w 0xc448f41df98a6 0x1b3c15542a98d9e 0x8f2155c1f11312 0x80c2d042bf8c3a) (w 0xf0457d42c387ca 0xb4e0ea814a859b 0x261a044c2bd0111 0x12dc155c2730556))) (q (q (w 0x179c0eb856e857b 0x15bc15a86b085b3 0x18d431889ab137a 0x247c1688980856b) (w 0x16ac0c3895285a3 0x1aea170c981048e 0x2622171c5f103da 0x1312172c2a912b6)) (q (w 0x15ec31684050812 0x127435b80b50bde 0x247c13485d51882 0x6044c486cf0696) (w 0x91c2d288ab0cee 0xb944c085ab12a6 0xaf40498078848f 0xaa4170897112c6))))) (q (q (q (w 0xaa625b80271312 0x247c15482470041 0x262412381f08553 0x1e2123c2a90d9e) (w 0x19fc14242a981a6 0x1f6c39b8561053a 0x1e434187cf14fa 0x4043f8841d12fe)) (q (w 0x1a5c33b82d10daa 0xdfc12388ab1272 0x4a414c81f10d46 0x40633b810085a3) (w 0x32c42b8c3d0669 0x22ac17a883100f2 0xcb41d0814a85c3 0x2fc0248a3b0402))) (q (w 0x18c5b1836112a6 0xe2c406817f130a 0x9a40fa825b0c82 0x273417f80cf06b2) (w 0x215c39b89831272 0x1a0c3ed86eb0196 0x63853a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(2,16979255381),(3,123703179010133),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496821),(13,1012734087889932559898324254738),(14,1253428),(15,1035948325315731656),(16,14362288214),(18,116561655931021),(19,2072663),(21,886449697400281292996817920007),(22,7896161326732369723446),(23,93694924242954495960981534),(24,127008626974816),(25,16980385985),(26,128450951049373550557331463),(30,113262516691087),(31,113260906021007),(34,118761685926023),(39,14647043593583743614985),(40,17614360255194815450199046304487841801),(41,127008962355252),(43,1126035162612236463),(44,9731907719),(45,10268778631),(46,13490004103),(47,9731907717),(48,10268778629),(49,2497946191462086258104699022609675009380261910),(50,13490004101),(51,10268844169),(52,569512871704852527901645709457),(53,13490135177),(54,9798992004),(55,126035128835749417312296977),(59,1108005919353659542),(60,1581108),(61,7933000777734124912774),(62,16980386006),(63,1013428127551463577),(67,139104731693218),(68,3813849396698078768660245977389816738876809220),(69,11437373171306787676191),(70,139104731439266),(72,93702598165046504173256710),(73,1008889885857849397),(74,13134550210374361554989),(75,66194592298161547586437254),(76,16980582614),(78,7646993353096355283106507201757239),(79,75868876875959185482023074),(81,89619191332988),(82,103915459944500),(83,1949907),(84,127008694149296),(86,923344037020311688),(87,1108003719927611545),(88,1121515618522071112),(89,9297843639466133823521),(90,15369347237),(91,100067571884085),(92,15237433991081509568543),(93,968361341596360756),(94,14647106643980540108804),(98,1008906930234531936),(100,7261357684284088551168453196193858),(107,8486403079601895841820),(110,1139527816868012189),(112,562166576816164867855144833048555854962692),(113,8322211925),(114,1892514),(115,138552828133500),(118,31132533327436932286980103),(119,12618036868861837647879),(121,1130498624762978356),(122,113945095885364726577160217),(123,1908965),(125,3800421137435417001991),(126,5608355191693888880664),(127,1134990675491168280),(128,1139528916178280610),(130,9076843046387410395302),(132,4464580474287509905446),(134,9150598488138068787264),(136,125909249589300),(137,2040041),(138,31435871731111196889497625),(139,1499188),(140,136352394838070),(147,389300641935207681905832873525591345864708),(148,123158255108120),(149,2150128559605231334346751075393563),(150,106115557072948),(152,16711688264),(154,137453651599507),(155,15503646887),(156,819738700769837109),(160,15385134050509878386741),(161,1842008535035224070),(163,1400686560898859058),(164,68009973514660070887989272),(165,1044931881714614408),(166,106389051217826614702506001),(167,16980123821),(168,779213455983091866),(170,134704872775837),(171,116556353404993),(172,5091471663011821478496366448844940),(173,3800484190580992712726),(175,6937198167393267421107041014636569),(180,13134568225872584286281),(181,2150190459327278751542655389589529),(182,28317776302989068743542761984296848569026776080388),(183,62644859306504348157042580413921566728),(184,113945095885364726375833625),(185,15101190304),(186,1044961021390094500),(188,138555176222744),(189,869289846577012881),(192,2072805),(193,1098981675118133300),(194,26296534901074886576562205),(195,15369674953),(199,16980549684),(200,2039991),(205,1008889889078911009),(208,959370086669647924),(210,262474421489161483201370275844),(212,106115489849489),(213,16443547700),(214,123709018349727),(215,2039860),(218,1013396237553074312),(222,130856380964916),(223,16711852233),(224,36574064795469738422878230),(225,11437373174605322559519),(226,139101979811997),(227,139103322169557),(228,548888),(229,9298230997419579539653),(230,623990693146887218727117185062),(231,1044961019242528904),(232,9002812843822696079412),(233,106115691282553),(236,107598382910851810972770309),(238,1035932929870848134),(239,66196658585731821204684957),(240,11611185285),(241,139104932773974),(242,15369281588),(243,6937277362911205783907758458003481),(244,1908967),(245,125905692565556),(246,76473634960696029656621218),(247,36573843357957120254713887),(248,139103255052384),(249,139099899183156),(253,9039940542793661399240),(254,1116978479696379989),(255,13893116063),(256,1908937),(257,15503515783),(258,12282388532),(259,1581239),(260,1035927981531652230),(261,136904567431383),(262,139103657705574),(263,1450151),(264,9003056068993060839629),(265,12483698850),(266,1450157),(267,9298010295745312423989),(268,124825465155388385798840342),(269,12550823988),(270,9003042535650968838196),(271,1908873),(272,959370085729984564),(273,869298643609600052),(274,6287809439765410196378456122703894),(275,421967749342159459622661977496996930535428),(276,137455463833775),(277,5030515478852723785504544193970192),(278,8781695134059420057773),(279,8486515704233505390745),(280,118209044037791),(281,108211478896886720403791879),(282,972891882211819673),(283,102266259734690),(286,15973703895),(287,8301989706253074374761),(289,9150485859658302169097),(290,1044961022799355956),(291,123153423343712),(292,130857454665901),(293,262469585601352527504405340191),(294,106115691282594),(296,1134990677303271477),(297,1044949475578585250),(298,138554371768461),(302,4464612022574645682223),(303,7220837431523068154619650268930054),(304,109962102513769),(305,1098981124422737972),(306,1116998272919207989),(308,1581233),(309,1107991622078161053),(310,11363464595622852960301),(312,134698496884788),(313,2039961),(319,125909182554305),(320,7084401000295847854108),(321,1450159),(322,1769950940997296134),(323,1450129),(324,6896593732291355463455466140115026),(325,64684910916306936429092918),(326,1499289),(327,9298172442926567243900),(328,1139514621251829812),(329,136904298913999),(330,1044961021927202980),(331,83571205922840),(332,123158255108150),(337,137455597453414),(338,139100503162932),(339,16979959860),(340,12952707097),(341,123159664861280),(342,108211478896886720404004943),(343,1139528914097659956),(344,8301759996277893275678),(345,1044947826982265005),(346,1032479775680835256241600749621),(348,16980082740),(350,123155570753623),(351,120410953359537),(352,127558852731087),(353,1071984270166794375),(356,1008893188150665249),(357,1121520016971981000),(358,9003042551046614982789),(359,117658012811350),(360,1139533863980048480),(361,1044931881714384933),(362,963870386418819095),(363,1139516270854783028),(364,107599010100150317097590829),(365,85772108210229),(366,9150296712871999447073),(367,6420241645857945133108),(368,123158255870048),(369,9335160517662820901026),(372,557138609800210975672286748703),(373,9150598488138068492316),(375,118211795796118),(376,1121523865665331400),(378,1581209),(380,123708816744605),(383,1396146124611698710),(384,117112150016204),(386,8486529200182671515712),(387,139102651064521),(390,126035017979635242799349786),(393,9297807599670575439881),(395,1639378441399271468),(397,138551418126390),(401,11363649248705133297709),(408,1460496919194958493049315842375684),(410,869298643609600157),(412,139104865665144),(413,8486515701484524347494),(414,6247229765882061438279230744109062),(415,1008923972664475713),(416,8301899612812734611484),(417,14362001472),(419,16980492503),(422,1031424931056074804),(423,9298203973619302129836),(424,1139514621855809693),(425,123709488111769),(426,16510574782),(427,1044961020786090036),(429,76473782570660371841171613),(430,120410818732189),(434,1139540462526546077),(435,76473634987712128990503090),(438,13208364209916567396422),(442,138555176222816),(444,267912981744193769725632938652062910553887673489235985),(445,119860794826885),(448,1076475223330054278),(450,99135754586070623149301765),(452,1540282755445891091),(455,1071984268555976849),(456,5977461238544645431446),(457,32039670540121858879045636),(458,711652309847171095),(465,107599010100150317097787465),(467,123709555343393),(468,76473634753504604918628509),(469,15100797073),(470,16980582562),(471,9261337509270817980578),(474,70125667467949770584162437),(476,68623504908040331697814292930874253321),(477,1022571721747150195295640870967),(479,2040001),(482,1026932878649892996),(491,1121520015763562653),(492,3837386685925652897799),(494,972895731106570441),(495,15237402456538739040278),(499,127008962699471),(500,9076766473647597731975),(501,968389382095954073),(502,963883583378350214),(503,1035941177416278150),(504,1035945575462789254),(505,15436906723),(508,1116976278525091869),(510,15101141152),(511,70126110122244747432312989),(515,1117009263873925145),(517,609138438975003871660595593416),(523,15503581351),(525,1108009217821417670),(529,15053020595190753755202),(538,15504023718),(542,136903425425472),(545,130567973429475023482552332),(549,15503720512),(553,20771276772418671401920975528800731144),(554,886464203882927368394676707396),(555,1261025489527685125),(561,36573843294902875569987601),(566,15504023687),(569,123709487841433),(578,9334975841486903722141),(592,28412966809700322802835487),(596,6896281736338326593711902633959430),(598,14497259716),(602,1787975785739886598),(604,14905446628856175190060),(605,1135023660840157249),(609,123709554925721),(611,118761685827734),(612,9298194951023394496617),(614,12618009843414641926169),(619,10330613570575056158737),(623,139104932782281),(630,11437373172956055117849),(636,954875284611965063),(637,626472924070971603944818147480),(640,108202919607636518232317959),(643,13208364209366677250121),(645,1035937873579024485),(648,136905708183753),(649,1035942826683719814),(655,1035953272043544681),(664,122407650373614628820762655),(666,9224480048821309071494),(668,26297272838396777641328665),(676,864774697043623989),(685,36573843245363281145356313),(693,1076477972511776935),(696,1139548158973976733),(698,4575283464424686755886),(701,1062977070777794724),(704,6247229765882061438279230744051718),(707,1026935627428962436),(709,1031448023216292015),(711,76472491059855291508211846),(712,1035913683047718937),(714,136904768676053),(715,16980541645),(718,136347764326487),(720,1071984270166769830),(728,16510312603),(729,1540281106178498585),(733,13208413748962578186278),(745,15100780689),(747,257515709381282286892631638024),(756,201218077605934),(763,257515709381291294091886379016),(770,4501446954581060010003),(775,58337681351883070110957725),(776,136905708314840),(777,9298194966416557285481),(797,1878068121400131634),(800,869299194304897169),(806,28412966877254317213392927),(824,1031444175731146949),(831,886458763716739102561779728391),(836,584377824689800799288105926788),(841,8006449943918896750616),(845,139102650900642),(848,74357940935341591244529842),(857,16980304079),(859,118210453405858),(861,16980476092),(862,123709353615513),(867,1949886),(868,9298185943824139460677),(869,1139544859096760482),(878,1787965337157812228),(881,1823994134176776196),(883,842261101920100502),(884,113945243463828613737652292),(885,3547445),(889,3481873),(891,1008916276082966593),(896,3514649),(897,3547417),(899,3514655),(900,3547423),(904,14698561690),(906,105014904504479),(909,1783483730447679532),(910,1892571),(911,1819512527466643500),(915,14942340130748496445506),(917,3416373),(923,3547447),(931,3547457),(932,135252682309794),(936,586846752337617685906125824068),(939,3481929),(940,2941257),(944,14610298737421724516418),(946,15101264077),(955,3468379739159299039239),(956,12282331298),(971,15348127970173423058976),(972,3514721),(977,10330505479785952755729),(980,16980082861),(983,3481959),(996,1860053722890649650),(1012,3121473),(1013,1117012568181407864),(1017,1139523417948831901),(1020,11437373174605322534943),(1037,1135034664748851407),(1044,1071984270032773325),(1052,9335061412629206269980),(1056,1040444227354894498),(1062,127557242003632),(1080,139102650753183),(1091,15385147564608570695757),(1093,1117003217701371920),(1095,123314344747336099095494722),(1097,1823994134915129350),(1112,9150598488138068525208),(1124,9335160492370966266014),(1132,53803323994527478711566364),(1146,74961702814827057291436184),(1151,15101264079),(1174,127557309161648),(1175,9298185943824139755625),(1186,74357424381469331744735432),(1188,1116972980930379896),(1197,2072807),(1205,1433759),(1212,15973408927),(1223,12544240884268099321933),(1237,3416421),(1238,28412966809682178847457288),(1239,3579060201952221798408),(1240,108313439240333),(1242,3383639),(1244,3383607),(1250,123709555220637),(1254,1396149973036736534),(1255,11437373172956055117855),(1256,7563957791726800871560),(1259,1026904284635766837),(1262,10268639296),(1263,16980582636),(1285,1121531562716569813),(1295,3416405),(1301,8053587992),(1309,3456759802610970293228846808983953707041439748),(1313,118761551667401),(1315,123709555286176),(1318,16980418748),(1322,262470492037476332793191841836),(1327,36573843245363280944029721),(1336,16980222140),(1342,3383655),(1345,123708548309145),(1348,1121512861085368344),(1349,136899398647832),(1355,1387141674270367780),(1358,1139514621251829917),(1359,3514711),(1362,16510787822),(1363,8412616123095850721344),(1364,136903560536150),(1369,138000387637410),(1371,28412966809694825110355993),(1373,3514697),(1386,267426484283635819374929559620),(1387,1135026966690889852),(1388,13208332683068834390054),(1392,11437373174605322436639),(1396,12101951365465422479368),(1397,812162418105464728020863991816),(1406,130857454641328),(1407,124825649627337670324174870),(1409,16778797239),(1411,1126020317795573917),(1416,15504023750),(1419,108202919607636519171989542),(1422,12618036865013211799574),(1423,1139531116677685405),(1424,8781587041620981964945),(1432,1107981177388810399),(1433,1396163717401862163),(1434,16980304062),(1435,106115690315806),(1440,981897982156210240),(1444,11437260579116744433689),(1445,1695934),(1446,869298093987979421),(1448,120410953269398),(1449,1108003720128962710),(1457,4464580457792821968904),(1458,127558852673712),(1459,13134568226422474448964),(1463,15101173920),(1468,138551350992993),(1469,9298285048309339881502),(1470,11437229051169768464409),(1474,123708548292761),(1488,10330568530181138620424),(1494,19647073881740212246355976),(1495,16711868629),(1502,1842018981268332550),(1504,16980287693),(1506,136905574121688),(1508,139104731127967),(1509,11437274089915626545177),(1518,16980590821),(1533,1098997070630109253),(1538,1062977070509400240),(1544,21763099804354644795244548),(1548,9298203975272059240620),(1549,127558852591782),(1553,68009198643308840133836824),(1565,1556655),(1568,1008926177124515936),(1573,15101255881),(1582,2048231),(1586,136904768757973),(1589,107598235323386772274618404),(1593,136905573990601),(1595,139104060186781),(1600,93698872323617310477033496),(1602,139102516682909),(1604,11437260579116945760281),(1607,123709018349725),(1609,116558701961241),(1612,1121530463204942039),(1615,123709554942109),(1616,2040039),(1617,15101239497),(1618,123709353959584),(1621,130303739035805),(1624,119687567288493311217205314),(1629,119688268305299409180672066),(1630,10330316306611169271816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c074826b10f5 0x260445580cb10ae 0x9aa12dc6770062 0x96c094426b8cee) (w 0x2624170829900f2 0x3c403180788253 0xc44c08207120e 0x88a031c2bd1062)) (q (w 0x215c065812d069e 0x61c134820107fe 0x1a0c0b883d112a6 0x258c01889811156) (w 0x18c15e88310006 0x31448340039312 0x262409489710006 0x165a001c2d1048e))) (q (q (w 0x20e459a4031831e 0x23240aa808680c7 0x254a062c677163e 0x1edc23e831702d2) (w 0x258c54e8057096a 0x10e45e085f114e2 0x19fc19180c51882 0x215c0318907053a)) (q (w 0x1acc34b88ab1272 0x1f6c37587370cee 0x1f3c53e87d11356 0x26042b0891f0d06) (w 0x18e4c481f112b6 0x4a633b88ab0119 0x258c4bf80d900c5 0x18e4c481f10252)))) (q (q (q (w 0x7b442b860b1539 0x17ac52680d901ee 0x258c33b88ab00c6 0x18e4c481f10252) (w 0x19641878a4d07e5 0x2cd415282d71192 0x63c0188c41093a 0x19dc4ad8063055e)) (q (w 0x26240f886970d66 0x91c001891f0d9e 0x182c11e40039156 0xc41488b4100c7) (w 0x28a094c1010d66 0x2d42051c00b0022 0x7c1f785030206 0x8f41718b40825b))) (q (q (w 0x1acc33b860303d2 0x5c606c884a82ab 0x40c26741f19236 0x40e1f780d3104a) (w 0x7b43058a9d03e1 0x2f0433b80310be2 0x7c4100810283e3 0x17c4018891b0d76)) (q (w 0x127c35986771782 0x2092081c15500da 0x4ec066837d07d6 0x212c48d812d0b62) (w 0x2cd404685170c16 0x40c5a0823d026a 0x19dc34b868102aa 0x28c036849f0d66))))) (q (q (q (q (w 0x4b60808a708207 0x40e051869b0205 0x1a0c18282f50b1d 0xd644e689b90f9e) (w 0x1b4c06f8009166a 0x52a09ac0270042 0x80435b826903c2 0x1a04132806580ca)) (q (w 0xbbc28184c68277 0x2cd40ee813b07de 0x21a09dc6b30d02 0x28c1f784cf0c86) (w 0xed20eec6b30cee 0x80403b800d06f6 0x19dc03081dd09c2 0x60409a813b0d66))) (q (q (w 0x9c01081030146 0x1de00186d30d9a 0xfbc5a880af0b1d 0x34032849d0cee) (w 0x23ec1148209025a 0x1acc33b869700ee 0x8408180090146 0xc36986cd004e)) (q (w 0x42c1f78b5080cb 0x246a03bc49d07d6 0x1dc41280d3011a 0x1acc33b86971606) (w 0x246c3f9817080ef 0x1acc03b800d1782 0x1dc006812d0146 0x40c05186b300ca)))) (q (q (q (w 0x1b4c36680270042 0x1adc16b40658006 0xa9c018800d06ce 0xfcc03282af031e) (w 0x28c0c086b30cee 0x1b3401380210206 0x1aea032c0030da6 0x1de2f881550202)) (q (w 0x194301823d001a 0x9c01086b30206 0xc36986cd0146 0x8f403b801280cb) (w 0x8203bc6b30c06 0x1b3405180270d36 0xa3416d40af8006 0x2d9a080c8fb06a2))) (q (q (w 0x10e423e8317154e 0x31454e801300ae 0x75c25a884b0f6e 0x1bac4d58a9701b2) (w 0xaec34187db0fa2 0x1a5c35d831d0202 0xc1448a80290cee 0x1acc49080771246)) (q (w 0xc5428b40778146 0x127459a87791192 0x17cc2f882310026 0x19dc34b80a300ee) (w 0x23203bc1810d66 0x4a415c408d8cee 0x2bc046891b00ee 0x1b4c013802100ca)))))) (q (q (q (q (q (w 0x19600186cd0146 0x1b345bc82f504a1 0x4c1008afc80ef 0x1dc03c40af847a) (w 0x1de001806516f2 0x75417a825f1079 0x2f43df41018296 0x116405785e90686)) (q (w 0xbfc2dd85ff04ba 0x35408081f5039a 0x1f3c39b89ab14fa 0x252c34187db0fa2) (w 0x213402e83f50052 0x264c2d382690402 0x2f617a883c815f 0x40444281f516f9))) (q (q (w 0x1cdc4d5883d169a 0x1f6c3e882f507fe 0x169c057868310c6 0xfd413480290146) (w 0xa744c9805d0402 0xb0a014c2071226 0x1e202ec2010c06 0x61c02e899b0052)) (q (w 0x10c02382ee8053 0x20541ac86408087 0x2d3444284631912 0x2a5c065831d10c6) (w 0x1a0c3ed86eb0e6e 0xe4177405d8b56 0x1740ea814b0076 0x244c07a80210086)))) (q (q (q (w 0xbd41038683107a 0x257c2d5826900f2 0x1b4c5bc896f0052 0x1040be40398d9a) (w 0x43c34f82ef028a 0x2dec1b8826b06aa 0x19dc00780a3110a 0x32241b1816c801f)) (q (w 0x840ed81d7001e 0xa7407a805d0e6e 0x1a0c41e89130fb6 0x252c03c82f5040e) (w 0x257c2d582691342 0x1b343698b790052 0xd840eb8226801f 0x252c644805d017e))) (q (q (w 0x264a014c0e91342 0x25bc01c80f7001e 0xec0a5400f8d9a 0x30643128c1b049e) (w 0x180c23681e90406 0x1b34134800f1336 0xc032807716f2 0xe603d8884801f)) (q (w 0x1a0c3ed87370051 0x218a014c05d03b6 0xa4442826b0196 0x2de405180f50042) (w 0xc6c366895f0d06 0x7a410089931336 0x9a436685a501ee 0x61c264402996f2))))) (q (q (q (q (w 0x2d4c01c40418c26 0x3c407480210cee 0xe65bc86cd01be 0x184a021ccab0c49) (w 0x10c3018209039e 0x1c04431811d0092 0x221439a80cb14be 0xdc41b78387139a)) (q (w 0xa74134835903a6 0x264a021c2071226 0x1544af818704be 0x19040a5881503aa) (w 0x1240fc89ab066a 0x2d8c0e087d110c6 0x82402086830196 0x17fc30586031336))) (q (q (w 0x81c48982690146 0x2bf2021c0430d8e 0x6a456b83350c16 0x218c44281ff06ba) (w 0x10c0c980b3031a 0xa410389130072 0x25bc08d82690146 0x1945bc800f0552)) (q (w 0x2de403c80030d9a 0x1b3405e800300ca 0xe032800316f2 0x3e0f484170209) (w 0x34009801700d9 0xf2c1b689d68053 0x4e44e680df099e 0x1f6c3e7873714fa)))) (q (q (q (w 0x34c41a40398d06 0x147c01380210072 0x17cc1b282da8073 0x2cd41ac80390ef2) (w 0x7cc32181810bfe 0x7ec26e83470c16 0x1a8c0518677010e 0x1acc625869718ba)) (q (w 0xe601380210006 0x55a021c0d31055 0x1d4431540398072 0xa0c2d0855f0c4a) (w 0x7a420b8607001e 0x196019891a80bb 0x152203bc7a90ef1 0x7cc0fd84dd0d36))) (q (q (w 0x1acc62e8c4b010e 0x1a5c33b834704de 0x8435180a3166a 0xc01c8065004e) (w 0x19623f8b408073 0x9c01081c70071 0x23fc14740398006 0x1ee26e822f0aa6)) (q (w 0x2be367803904a1 0x3dc2f782150c59 0x2f2c14d81828167 0x1d24489888504a6) (w 0x19dc05987790462 0x3dc0d586cf0146 0x5ba05ec1e50072 0x205424e8055032a))))))) (q (q (q (q (q (q (w 0x119c23f848715ae 0x1f6c39b80bc8203 0x174c40a40bd8d06 0xc066837910c6) (w 0x1c0c01c86cf1296 0x9043e78a7d0fb6 0x26ac2b08c6b02d2 0x2f44c986830fa2)) (q (w 0x2f601c86cf12be 0x1a0c05e84790201 0x132403d883d015e 0x1b3c0ab899b12be) (w 0x1ee01c86770006 0x8bc2a988ff00c9 0xd340e8406589ba 0x118c47d8779040a))) (q (q (w 0x212c1a085d31002 0x156444a81ab019a 0x1aac25440af8006 0x2aec0158b6708aa) (w 0x287c4d5888714fa 0x1f443e787d90e06 0x24842b086830fb6 0x15640bf80af154e)) (q (w 0xe449589250006 0x246441280d30b56 0x95c06682808057 0x246c0f58357004a) (w 0xf541e784a8804b 0x29f45b3836d0d56 0x1d4c50f89ab110e 0x2a9c49084030eaa)))) (q (q (q (w 0x18542d88237004a 0x1c442ff860b0c32 0x127411e82bf00aa 0x11fc2438b411002) (w 0x34c015846708f2 0x248c2d58065104a 0x249448c892b112a 0x19dc001807b1236)) (q (w 0x19dc4a240258072 0xc62580248057 0x39c367810c804b 0xe40018681004a) (w 0x19647f802a804b 0xc24b84d11896 0xc045fd407b804a 0x154c233847f07f6))) (q (q (w 0xc27480af91fe 0x1f6455d899b07a2 0x1ec36780210d06 0x2f601286690072) (w 0x13a4057863d1549 0x2aec1e880250006 0x264c28385ff0fb2 0x1a0c3e78a7d017a)) (q (w 0x257c03d80210992 0x2be01c86cf1336 0x154c23f8301095d 0x12b205ec00311fe) (w 0x16c409f80090b0e 0x145c05e863d0cd2 0x11fc5a083010d3a 0x155c2a981b1034e))))) (q (q (q (q (w 0x9400184e911fe 0xc4c2004009815e 0x1de40598467090e 0x1f6407a8abb1226) (w 0xf4405180030d06 0x1b3c4cd807b0042 0x3d434140af8072 0x266c03d8021017b)) (q (w 0x2212080c0390d9e 0x141c5d085ff12f2 0x1f3c3818a7d0772 0x264c34185610fb6) (w 0x252c03d8021015e 0xe408089131336 0x257c26482970d9e 0x8400480390d9e))) (q (q (w 0x15440040af80f6 0x2cc23384870802 0x3d455d88fb0ef2 0x225400186830fb2) (w 0x841e88009104a 0x246449185ab00f6 0x2f447d4101815e 0xab407040bd8b56)) (q (w 0x2aec1d183850802 0x26ac4da8a7d0772 0xf443e887cf0fb2 0x1a0c070c5610b56) (w 0x16ac48a81011242 0x209449580bd0576 0x2405789191246 0x2601c807b0042)))) (q (q (q (w 0x940048ca30005 0xf9c4148ad68013 0x8b455940258b5e 0x7a402e82130b32) (w 0x1a7c32786750c06 0x943648993125e 0x25bc0738c5d0c06 0x1c7436780a312be)) (q (w 0x1ee01c80090006 0xfb422e8267075d 0x11b45888435004a 0x3174051871d0b5e) (w 0x102a012c6030d8e 0x11fc2a984d103d2 0x19d4301871d15ae 0x1b3c62e864f00f6))) (q (q (w 0x1ee01c80030012 0x9403d81e91035 0xe400180090d9e 0x92404f86c0804b) (w 0x9424185b70152 0x180c00186cf0146 0x20a2012c0090cea 0x92404f407b8b5e)) (q (w 0x2204fc60316ca 0x25ba004c0250896 0x5a2012c03904a2 0xe1c36340a38d56) (w 0x106c01584610aae 0xc33b849709a2 0xbd401240a98012 0x4c00c40258012)))))) (q (q (q (q (q (w 0xe4a006c00d002e 0x29f455d867f08aa 0x1f3c3ec81410e6e 0x158406d87db0fa2) (w 0x20cc14e8683074a 0x20dc41688351046 0x5e06988528027 0x5c057c1b716dd)) (q (w 0x10e413f80130196 0x1a7401584dd001a 0x19dc36286510d1a 0x5e0018b4b0012) (w 0x1c1e8809d0d05 0x5c010833b005a 0xc00482f50a86 0x98435b833a802f))) (q (q (w 0xc00b85ab047e 0x10c4a740178012 0x5e00482f5002e 0x10e03f822f0019) (w 0xec1b681cf1065 0xe0430c85ff0796 0xee647823d16a2 0x18a441985e302d1)) (q (w 0x3423c86090166 0x36406f88170076 0x1cdc4d58a7d058a 0x7d43ed87d10f9e) (w 0x208c14e81090d06 0xd64134882d106a 0x10c00b81d3047e 0x240a01dc0030012)))) (q (q (q (w 0xbc43b407f8272 0x1a0c3ed87371692 0x10c01d807f053a 0x74c11f837106b2) (w 0x12dc0018009002e 0x1a941d286e8805f 0x4c41986830d4e 0x34c43b4013905a)) (q (w 0x1a0c3ed87371692 0x9fc009807f053a 0x94017843906a6 0x74c11f837106b2) (w 0x4e0018009002e 0xb400381ef10ed 0x9600185430042 0x21d41a9855b1055))) (q (q (w 0x8fc01280131202 0x5c1ac81d306e2 0x32009c0090006 0x19dc5a586c50d3a) (w 0x962c88834802f 0x4e004801300f1 0x32c46c402f8152 0x37c16a80eb06ba)) (q (w 0x17fc58b8aff03ea 0xc0438886c7016e 0xf44484827f001a 0x208c480890b01c2) (w 0x29f45a580011226 0xbd401086830f9e 0xc01c80090026 0x8e42c0403b805e))))) (q (q (q (q (w 0xd7409e831d042e 0x273c59983951846 0xf4428383bb15fe 0x26d4119829d1056) (w 0x6dc307404394fa 0x227c065885100ff 0x9a401c804301ea 0x1bac39b87cf0012)) (q (w 0x30ec18087110fb6 0x2d2c00686c70bfe 0x1fc01240438006 0x9a461d80431166) (w 0x2142021c0030012 0x2bfc1e8882b0196 0xc36380af0bfe 0x27634187cf0012))) (q (q (w 0x203c1ff821f13a1 0x21fc0db84630716 0x255c4598835004a 0x9fc0d68395013a) (w 0x1a0c01d804308fe 0xbc01082690002 0xc004801305ea 0xee06580fc804b)) (q (w 0x35c01d80cb1069 0x941308c3b00fe 0x4c17a82690946 0x2122012c0030012) (w 0x2cdc17480cb138a 0x1f6c39b8c8109da 0xbc01080030d06 0x1c7a01dc00906b2)))) (q (q (q (w 0x5940b185310106 0x1ab435781890886 0x256443a88070642 0x10e07e85ab067a) (w 0x21fc40780551979 0x10a03fc957106a 0x4740b1804b0136 0x16ac43a88070312)) (q (w 0x1c44092807f01fa 0xe7c39587010e0e 0x1cd439b800d0602 0x11e4243857b0e62) (w 0x2cc2f789cd08ce 0xa741ca827f016a 0xa2c020851f0a16 0xdc411c803b0b4a))) (q (q (w 0x4012835903a6 0x2400982f50946 0xbc01080030072 0xa2006c00900f2) (w 0x9a45b28afd08f2 0x4e301871d03d2 0x81c0018009001a 0x4400c400d8012)) (q (w 0xa010c0150016 0x5a012c00d07fa 0x8435b82b3070e 0x324c0a440178402) (w 0x6ec0db800d002e 0x328c0018009004a 0x2403c800d0006 0x16c03080188007)))))))) (q (q (q (q (q (q (q (w 0x31c253801a8013 0x5e3b28028801b 0x6e06285f10051 0x865a583550051) (w 0x24b2012c08f0051 0x7940ba802908f2 0x1a74583402f81ee 0x2c008806c8073)) (q (w 0x17bc344400b802a 0x3141ad80288023 0x5633b86970d66 0x20c201dc35100ed) (w 0xb0401440418556 0xa2021c603047a 0xc63598031047a 0x180c0f48afd0085))) (q (q (w 0x83c017404384d2 0x872025c71d086a 0x1a8202dc1ab014a 0x12443e440618436) (w 0x19dc01040778542 0xc4305829080ff 0x1ec0144031949a 0xfa203dc6030e3a)) (q (w 0x4bc00c4083821e 0x1d402c805f02a6 0x39200cc28713a2 0x125c032805f8016) (w 0xb32032c4d11896 0x9405540758cd2 0xa2012c19f13a2 0xa1c4e8802508f6)))) (q (q (q (w 0x23e00583ac804b 0x2c359801b13bd 0x960cf80248037 0x6a04dc0f71321) (w 0x140200dc37f0322 0x17a45de800d0eb2 0x146444787270f86 0xc2c2ba400d8a42)) (q (w 0x1c2431d838302ce 0x2b543ad87550e8e 0x341e7808507f6 0x15841af8813094a) (w 0x15c4cc88830902 0x2a7412c805d10e2 0xe942f88a71063a 0x26443f5895d053a))) (q (q (w 0x1acc00a80c51222 0x19dc34b803b0302 0x152c00d899d128e 0x1a8c1bf85450a9a) (w 0x2662006c00b0a42 0x16a454e81ed0c0e 0x1fac4ae85f114e2 0x1acc00a80c51322)) (q (w 0x169433b803b0302 0x36006837f0016 0x193c30682110051 0x3200ac62d0c4a) (w 0x2c046400d811e 0x3402bc96d0037 0x149402b400d811e 0x36047800d10c2))))) (q (q (q (q (w 0xf740ef8a430fd5 0x15e005849709a6 0x3402ec6d11349 0x1654069896e810b) (w 0x21436881790226 0x312c165400d801a 0x5e26d8293002e 0x24c0068baf12c6)) (q (w 0x21600b8273001a 0x344c3806512d9 0x174c409408d810a 0x5cc17c8028813b) (w 0x34c41d40a58346 0x11ca046c085011a 0xfe443040a98362 0xa438e801e8157))) (q (q (w 0x154c47f848308fe 0x261c046801f89ba 0x24aa006c00d010a 0x21648d891f0a46) (w 0x565ee85eb0029 0x23c1df8baf0109 0x1a6400a4085801a 0x1b2c1348bdd01ee)) (q (w 0x6c20340158016 0x2de042883b011b 0xa5422f80730911 0x2d4059862504ae) (w 0x3dc13483450bde 0x1ce00580570d6e 0x2d4205ec1430845 0x190411587eb007a)))) (q (q (q (w 0x90c0d980ad00d2 0xf3c2fb804900aa 0x3b405e844f08d2 0x81c488829d01d2) (w 0x9a44a3899d068a 0x634021899912ba 0x1adc005826b1106 0x16a441d851b0a4e)) (q (w 0x15c4ae80731322 0x148c4b6852910c2 0x26644c380b7134a 0x21400689290086) (w 0x194203403d8016 0xf400b803d1076 0x5c00689dc802f 0x563328014801b))) (q (q (w 0x5641e280711361 0x5406e814f060e 0x34c4b6857118ee 0x20ec05581c50692) (w 0x2c13580aa802b 0xc84196871a802f 0x2840b0854e807b 0x6344ae824308e2)) (q (w 0xf454b40699026 0x1a41b1827b0476 0x26e4379879d1912 0x1bec37f87030e56) (w 0x267440984d70dfa 0xcd2034c95d01d2 0x1c600586411876 0x6cc038817b0499)))))) (q (q (q (q (q (w 0xa1436e872300d2 0x25b402b895d01da 0x3406980cf017e 0x63414e837f128e) (w 0x2c44180431332 0x2ac4c3883b002e 0x3608c8015134a 0x56368801b1349)) (q (w 0x24a4368808d1349 0x36006883b130e 0xcd200bc00b046d 0x2c148401b8016) (w 0x15e0058b308087 0x2102034c00b0e91 0x2c1c840718016 0x21600582de80e7))) (q (q (w 0x94a046c00b0909 0x2c38a40a18016 0x21e0058086815b 0xea05bc00b0ef1) (w 0x2c109403b8016 0x27e005809e818f 0xc2062c00b0189 0x194006400b8016)) (q (w 0x2774006c83b080e 0x5406c896c8063 0x261a00ac8610062 0x560068015003e) (w 0x2c7c5e4808d0fd5 0x1b9c02e86770d66 0x29c200fc19d020e 0xec06287eb0752)))) (q (q (q (w 0x1b4433b89a50d66 0x5400f800c8077 0xc41bf80150076 0x2a4006401f930e) (w 0x1842006c01f002a 0x24c4b140158ce6 0x2094069891a803f 0x340898595077e)) (q (w 0x23c06984ba8063 0xee0068031175e 0x7a032c0d312c5 0xec5d7811305e2) (w 0x23c07f401f801a 0x20c408982f0811b 0x34018801f011a 0x165401d8064803f))) (q (q (w 0x3400f8c4b0b92 0x20c407f88248063 0x137c0988c4b0062 0x9cc006801f07ea) (w 0x16744bd400d801a 0x24a2018c00d003f 0xce201dc911040e 0xeac4c34065801a)) (q (w 0x2d344b5801a811b 0x24a413483f910c2 0x3465288b08037 0x75c04d814a811f) (w 0x26941968a9703aa 0x12405f8c851476 0x26bc06781f503ee 0x251c14e808b156e))))) (q (q (q (q (w 0x220c29d883b133a 0x344bd83d10036 0x218408c892904d2 0x34c4b6892907f2) (w 0x57c3c087370dd6 0x220c29d883b1332 0x344ae897b0036 0xf3429380bc8127)) (q (w 0x1e6426685b30a9e 0x1c4c0488735153e 0x1ddc5b28467050a 0x26744a38911053a) (w 0x14ec41d818d01d6 0x160c4ae801b1106 0x344bd8027134a 0x24c0f4892904d2))) (q (q (w 0x28ea048c929040e 0xe240fb82d9019e 0x26d405c82190116 0x1bf437d89ab1372) (w 0x158414e853b01d6 0xad423787968127 0x12f429385e51822 0x29f410c81e70466)) (q (w 0x115c08e853b136a 0x6340758093017e 0x149c0a68c108137 0x47429d81e701de) (w 0x2a60c680eb08ae 0x28ec19681d7152d 0x1cdc04584ed06c6 0x1ca43ca80a90f02)))) (q (q (q (w 0x24c22b80bf0136 0x25b40c389910062 0x26744a3829d01a6 0x220c41d818d01d6) (w 0x266404883f50036 0xee01d800d12f6 0x1c4426871d0fd5 0x24a413480910402)) (q (w 0x1d5c575403b8076 0x4744c886ff0cd2 0xc04233824308a6 0x251c05785590ba6) (w 0x6dc4ae83d102e6 0x25ec07580cb10c2 0x269400d8883001a 0x261c494883b0066))) (q (q (w 0xce41d84070076 0x24a40658c8f10c1 0xcc0c48813090e 0x261c00d88831076) (w 0x261c00989990076 0x23a009c9290076 0xec4c38929036e 0x4c41d80cb10c2)) (q (w 0x4c032805c8027 0x261c368801e8037 0x167200fc00d0026 0xd7405240338da2) (w 0x7c41d80d312da 0x119c574403b8156 0x2cc2f780b50af6 0xf44229899101ee))))))) (q (q (q (q (q (q (w 0x8b460d405d928e 0x7a409b86030e3a 0x2dc10a805d1332 0x26e43ab81c31222) (w 0x25745d086fb0dfe 0x25ec009883b01d6 0x90a018c031001a 0x220c16e80310ba6)) (q (w 0x7c41d80ab0076 0x328c4c340138026 0x34c4b6801b003f 0x2774009c83b0026) (w 0x344bd80330037 0xc435e89868063 0x7d401a403b8026 0x52c1e98081009a))) (q (q (w 0xd62b480f70b02 0x295409586910619 0x14fc01a899100de 0x204c09382770a7a) (w 0x26744a381230372 0xa7401889870026 0x9d439980f906be 0x35406187350e0e)) (q (w 0x1cac54b823b03aa 0x9c4d281c30e62 0x244400d8185064a 0xa8a01ac00d12f6) (w 0x12bc037863f0192 0x1364ae89471322 0x14fc0268669095d 0x126c40981270a7a)))) (q (q (q (w 0x26744a3800900ce 0x4c018898709d2 0x1ccc3d780f906be 0x8ec06a87350e0e) (w 0x70c398872b152e 0x6141928027134a 0x244400d803b1106 0x4a004c00d12f6)) (q (w 0x2401a8557023e 0x13a44ae803b1106 0x260098031130e 0x13a400484c310c1) (w 0x2601889870026 0x17bc10484f90af5 0xd607b81cf016a 0x4c052813300e5))) (q (q (w 0x261c4ce824b1106 0x257406c88610062 0x244b689110036 0x4c090800d12f6) (w 0x3644418861193e 0x2574004896d0496 0xc44c3897b133a 0x26488801b001a)) (q (w 0xc44c380131506 0x52c230856a8077 0x9c13a81d50396 0x1cac1928185152e) (w 0x2182026c1c30e62 0x8d40c3804d170a 0x8040358483082a 0x261c009800909e6))))) (q (q (q (q (w 0x6c01d88830062 0x6e006897b1222 0x36443081b1148d 0x24279801b12da) (w 0x2601889870026 0x22008c1750021 0x262004c013051a 0x2aa2009c009001a)) (q (w 0x3448e8009001a 0xc6167882e8037 0x150c004809906e9 0x9cc004403b801a) (w 0x1761df8008809b 0x24aa032c1e312f9 0x3400483bf0132 0x19bc505833e80cf))) (q (q (w 0x258403281130036 0x6e0698009001a 0x3284006820d1335 0x26448940658012) (w 0x1ac2035c009001a 0xf7c2f1868d0fce 0x18241ac86250d82 0x151421c80291696)) (q (w 0x2002037c66f1962 0x1c60248055004a 0x25ac037821500ad 0x44c07689ad0dba) (w 0xa74004866f07a2 0x2fc067801b01e2 0x182423d8b2080df 0x6402c802907e2)))) (q (q (q (w 0x5fc0cb8801004a 0xd740048ca1001a 0xcb44dc822480b3 0x16408e806f0df6) (w 0xfd40ae835d00e2 0x212c078829d124a 0x2465089230196 0xa1c16940598036)) (q (w 0x1bac400803d152e 0x15402781f503ee 0x26bc55b87810092 0x164437853b099a) (w 0x249447d83d1017e 0x402e891f1246 0x6c6508191087a 0xf603380090226))) (q (q (w 0x4c448c81bf1235 0x246a01ec009007a 0x44c01e805d18ca 0x205201ec0d30012) (w 0x960248055004a 0x15c16382390111 0x25ac4dc89b507be 0xd74012811d0df6)) (q (w 0x964d083d101e2 0x94442853b0941 0x4c1ba88630332 0x32c1e8829d019e) (w 0xf400d800900ca 0x9627d896e8027 0xfd4012866f0025 0x24089811b001a)))))) (q (q (q (q (q (w 0x197c0588bc48027 0x25ba012c0090226 0x3400980250132 0x1b4401e40138012) (w 0x2b640fb827c804b 0x1ebc1c187a30b02 0x1ccc3a086fb0e52 0x3c425c84ed07be)) (q (w 0x13e14e80ed07a2 0xe0a02cc0ad00d1 0x1cac3a082b70476 0x2f2c1af87311372) (w 0x13c11c805910f6 0x3b414286e30e46 0x260c05f80cf053a 0xa4304838e80b3))) (q (q (w 0x66c1ae82870032 0x215c02c817f0592 0x19bc06580251302 0x6c00081130236) (w 0xf419380091942 0x19bc28886f68033 0x6601e80090032 0x1a8c00c84bb12c5)) (q (w 0x21a009c03d0026 0x1aa00cc66f0cbe 0x4c48386d10026 0x3403e4013807a) (w 0x1660898c64804b 0x9b41c1405d8012 0x1961ef87410e52 0x8e4032835900d1)))) (q (q (q (w 0xa143718723009e 0xa7407680cf017e 0xf444b4832701e2 0x6542e98808809f) (w 0x32c429866f009e 0x941ba805d12ce 0x246508001007a 0x9600d80130a86)) (q (w 0x14d201dc03b0025 0x9d4209814b008e 0x2e841c181d50092 0x1cac3808741152e) (w 0xd7c39887351372 0xf5c31f88771796 0x34649866f178a 0x6c14e8ca10226))) (q (q (w 0x24278803d064e 0xec02e894f0906 0x120c1d38013004a 0x9402e894f09e2) (w 0x240a00dc0130012 0x644009801b00ba 0x22009c0d30012 0x28ac13980ff0032)) (q (w 0x20b200cc0130012 0x4c00c801b84e6 0x16402040198012 0x2400680130032) (w 0x6600980090036 0x1b4400dc0131455 0x34009803101c6 0x8c2bd40258032))))) (q (q (q (q (w 0x2d42f780350022 0xbe44b58057042a 0x92c40b88190cde 0xfd425182bb01b2) (w 0x10413988370226 0x6c0048ca1004a 0x3400980310032 0x2400982731516)) (q (w 0xfc01b814a8023 0x174c0bb809702a2 0xa402b80c70266 0x206c5b7896b0dce) (w 0xe5415882db0cde 0x20dc08980050496 0x20cc0ad80df0036 0x9cc41a80310022))) (q (q (w 0x328400680250082 0x2a2c00c80130012 0x16004801304e6 0x64071869318e5) (w 0x4c4412800d0062 0x20cc32e80051056 0x102008c0090026 0x1409888250da2)) (q (w 0x4c018801901c6 0x1d8200dc009001a 0x12d450f8cbb131e 0x70c29e853f0e62) (w 0x205c1eb88190c9a 0x208c14e80d901f6 0x12340e4801b0322 0x20ac41b8ca1106a)))) (q (q (q (w 0x240028131104a 0x4c018801901c6 0xc0268011001a 0x11e404f8c5c800b) (w 0x1400e400980f6 0x5c0028060801b 0xf9c00781110ce2 0x6ac33d856500a6)) (q (w 0x1403c400f800a 0x4e00281168023 0xc4d284d50029 0x54002800a802b) (w 0x5600189a50672 0x5400cc005035d 0x6e001883a802b 0x1b4400a401d801a))) (q (q (w 0x8e03c8928802b 0x140018987002a 0x144c0508220802b 0x19dc022841b1292) (w 0x3dc14a800f00fe 0x1d424b818703ca 0xc4bd801509a2 0x44494400f800a)) (q (w 0x4f41228016804b 0xc043f586490e22 0x220c5a5802112d6 0x86002835906be) (w 0x1c4410d83110341 0x182401780170602 0x121c059862b0c16 0x1bec3d18813050e))))))))) (q (q (q (q (q (q (w 0x3c44ae83d107be 0x8400e8187001e 0x5407b81e5052a 0x2662007c0050006) (w 0xc07b800f0012 0x140018023002a 0x2408b89108013 0x140d780050006)) (q (w 0x91432b805a8013 0x2c4bd400f800a 0x24a436880e3134a 0x14004896d0022) (w 0x1824360400b8006 0x140d7800a802b 0x140048a888017 0x86001896c803b))) (q (q (w 0x6aa00ec009003a 0x141384023800a 0xd600280428063 0x21201bc0050175) (w 0x140de403b800a 0xfe0028262807b 0xba020c00503c9 0x14079402f800a)) (q (w 0x16002804a8087 0x6a022c003130d 0x2c41880231932 0x20ea00dc00d01ee) (w 0x6c41780070032 0x74005800d1062 0xc00c8986800f 0x18c017401b8016)))) (q (q (q (w 0x3c01f80c7002e 0x7f407b80410046 0x46c004800312da 0x3e00d820b000e) (w 0x46c44182dd1759 0xbe4b5803a803b 0x1d0408e83310705 0x26e406880c10e02)) (q (w 0x1a44162816b0e6a 0x7e41af86330d52 0x31c2c580168077 0xbac01f84830166) (w 0x8c00c896d019a 0x27200bc0410012 0x2c743c087030f46 0x14066899905d6))) (q (q (w 0x25ec4ae80f1091a 0x2400b801912da 0x6c003800f0006 0x1e0018024800b) (w 0x3e00d820b000a 0x4400480190219 0x1600d8005001e 0x241c10580031221)) (q (w 0x2442007c0050016 0x24007802d0032 0x20ea002c00b000a 0x4c0024009801a) (w 0x10c041806c800b 0x3604a827c8017 0x12a2007c0031321 0x25b2008ca1f110e))))) (q (q (q (q (w 0x2200bc11b03fa 0x1400740098032 0x260018008801f 0xd1c13780350d71) (w 0x1a5c018897b166a 0x26940138003134a 0x8e368801b8006 0x25ec0118c4b0089)) (q (w 0x118401e40258006 0xac26886770836 0x942c1849709a2 0xc4bd8023008a) (w 0x26ac0518010804f 0x175c37e81f908d6 0x16a402a87a3175a 0x2740c580e9074a))) (q (q (w 0x6c488899d001e 0x84012895d0012 0x8c0228003004e 0x54053800a8023) (w 0xbe401780290c12 0x4444180370072 0x25ec01180450cee 0xc01380170006)) (q (w 0x1b4400f400b8012 0x142008c0030036 0x267400e85390c0a 0x69200ac35f02ba) (w 0x1dc4d5858503b2 0xe0c3a0874307be 0x1fe200bc56104f2 0x7e0b5829f028e)))) (q (q (q (w 0x14ac3558015002e 0x1584357851d0d4e 0xd7c0c5848d01e2 0x287c1444015933a) (w 0x14e439880490796 0x5742468ae1003a 0xca40b5401786be 0x1fa41c1401d863e)) (q (w 0x7c2f382790d62 0x5400b803b003a 0x12341fa80f10ac2 0x261c241835f0316) (w 0x4401082010046 0x6c4ce89110012 0x2c0018001001e 0x6d412a8c04802b))) (q (q (w 0x54409888b050e 0x33443086a30402 0x2400d80110042 0x140018023130e) (w 0x1447a8882800b 0x3344308023130e 0x46c25b80110042 0x1600580030012)) (q (w 0x224c1c187250019 0x204c2e988610656 0x1d0437d87a10f46 0xd7c36883df130e) (w 0x6c2b080010316 0x4540fb80f107b2 0x16a4005800907a2 0x2444007800512ba)))))) (q (q (w 0x154229400d8006 0xcc0464011832a 0x3444180111026 0x24078800512ba) (w 0x6c00580031222 0x60098001001e 0xc000805f1331 0xc80070032)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  intro h10 h20 h44 h58 h59 h64 h92 h110 h111 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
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
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3903,(R u1 Z7 1),(R u1 Z7 1)⟩,Z971,(R Z1843 u44 44),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z305,Z3976,Z305,Z305⟩,Z1214,(R u120 Z2053 120),Z3052⟩,⟨⟨Z539,Z4053,Z539,Z539⟩,(R u92 Z1444 92),Z2274,Z3437⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,(R u64 Z1610 64),Z2593,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u37 Z1882 37),(R u120 Z2901 120)⟩,⟨⟨Z378,Z3995,Z378,Z378⟩,(R u57 Z1251 57),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨⟨(R u92 Z601 92),Z4071,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1507,Z2340,Z3525⟩,⟨⟨Z806,Z4158,Z806,Z806⟩,Z1723,Z2645,Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u121 Z2932 121)⟩,⟨⟨(R u10 Z463 10),(R Z4017 u20 20),(R u10 Z463 10),(R u10 Z463 10)⟩,Z1358,(R (R Z2195 u44 44) u59 59),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4089,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1538,(R Z2406 u63 63),Z3614⟩,⟨Z827,Z1758,(R u120 Z2686 120),Z3823⟩⟩,⟨⟨⟨Z181,Z3958,Z181,Z181⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2976 121)⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,(R u92 Z1427 92),Z2258,Z3323⟩,⟨⟨Z744,Z4114,Z744,Z744⟩,Z1565,(R u57 Z2490 57),Z3665⟩,⟨Z921,Z1799,(R u101 (R u85 Z2746 85) 101),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R u65 Z21 65),(R u65 Z21 65)⟩,Z988,Z1855,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z332,(R Z3982 u20 20),Z332,Z332⟩,Z1219,Z2059,(R u92 Z3094 92)⟩,⟨⟨Z547,Z4057,Z547,Z547⟩,(R u21 Z1462 21),(R u37 Z2284 37),Z3467⟩,⟨⟨Z782,Z4139,Z782,Z782⟩,(R u92 Z1644 92),(R Z2615 u59 59),Z3752⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,(R u85 Z1061 85),(R u101 Z1891 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,(R u121 Z1271 121),(R (R Z2138 u44 44) u58 58),(R u64 Z3162 64)⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,Z1515,Z2345,Z3563⟩,⟨Z811,Z1728,Z2650,Z3783⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨(R u10 Z470 10),(R Z4021 u20 20),(R u10 Z470 10),(R u10 Z470 10)⟩,(R (R Z1366 u28 28) u59 59),(R Z2219 u111 111),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z671,Z4098,Z671,Z671⟩,Z1542,(R u64 Z2445 64),Z3620⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R u120 Z2690 120),Z3833⟩⟩,⟨⟨⟨Z186,(R Z3963 u20 20),Z186,Z186⟩,(R u85 Z1167 85),Z2016,(R u121 Z2980 121)⟩,⟨⟨Z518,Z4039,Z518,Z518⟩,(R u92 Z1431 92),Z2262,Z3331⟩,⟨⟨Z749,Z4118,Z749,Z749⟩,(R u127 Z1583 127),Z2541,Z3672⟩,⟨Z926,Z1809,(R Z2777 u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,Z1868,(R u127 Z2850 127)⟩,⟨⟨Z343,Z3986,Z343,Z343⟩,(R u120 Z1223 120),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨Z559,Z4062,Z559,Z559⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3496⟩,⟨⟨Z789,Z4145,Z789,Z789⟩,(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3931,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4003,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1288,(R Z2167 u74 74),(R Z3183 u58 58)⟩,⟨⟨Z647,Z4081,Z647,Z647⟩,Z1521,Z2349,Z3574⟩,⟨Z816,Z1749,Z2676,Z3791⟩⟩,⟨⟨⟨Z152,Z3949,Z152,Z152⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨(R u10 Z474 10),(R Z4025 u20 20),(R u10 Z474 10),(R u10 Z474 10)⟩,(R u92 Z1376 92),Z2250,(R u64 Z3280 64)⟩,⟨⟨(R Z718 u74 74),Z4104,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1546,Z2479,Z3651⟩,⟨(R u85 (R u65 Z873 65) 85),Z1773,Z2697,Z3859⟩⟩,⟨⟨⟨Z284,Z3967,Z284,Z284⟩,(R u85 Z1171 85),Z2029,(R u121 Z3027 121)⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,(R u92 Z1435 92),Z2266,Z3351⟩,⟨⟨Z758,Z4124,Z758,Z758⟩,(R u127 Z1589 127),(R Z2565 u58 58),Z3708⟩,⟨Z932,Z1815,(R u120 Z2793 120),Z3888⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1030 92),(R u37 Z1874 37),(R u120 Z2891 120)⟩,⟨⟨(R Z352 u69 69),Z3991,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1229,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z564,Z4067,Z564,Z564⟩,(R u85 Z1493 85),Z2330,Z3517⟩,⟨⟨Z796,Z4151,Z796,Z796⟩,(R u101 (R u65 Z1698 65) 101),Z2641,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3935,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,Z1905,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4011,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1339 u74 74),Z2188,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z656,Z4085,Z656,Z656⟩,Z1532,Z2387,Z3591⟩,⟨Z821,Z1753,(R u120 Z2680 120),Z3817⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,Z1129,(R u37 Z1970 37),(R u121 Z2945 121)⟩,⟨⟨(R u10 Z478 10),(R Z4029 u20 20),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u92 Z1423 92),Z2254,Z3318⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4108,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1553,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3658⟩,⟨Z902,Z1785,(R u37 (R u21 Z2720 21) 37),Z3863⟩⟩,⟨⟨⟨Z293,Z3971,Z293,Z293⟩,Z1196,(R u120 Z2045 120),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,(R u92 Z1439 92),Z2270,Z3427⟩,⟨⟨(R Z773 u111 111),Z4128,(R Z773 u111 111),(R Z773 u111 111)⟩,(R u127 Z1598 127),Z2589,Z3716⟩,⟨Z956,Z1837,Z2797,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3904,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R Z1844 u44 44),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z308,Z3978,Z308,Z308⟩,(R u120 Z1215 120),(R u120 Z2054 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z542,Z4054,Z542,Z542⟩,(R u92 Z1445 92),Z2275,Z3439⟩,⟨⟨Z779,Z4135,Z779,Z779⟩,(R Z1627 u28 28),Z2594,Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3924,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z396,Z3996,Z396,Z396⟩,Z1256,Z2117,Z3158⟩,⟨⟨(R Z613 u74 74),Z4072,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1511,Z2341,Z3546⟩,⟨⟨Z807,Z4159,Z807,Z807⟩,Z1724,Z2646,Z3776⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),Z1931,(R u121 Z2933 121)⟩,⟨⟨(R u10 Z465 10),(R Z4018 u20 20),(R u10 Z465 10),(R u10 Z465 10)⟩,(R (R Z1363 u28 28) u59 59),(R Z2196 u59 59),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4090,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1539,Z2435,Z3615⟩,⟨Z830,Z1760,Z2687,Z3824⟩⟩,⟨⟨⟨Z182,Z3959,Z182,Z182⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u121 Z2977 121)⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,(R u92 Z1428 92),Z2259,Z3325⟩,⟨⟨Z745,Z4115,Z745,Z745⟩,Z1570,Z2511,Z3666⟩,⟨Z922,Z1800,Z2753,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3908,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,Z1862,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z333,Z3983,Z333,Z333⟩,Z1220,Z2064,(R Z3099 u128 128)⟩,⟨⟨Z548,Z4058,Z548,Z548⟩,(R u21 Z1467 21),(R u37 Z2285 37),Z3488⟩,⟨⟨Z783,Z4141,Z783,Z783⟩,(R Z1656 u128 128),(R Z2616 u59 59),Z3753⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3928,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,(R u121 Z1274 121),(R Z2164 u110 110),(R u64 Z3172 64)⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,Z1516,Z2346,Z3564⟩,⟨Z812,Z1729,Z2655,Z3784⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨(R u10 Z471 10),(R Z4022 u20 20),(R u10 Z471 10),(R u10 Z471 10)⟩,(R Z1367 u59 59),Z2220,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u10 Z678 10),Z4099,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1543,(R u64 Z2449 64),Z3632⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R u120 Z2691 120),Z3835⟩⟩,⟨⟨⟨Z187,Z3964,Z187,Z187⟩,(R u85 Z1168 85),Z2018,(R u121 Z2981 121)⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,(R u92 Z1432 92),Z2263,Z3339⟩,⟨⟨Z751,Z4119,Z751,Z751⟩,(R u127 Z1586 127),Z2551,Z3679⟩,⟨Z927,Z1811,(R u120 Z2790 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1023 92),Z1869,(R u127 Z2852 127)⟩,⟨⟨Z344,Z3987,Z344,Z344⟩,(R u120 Z1226 120),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨⟨Z560,Z4063,Z560,Z560⟩,(R u85 Z1484 85),(R u101 Z2320 101),Z3500⟩,⟨⟨Z790,Z4146,Z790,Z790⟩,(R u37 (R u1 Z1677 1) 37),Z2626,Z3757⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4004,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u10 Z1296 10),(R (R Z2168 u74 74) u110 110),Z3193⟩,⟨⟨Z648,Z4082,Z648,Z648⟩,Z1527,Z2353,Z3577⟩,⟨Z817,Z1750,Z2677,Z3792⟩⟩,⟨⟨⟨Z156,Z3950,Z156,Z156⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨(R u10 Z475 10),(R Z4026 u20 20),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1393,Z2251,(R u64 Z3283 64)⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4105,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1547,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3652⟩,⟨(R u85 (R u65 Z875 65) 85),Z1774,(R u37 (R u21 Z2710 21) 37),Z3860⟩⟩,⟨⟨⟨Z287,Z3968,Z287,Z287⟩,Z1180,(R Z2035 u56 56),(R u121 Z3028 121)⟩,⟨⟨Z524,Z4044,Z524,Z524⟩,(R u92 Z1436 92),Z2267,Z3395⟩,⟨⟨Z764,Z4125,Z764,Z764⟩,(R u127 Z1592 127),Z2579,Z3712⟩,⟨Z934,Z1817,(R u120 Z2794 120),Z3891⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3920,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u92 Z1032 92),(R u37 Z1875 37),(R u120 Z2892 120)⟩,⟨⟨Z354,Z3992,Z354,Z354⟩,Z1235,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,Z1496,Z2332,Z3521⟩,⟨⟨Z797,Z4152,Z797,Z797⟩,(R u101 (R u65 Z1703 65) 101),Z2642,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3937,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z455 u74 74),Z4012,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1341,(R (R Z2191 u44 44) u59 59),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,Z1533,Z2389,Z3598⟩,⟨Z822,Z1754,Z2682,Z3818⟩⟩,⟨⟨⟨Z175,Z3954,Z175,Z175⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u121 Z2973 121)⟩,⟨⟨(R u10 Z479 10),(R Z4031 u20 20),(R u10 Z479 10),(R u10 Z479 10)⟩,(R u92 Z1424 92),Z2255,Z3319⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4109,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1554,(R (R Z2486 u111 111) u128 128),Z3660⟩,⟨Z903,Z1788,(R u101 (R u85 Z2736 85) 101),Z3864⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3972,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1204 u20 20) u56 56),(R u120 Z2047 120),(R u121 Z3039 121)⟩,⟨⟨Z532,Z4050,Z532,Z532⟩,(R u92 Z1440 92),Z2271,Z3432⟩,⟨⟨(R Z775 u111 111),Z4130,(R Z775 u111 111),(R Z775 u111 111)⟩,(R u127 Z1599 127),Z2590,Z3718⟩,⟨(R Z957 u20 20),(R Z1839 u44 44),Z2799,(R Z3900 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,Z1845,(R u120 Z2838 120)⟩,⟨⟨Z309,Z3979,Z309,Z309⟩,Z1216,Z2055,(R u92 Z3088 92)⟩,⟨⟨Z543,Z4055,Z543,Z543⟩,Z1447,Z2276,Z3445⟩,⟨⟨Z780,Z4136,Z780,Z780⟩,(R u92 Z1633 92),Z2604,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z400,Z3997,Z400,Z400⟩,(R u121 Z1265 121),(R u10 Z2124 10),(R u64 Z3160 64)⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1512,Z2342,Z3550⟩,⟨⟨Z809,Z4165,Z809,Z809⟩,Z1726,Z2647,Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3943 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u121 Z2934 121)⟩,⟨⟨(R u10 Z466 10),(R Z4019 u20 20),(R u10 Z466 10),(R u10 Z466 10)⟩,(R (R Z1364 u28 28) u59 59),(R Z2217 u111 111),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4092,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1540,(R u64 Z2438 64),Z3616⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,Z2688,Z3825⟩⟩,⟨⟨⟨Z183,Z3961,Z183,Z183⟩,(R u85 Z1159 85),(R Z2009 u111 111),(R u121 Z2978 121)⟩,⟨⟨Z516,Z4037,Z516,Z516⟩,(R u92 Z1429 92),Z2260,Z3327⟩,⟨⟨Z747,Z4116,Z747,Z747⟩,(R Z1577 u63 63),(R u121 Z2516 121),Z3668⟩,⟨Z924,Z1801,Z2770,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1017 92),Z1865,(R u120 Z2842 120)⟩,⟨⟨Z334,Z3984,Z334,Z334⟩,(R u120 Z1221 120),(R u57 Z2067 57),Z3105⟩,⟨⟨Z551,Z4059,Z551,Z551⟩,Z1470,(R u37 Z2287 37),Z3491⟩,⟨⟨Z784,Z4142,Z784,Z784⟩,Z1659,(R Z2618 u59 59),Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3929,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z405,Z4001,Z405,Z405⟩,(R u121 Z1280 121),(R (R Z2165 u74 74) u110 110),(R u64 Z3173 64)⟩,⟨⟨(R Z643 u5 5),Z4079,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1518,Z2347,Z3570⟩,⟨Z813,Z1734,Z2661,Z3786⟩⟩,⟨⟨⟨Z148,Z3947,Z148,Z148⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨⟨(R u10 Z472 10),(R Z4023 u20 20),(R u10 Z472 10),(R u10 Z472 10)⟩,(R u92 Z1372 92),(R Z2221 u111 111),(R u64 Z3276 64)⟩,⟨⟨Z700,Z4100,Z700,Z700⟩,Z1544,(R u64 Z2451 64),Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),Z1770,(R u120 Z2692 120),Z3854⟩⟩,⟨⟨⟨Z189,Z3965,Z189,Z189⟩,(R u85 Z1169 85),Z2024,(R u121 Z2982 121)⟩,⟨⟨Z520,Z4041,Z520,Z520⟩,(R u92 Z1433 92),Z2264,Z3341⟩,⟨⟨Z752,Z4121,Z752,Z752⟩,Z1587,(R Z2562 u58 58),Z3694⟩,⟨Z929,Z1813,(R u120 Z2791 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1026 92),Z1870,(R u120 Z2888 120)⟩,⟨⟨(R Z347 u69 69),Z3988,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1227 120),(R u57 Z2080 57),(R Z3129 u63 63)⟩,⟨⟨Z561,Z4065,Z561,Z561⟩,(R u85 Z1487 85),(R u101 Z2322 101),Z3503⟩,⟨⟨Z794,Z4148,Z794,Z794⟩,(R u37 (R u1 Z1678 1) 37),Z2630,Z3758⟩⟩,⟨⟨⟨Z113,Z3933,Z113,Z113⟩,(R u85 Z1069 85),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u10 Z1305 10),(R (R Z2169 u74 74) u110 110),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z651,Z4083,Z651,Z651⟩,Z1529,Z2354,Z3578⟩,⟨Z818,Z1751,(R u120 Z2678 120),Z3810⟩⟩,⟨⟨⟨Z159,Z3951,Z159,Z159⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨(R u10 Z476 10),(R Z4027 u20 20),(R u10 Z476 10),(R u10 Z476 10)⟩,(R u92 Z1421 92),Z2252,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4106,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z1548,(R (R Z2483 u110 110) u111 111),Z3653⟩,⟨Z883,Z1775,(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨Z288,Z3969,Z288,Z288⟩,Z1182,Z2042,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,(R u92 Z1437 92),Z2268,Z3412⟩,⟨⟨Z767,Z4126,Z767,Z767⟩,(R u127 Z1595 127),Z2586,Z3713⟩,⟨Z936,Z1818,(R u120 Z2795 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3921,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u92 Z1033 92),(R u37 Z1878 37),(R u120 Z2895 120)⟩,⟨⟨Z359,Z3993,Z359,Z359⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4069,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1500,Z2335,Z3522⟩,⟨⟨Z804,Z4156,Z804,Z804⟩,(R u101 (R u65 Z1704 65) 101),Z2643,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R u121 Z2930 121)⟩,⟨⟨(R u10 Z460 10),Z4013,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1352,(R (R Z2193 u44 44) u59 59),(R Z3209 u110 110)⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,Z1536,Z2395,Z3610⟩,⟨Z823,Z1755,(R u120 Z2684 120),Z3820⟩⟩,⟨⟨⟨Z177,Z3955,Z177,Z177⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u121 Z2974 121)⟩,⟨⟨(R u10 Z480 10),(R Z4032 u20 20),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u92 Z1425 92),Z2256,Z3321⟩,⟨⟨Z724,Z4111,Z724,Z724⟩,Z1558,(R (R Z2487 u110 110) u128 128),Z3661⟩,⟨(R Z904 u20 20),Z1796,(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3973,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1205 u20 20) u56 56),(R u120 Z2049 120),(R u121 Z3040 121)⟩,⟨⟨Z533,Z4051,Z533,Z533⟩,(R u92 Z1441 92),Z2272,Z3433⟩,⟨⟨(R Z776 u111 111),Z4131,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1600,Z2591,Z3721⟩,⟨(R Z959 u20 20),(R Z1840 u44 44),Z2804,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,Z1848,(R u120 Z2839 120)⟩,⟨⟨Z331,(R Z3981 u20 20),Z331,Z331⟩,(R u120 Z1217 120),(R u120 Z2057 120),(R u92 Z3093 92)⟩,⟨⟨Z545,Z4056,Z545,Z545⟩,(R u21 Z1449 21),(R u37 Z2278 37),Z3465⟩,⟨⟨Z781,Z4138,Z781,Z781⟩,(R u92 Z1638 92),Z2610,Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u120 Z2908 120)⟩,⟨⟨Z402,Z3998,Z402,Z402⟩,(R u121 Z1268 121),(R u10 Z2135 10),(R u64 Z3161 64)⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,Z1513,Z2343,Z3560⟩,⟨Z810,Z1727,Z2649,Z3782⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨(R u10 Z469 10),(R Z4020 u20 20),(R u10 Z469 10),(R u10 Z469 10)⟩,(R (R Z1365 u28 28) u59 59),(R Z2218 u111 111),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4097,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1541,Z2439,Z3619⟩,⟨(R u21 (R u1 Z842 1) 21),Z1762,Z2689,Z3830⟩⟩,⟨⟨⟨Z184,Z3962,Z184,Z184⟩,(R u85 Z1166 85),Z2011,(R u121 Z2979 121)⟩,⟨⟨Z517,Z4038,Z517,Z517⟩,(R u92 Z1430 92),Z2261,Z3328⟩,⟨⟨Z748,Z4117,Z748,Z748⟩,Z1582,Z2537,Z3670⟩,⟨Z925,Z1808,Z2771,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1020 92),Z1867,(R u127 Z2849 127)⟩,⟨⟨Z335,Z3985,Z335,Z335⟩,Z1222,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨Z556,Z4060,Z556,Z556⟩,(R u85 Z1475 85),(R u37 Z2290 37),Z3495⟩,⟨⟨Z787,Z4143,Z787,Z787⟩,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3755⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3930,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4002,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1282,(R (R Z2166 u74 74) u110 110),(R u64 Z3174 64)⟩,⟨⟨Z645,Z4080,Z645,Z645⟩,Z1519,Z2348,Z3572⟩,⟨Z815,Z1735,(R u120 Z2674 120),Z3789⟩⟩,⟨⟨⟨Z150,Z3948,Z150,Z150⟩,(R u85 Z1109 85),Z1958,(R u121 Z2939 121)⟩,⟨⟨(R u10 Z473 10),(R Z4024 u20 20),(R u10 Z473 10),(R u10 Z473 10)⟩,(R u92 Z1375 92),(R Z2222 u111 111),(R u64 Z3277 64)⟩,⟨⟨Z705,Z4103,Z705,Z705⟩,Z1545,(R Z2457 u44 44),Z3645⟩,⟨(R u85 (R u65 Z868 65) 85),Z1771,Z2693,Z3858⟩⟩,⟨⟨⟨Z262,Z3966,Z262,Z262⟩,(R u85 Z1170 85),Z2026,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z521,Z4042,Z521,Z521⟩,(R u92 Z1434 92),Z2265,Z3345⟩,⟨⟨Z753,Z4122,Z753,Z753⟩,(R u127 Z1588 127),(R Z2563 u58 58),Z3707⟩,⟨Z930,Z1814,(R u120 Z2792 120),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1029 92),(R u37 Z1873 37),(R u120 Z2889 120)⟩,⟨⟨(R Z349 u69 69),Z3990,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1228 120),(R u121 Z2093 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z563,Z4066,Z563,Z563⟩,(R u85 Z1490 85),(R (R Z2325 u110 110) u111 111),Z3505⟩,⟨⟨Z795,Z4149,Z795,Z795⟩,(R u101 (R u65 Z1692 65) 101),Z2639,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),Z2170,(R Z3206 u128 128)⟩,⟨⟨Z654,Z4084,Z654,Z654⟩,Z1530,Z2383,Z3579⟩,⟨Z819,Z1752,(R u120 Z2679 120),Z3813⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3952,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1128,(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨(R u10 Z477 10),(R Z4028 u20 20),(R u10 Z477 10),(R u10 Z477 10)⟩,(R u92 Z1422 92),Z2253,Z3317⟩,⟨⟨(R Z721 u110 110),Z4107,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1551,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3656⟩,⟨Z901,Z1782,(R u37 (R u21 Z2719 21) 37),Z3862⟩⟩,⟨⟨⟨Z291,Z3970,Z291,Z291⟩,Z1190,(R u120 Z2043 120),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z530,Z4047,Z530,Z530⟩,(R u92 Z1438 92),Z2269,Z3413⟩,⟨⟨(R Z772 u111 111),Z4127,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u127 Z1597 127),Z2588,Z3715⟩,⟨Z954,Z1822,Z2796,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z3922 u20 20),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u92 Z1035 92),(R u37 Z1879 37),(R u120 Z2897 120)⟩,⟨⟨Z360,Z3994,Z360,Z360⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u92 Z597 92),Z4070,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1504,Z2336,Z3524⟩,⟨⟨Z805,Z4157,Z805,Z805⟩,Z1712,Z2644,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R u121 Z2931 121)⟩,⟨⟨(R u10 Z462 10),Z4014,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1355,(R (R Z2194 u44 44) u59 59),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4088,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1537,Z2400,Z3613⟩,⟨Z824,Z1757,(R u120 Z2685 120),Z3821⟩⟩,⟨⟨⟨Z179,Z3956,Z179,Z179⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z2975 121)⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,(R u92 Z1426 92),Z2257,Z3322⟩,⟨⟨Z734,Z4112,Z734,Z734⟩,Z1559,Z2488,Z3663⟩,⟨(R Z906 u20 20),Z1798,(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨Z300,Z3974,Z300,Z300⟩,Z1213,(R u120 Z2051 120),(R u121 Z3041 121)⟩,⟨⟨Z534,Z4052,Z534,Z534⟩,(R u92 Z1443 92),Z2273,Z3436⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1606,Z2592,Z3722⟩,⟨Z969,(R Z1842 u44 44),Z2806,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
