import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2743904 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080472116) (lf 286725) (lf 286725)) (lf 1433773) (lf 123709085556881) (lf 17114816699)) (node (lf 918828891648401540) (lf 12550856883) (lf 123709890928845) (lf 3375401)) (node (lf 87421711769747) (lf 103915996946589) (lf 9003074083391570215076) (lf 3424615)) (node (lf 29140078370853) (lf 56630687948871) (lf 17114718383) (lf 139648446742556))) (node (node (node (lf 4630585349) (lf 704579) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 5704933397) (lf 9445872513900345000124)) (node (lf 7674638256168252833928) (lf 9002857885867424645268) (lf 69825364451359) (lf 3522869)) (node (lf 121506572230805) (lf 4228243487) (lf 9076870067985174806694) (lf 3449251)) (node (lf 6641602578041397330052) (lf 127557309071496) (lf 1071986469257216176) (lf 139648580960286))) (node (node (node (lf 2617434119) (lf 125358553464916) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 52232641372183) (lf 9408965512754617893054)) (node (lf 12147925139) (lf 12416622761) (lf 6510321697) (lf 3342661)) (node (lf 855771900802187406) (lf 1144019321196232862) (lf 1925227) (lf 3539327)) (node (lf 100616656707719) (lf 15906513101) (lf 2056439) (lf 15301640227))) (node (node (node (lf 11342520455) (lf 15772418144) (lf 11342520455) (lf 11342520455)) (lf 3288670225) (lf 9224371956933029675162) (lf 3514795)) (node (lf 47832447049751) (lf 8389107771) (lf 8634112179769926238370) (lf 3424599)) (node (lf 15100813471) (lf 1630403) (lf 15906676909) (lf 139647641436176)) (node (lf 10920940892388331913224) (lf 14966972615) (lf 16443416757) (lf 11274993704)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 15101206673) (lf 68726792364093)) (node (lf 96217938927759) (lf 1387141674136125476) (lf 123709890863261) (lf 3522857)) (node (lf 120409073885339) (lf 851282596235411612) (lf 61029942616103) (lf 3211631)) (node (lf 55528088969221) (lf 13893165191) (lf 9372022478413690945710) (lf 98966650126366))) (node (node (node (lf 10000343173) (lf 15301640259) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 117112149942421) (lf 2089087)) (node (lf 10403094675) (lf 1396149973036711958) (lf 105784551419033653416149022) (lf 3506487)) (node (lf 121506572181645) (lf 69823216672815) (lf 7047274537) (lf 3219847)) (node (lf 1368103) (lf 1925325) (lf 1007715) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 794711) (lf 17249050849)) (node (lf 10537312389) (lf 12819341499) (lf 141302345474257) (lf 3342663)) (node (lf 999903581552459918) (lf 1441185969645944864) (lf 1007723) (lf 10939924496)) (node (lf 127005875364007) (lf 13758931085) (lf 2056419) (lf 1925155))) (node (node (node (lf 1122437) (lf 15772450916) (lf 1122437) (lf 1122437)) (lf 11879686289) (lf 68725718605853) (lf 3326217)) (node (lf 12416458901) (lf 4094074909) (lf 59930430971941) (lf 3211609)) (node (lf 15100813457) (lf 55531042086981) (lf 139104127590605) (lf 92369446043676)) (node (lf 97318121824393) (lf 16040714383) (lf 3080296) (lf 11275165736)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 6107586579) (lf 14020088513050138345532)) (node (lf 927837190414786694) (lf 103916265447589) (lf 139103053717661) (lf 3260715)) (node (lf 981886983952629915) (lf 1135011022027194524) (lf 13208337187768711561254) (lf 3359091)) (node (lf 88255274414894044026257412) (lf 13356277897) (lf 17248936145) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 1925187) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 1098999269653364884) (lf 1720444884831944766)) (node (lf 1220629) (lf 855785096552530086) (lf 123710025097375) (lf 3375425)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 128108608659625) (lf 3441021)) (node (lf 56628540153895) (lf 1794243) (lf 811059) (lf 1335363))) (node (node (node (lf 13356032135) (lf 15435874390) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 6376087635) (lf 3227907)) (node (lf 14295408773) (lf 12819325083) (lf 1013431976714698912) (lf 3260747)) (node (lf 6509830175) (lf 175926021586976) (lf 2056427) (lf 9664225296)) (node (lf 8486322024707295297670) (lf 1695823) (lf 1859763) (lf 16912769148))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 3691421747) (lf 68725718556701) (lf 3277079)) (node (lf 10738630792) (lf 8389107741) (lf 13134568224772871192612) (lf 3514795)) (node (lf 319523) (lf 13758931077) (lf 69826438291535) (lf 13087506460)) (node (lf 8560118009301034123428) (lf 14027448465) (lf 8389615675) (lf 100067638165556)))) (node (node (node (node (lf 873787397950718084) (lf 138550679928886) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 14698569875) (lf 141304224522429)) (node (lf 6493974569610265067656) (lf 9002857885867424759972) (lf 69825498701911) (lf 3391797)) (node (lf 51131384602653) (lf 8523341883) (lf 9076870068535266394278) (lf 3252619)) (node (lf 125906229469349) (lf 127557309087940) (lf 17248886961) (lf 126454441230366))) (node (node (node (lf 13221798021) (lf 17046683715) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 5839151175) (lf 9445881521099734106302)) (node (lf 46732801187861) (lf 1107989974287311014) (lf 1008928926708908190) (lf 3547567)) (node (lf 105014166282395) (lf 140200551768223) (lf 1908965) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 2056437) (lf 704547))) (node (node (node (lf 9731907719) (lf 17046683734) (lf 9731907719) (lf 9731907719)) (lf 3288719401) (lf 16846151899) (lf 3326211)) (node (lf 117110136283269) (lf 9224227824150620029082) (lf 1153045214430625952) (lf 3391829)) (node (lf 10805829789) (lf 581699) (lf 13429720636300764741676) (lf 123154966773776)) (node (lf 10920688686960707141640) (lf 14027448519) (lf 16980549845) (lf 100066832859176))) (node (node (node (lf 95118293082253) (lf 17046683755) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 139103322218715) (lf 3227941)) (node (lf 101165808386184) (lf 95509714816837451367415836) (lf 9003074085041039229124) (lf 3457381)) (node (lf 1368227) (lf 125908377247941) (lf 17114718439) (lf 125354795368476)) (node (lf 8560118009301034107016) (lf 15101206733) (lf 17114833147) (lf 12080300084))))) (node (node (node (node (node (lf 286727) (lf 15772057652) (lf 286727) (lf 286727)) (lf 1417379) (lf 1843409) (lf 16846119099)) (node (lf 918828892453707908) (lf 12282388627) (lf 139103322218709) (lf 3408169)) (node (lf 102815008792731) (lf 139100905971885) (lf 9003074085041038983332) (lf 3457383)) (node (lf 55528357437477) (lf 56630687883271) (lf 16040714415) (lf 10603487262))) (node (node (node (lf 2483200005) (lf 1597526) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 6241820693) (lf 9445872513899808129212)) (node (lf 1204243) (lf 1499191) (lf 69825364418639) (lf 3359031)) (node (lf 121508719730843) (lf 8523341871) (lf 1908841) (lf 3473785)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 1153052362329948336) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 126458065109076) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 12617996332616565440534) (lf 17249067261)) (node (lf 14295408787) (lf 101717040857256) (lf 141302345490653) (lf 3211591)) (node (lf 999887088878043278) (lf 1144019320927797406) (lf 893035) (lf 85771570872336)) (node (lf 127005875314855) (lf 14027432077) (lf 2023651) (lf 15302156388))) (node (node (node (lf 9731907717) (lf 138553498501216) (lf 9731907717) (lf 9731907717)) (lf 11879702697) (lf 1810525) (lf 3547567)) (node (lf 47832446984199) (lf 33539064504349) (lf 1876069) (lf 3473751)) (node (lf 10805813393) (lf 1728707) (lf 16980484301) (lf 86871887822876)) (node (lf 97318121824421) (lf 16040714439) (lf 17114783975) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 1728595) (lf 1711436586065690716)) (node (lf 113810124972175) (lf 1387141674136125460) (lf 139103322218653) (lf 3162411)) (node (lf 102815008776339) (lf 1135011022429913260) (lf 61029808365639) (lf 3285391)) (node (lf 55528894341157) (lf 15503777927) (lf 16040960233) (lf 100066161770526))) (node (node (node (lf 11074084997) (lf 15302418532) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 121510330671253) (lf 69826438225983)) (node (lf 14161191059) (lf 1396146124410372118) (lf 140202833862875) (lf 3522871)) (node (lf 121508719730829) (lf 69823216672799) (lf 7047258153) (lf 3375485)) (node (lf 30239724216359) (lf 1695939) (lf 1007699) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 794709) (lf 3162371)) (node (lf 12147990677) (lf 12685107379) (lf 123709890896033) (lf 3162443)) (node (lf 1318945) (lf 175926021685296) (lf 1941739) (lf 92368640737296)) (node (lf 127005875298439) (lf 15906611405) (lf 2056403) (lf 1335403))) (node (node (node (lf 11342585993) (lf 138553766936676) (lf 11342585993) (lf 11342585993)) (lf 11879653521) (lf 68725987057749) (lf 3178773)) (node (lf 12416360585) (lf 8389107765) (lf 13134568226422340206660) (lf 3178845)) (node (lf 1008894837821505680) (lf 11953868503918561476612) (lf 139104127590573) (lf 98966515908636)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 2056315) (lf 15771959336)))) (node (node (node (node (lf 1597575) (lf 125356540198966) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 102157552558725185994768402) (lf 1711436585126035516)) (node (lf 927837191354310790) (lf 101716973625493) (lf 9298167940976811278492) (lf 3309867)) (node (lf 981886983818403986) (lf 1564735) (lf 13208364209916567142438) (lf 3391859)) (node (lf 99517413531813) (lf 15637995657) (lf 17248919785) (lf 10603905054))) (node (node (node (lf 13221601413) (lf 1925315) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 1098995421161226388) (lf 1720444884026638398)) (node (lf 29139004465171) (lf 9076653869361651925158) (lf 140202833862815) (lf 3408193)) (node (lf 1302559) (lf 105015642808479) (lf 1908967) (lf 3506557)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 679987) (lf 1597603))) (node (node (node (lf 891803995215036551) (lf 876630) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040452239) (lf 14967087323) (lf 3252619)) (node (lf 14295670933) (lf 16845889723) (lf 1153045214564941984) (lf 3293515)) (node (lf 2214830097) (lf 175925887369248) (lf 1941613) (lf 13087408144)) (node (lf 1384489) (lf 6375989319) (lf 1728691) (lf 17046683683))) (node (node (node (lf 42333143965709) (lf 139653412798566) (lf 42333143965709) (lf 42333143965709)) (lf 3959857203) (lf 68725718491165) (lf 3522845)) (node (lf 12349341844) (lf 33538661785629) (lf 13134568226422339960868) (lf 3375461)) (node (lf 417827) (lf 15369674949) (lf 69826438291503) (lf 116558702215196)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 8523833435) (lf 12080144436)))) (node (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 981901281160872082) (lf 139104127525053)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 53332690001951) (lf 3424565)) (node (lf 51131384569877) (lf 4228309039) (lf 8781695141208057757862) (lf 3375481)) (node (lf 125905424130181) (lf 114362498449544) (lf 15638077617) (lf 10604077086))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 6376054807) (lf 9445881521099733975230)) (node (lf 46732801122309) (lf 1107989974220161190) (lf 1144036915530023070) (lf 3178821)) (node (lf 105014166282383) (lf 860289795624386718) (lf 15638241449) (lf 3408255)) (node (lf 100617059377319) (lf 7315628109) (lf 2007267) (lf 1335382))) (node (node (node (lf 9731907719) (lf 125359358771296) (lf 9731907719) (lf 9731907719)) (lf 3288719377) (lf 14967070875) (lf 3350935)) (node (lf 30238650327059) (lf 1548349) (lf 1859683) (lf 3490133)) (node (lf 88521357631633) (lf 680003) (lf 13429788191944845393964) (lf 125353990062096)) (node (lf 10920940892388331929636) (lf 14966989007) (lf 16980549813) (lf 11274838056))) (node (node (node (lf 112710479126669) (lf 17047576702) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 123709890977949) (lf 3309861)) (node (lf 1269787) (lf 103916399665309) (lf 9003074085041039229092) (lf 3539301)) (node (lf 1466531) (lf 125908377182341) (lf 16040911055) (lf 126454307012636)) (node (lf 385069) (lf 1712333) (lf 16980599003) (lf 123157382692916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 15101206673) (lf 9372081034554964132026)) (node (lf 87420906365063) (lf 12550824083) (lf 123709890928797) (lf 3424553)) (node (lf 120407194837147) (lf 139100905971869) (lf 1892455) (lf 3178861)) (node (lf 29139809902597) (lf 12027664488512300269574) (lf 140203773452495) (lf 10940039198))) (node (node (node (lf 4630683653) (lf 15033172035) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 51132995510293) (lf 9335178535360133824700)) (node (lf 1543675923) (lf 11437260579116744491030) (lf 69825364418591) (lf 3408183)) (node (lf 88521223348365) (lf 8523341855) (lf 7047274597) (lf 3539321)) (node (lf 8412526037914533249156) (lf 1695949) (lf 1153052362061512880) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 14227955796) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 6510272597) (lf 141304359002337)) (node (lf 117108525670547) (lf 4228358203) (lf 123710025212065) (lf 3227975)) (node (lf 999903581619609754) (lf 4228259873) (lf 909419) (lf 86871082516496)) (node (lf 127004935774343) (lf 14832738501) (lf 2023635) (lf 15435874339))) (node (node (node (lf 9731907717) (lf 139653010145376) (lf 9731907717) (lf 9731907717)) (lf 11879702673) (lf 68725987057755) (lf 3383707)) (node (lf 10256777031044682629126) (lf 68723570860085) (lf 57731139264549) (lf 3490135)) (node (lf 15100813469) (lf 1859779) (lf 16980484269) (lf 10469269532)) (node (lf 101716168335525) (lf 16040845519) (lf 17114783927) (lf 125355600674856)))) (node (node (node (node (lf 1597573) (lf 116560447045686) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 6107603027) (lf 1711436586065690684)) (node (lf 113810124955783) (lf 1387137825643986964) (lf 139103053717709) (lf 3195179)) (node (lf 120407194820755) (lf 1135011022429913244) (lf 13208364209916567371846) (lf 3342703)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 17248936173) (lf 10603749406))) (node (node (node (lf 13221568645) (lf 15435874371) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 1098999269653364932) (lf 1720444884832075870)) (node (lf 14161240211) (lf 1396149973036613654) (lf 123710025195679) (lf 3277117)) (node (lf 8117288054694580748428) (lf 105015911309471) (lf 15638257893) (lf 3391869)) (node (lf 56628003282983) (lf 1794255) (lf 1007667) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 15033172054) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 189122443133012) (lf 3187075)) (node (lf 14295474325) (lf 12685107355) (lf 141302345474209) (lf 3195211)) (node (lf 2214846493) (lf 175926021685280) (lf 1958123) (lf 98965710602256)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 2056371) (lf 1925283))) (node (node (node (lf 1187977) (lf 139653278580836) (lf 1187977) (lf 1187977)) (lf 797232803100295312) (lf 68725987057693) (lf 3211543)) (node (lf 12416458889) (lf 4094009373) (lf 13134568226422340206628) (lf 3211615)) (node (lf 1335331) (lf 14295867589) (lf 9298226494919463764140) (lf 100066027552796)) (node (lf 101716705222821) (lf 15101206735) (lf 8523849851) (lf 138549740404776)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 14698586323) (lf 139105067180221)) (node (lf 114908697043081) (lf 103915996881045) (lf 9298154428528259072156) (lf 3326251)) (node (lf 1286173) (lf 4228341815) (lf 131407277777063) (lf 3424627)) (node (lf 125905692598437) (lf 14027366537) (lf 15906709681) (lf 123155906297886))) (node (node (node (lf 11074183301) (lf 16912449603) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 9003002017000365523092) (lf 141304358985951)) (node (lf 46732801122323) (lf 1107989974287311026) (lf 140202699612319) (lf 3440961)) (node (lf 52229017165847) (lf 140200551833775) (lf 15638257833) (lf 3539325)) (node (lf 56628540203047) (lf 1679437) (lf 1666398938913718322) (lf 14227767331))) (node (node (node (lf 1122313) (lf 1925206) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 14832853203) (lf 3260675)) (node (lf 117108525670533) (lf 12550824091) (lf 9445746397716005126304) (lf 3342667)) (node (lf 6509830173) (lf 1597507) (lf 68726792429645) (lf 116557896908816)) (node (lf 26940786663461) (lf 7449731143) (lf 9224480056518695862450) (lf 17046986878))) (node (node (node (lf 86321394720901) (lf 16912449643) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 105180088500219139439820828) (lf 3522847)) (node (lf 12349243528) (lf 68723570810925) (lf 130307766132933) (lf 3391845)) (node (lf 811043) (lf 14295801989) (lf 13503516619794991923246) (lf 10469687324)) (node (lf 8560118005452542083208) (lf 123709085573265) (lf 8523833403) (lf 13087703092)))) (node (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 1744981) (lf 9445872513900345131228)) (node (lf 7674638256168252850316) (lf 9002839869819446395028) (lf 69825498701855) (lf 3473717)) (node (lf 85835946946058649289785356) (lf 4228309023) (lf 9076843046387410583718) (lf 3408249)) (node (lf 125906229502117) (lf 127556637982856) (lf 1153052362330144976) (lf 15771877406))) (node (node (node (lf 1543577607) (lf 14227783764) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 5839052823) (lf 9445881521099197104318)) (node (lf 10182981046450943836164) (lf 12416639157) (lf 1843297) (lf 3227973)) (node (lf 105014032031887) (lf 1144019321196298414) (lf 15638241449) (lf 3441023)) (node (lf 96218610196615) (lf 14027432133) (lf 2007251) (lf 15033172003))) (node (node (node (lf 11342520455) (lf 126458870415456) (lf 11342520455) (lf 11342520455)) (lf 3288703017) (lf 14698569883) (lf 3416479)) (node (lf 47832446984211) (lf 4094124085) (lf 6913040483) (lf 3359063)) (node (lf 123705863954589) (lf 811075) (lf 16980484325) (lf 15771762704)) (node (lf 10920940888539839889416) (lf 16040730831) (lf 16443547861) (lf 13087604776))) (node (node (node (lf 112710479093893) (lf 139654889193596) (lf 112710479093893) (lf 112710479093893)) (lf 12550840499) (lf 139103053766869) (lf 3211559)) (node (lf 32437673631771) (lf 139100906021045) (lf 8707908163813707907236) (lf 3359079)) (node (lf 1859747) (lf 8412670172895966150788) (lf 16040911023) (lf 15771861020)) (node (lf 385059) (lf 14027432081) (lf 16980598971) (lf 125356405981236))))) (node (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 1712273) (lf 2072701)) (node (lf 113809185431687) (lf 1482805) (lf 139103322218701) (lf 3457321)) (node (lf 120407060603027) (lf 139100905906333) (lf 57731273482279) (lf 3309933)) (node (lf 55528894308389) (lf 15503843527) (lf 140203773452463) (lf 92369580261406))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 12544200348022960848916) (lf 9445872510601273245884)) (node (lf 5570207763) (lf 1396149973036711974) (lf 69825364353055) (lf 3424567)) (node (lf 121508719763613) (lf 69823216705567) (lf 57731273498665) (lf 3187075)) (node (lf 8412526040113556504708) (lf 1679555) (lf 1153051262549885104) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 15772319828) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 712789) (lf 17249067233)) (node (lf 117110136283283) (lf 8254906427) (lf 123710025113761) (lf 3293511)) (node (lf 999903581619609742) (lf 4094042145) (lf 876643) (lf 9663963152)) (node (lf 100617059360903) (lf 15906480325) (lf 2023603) (lf 15436374118))) (node (node (node (lf 11342520453) (lf 126459138850916) (lf 11342520453) (lf 11342520453)) (lf 11879686313) (lf 68725718605909) (lf 3178761)) (node (lf 10805747849) (lf 4094074925) (lf 59930162520101) (lf 3539287)) (node (lf 123705863938193) (lf 1613893) (lf 15906480301) (lf 10940022812)) (node (lf 101716705222823) (lf 14966972559) (lf 16577781943) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 12214517814) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 5704933395) (lf 1711436586065559612)) (node (lf 113811198828687) (lf 1387141674136010772) (lf 121510330736797) (lf 3244331)) (node (lf 981871590655615122) (lf 1135011022429847708) (lf 13208364209916567371814) (lf 3482023)) (node (lf 88255274378863047984037892) (lf 15637995717) (lf 16040960209) (lf 13087522846))) (node (node (node (lf 10000375941) (lf 15436636262) (lf 10000375941) (lf 10000375941)) (lf 12684992653) (lf 990909030104334484) (lf 1720444884832075838)) (node (lf 945853788618653843) (lf 105015777091751) (lf 140202833862863) (lf 3350935)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 15638257893) (lf 3416479)) (node (lf 30239321546759) (lf 1925327) (lf 811091) (lf 1597475))) (node (node (node (lf 13355835527) (lf 15301640278) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 6376104027) (lf 3195139)) (node (lf 12147925125) (lf 12819325107) (lf 1153045214564942032) (lf 3244363)) (node (lf 2214846481) (lf 1441185969645944864) (lf 1925347) (lf 100065222246416)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 1859795) (lf 16912449571))) (node (node (node (lf 1384585) (lf 15772467302) (lf 1384585) (lf 1384585)) (lf 1466419) (lf 68725718556749) (lf 3227927)) (node (lf 101165808386184) (lf 8389107757) (lf 13134550210374361710628) (lf 3318163)) (node (lf 303139) (lf 15369609413) (lf 1957999) (lf 10469531676)) (node (lf 101716168319113) (lf 1712335) (lf 8389615707) (lf 139649252048936)))) (node (node (node (node (lf 1597587) (lf 15772074038) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 14295916691) (lf 141304224653533)) (node (lf 114910844690577) (lf 6936804533563976614036) (lf 1826911) (lf 3375413)) (node (lf 51129505521685) (lf 4228341791) (lf 9076870068535266394310) (lf 3539315)) (node (lf 99517145063557) (lf 15637979273) (lf 17248919761) (lf 125354929586206))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 1098999269653250196) (lf 9445881521099734106334)) (node (lf 29139004465157) (lf 1107986675685277862) (lf 140202699514015) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 140200551833759) (lf 15638257833) (lf 3359103)) (node (lf 56628540137479) (lf 6241755205) (lf 2023669) (lf 14228414548))) (node (node (node (lf 1188959098322862084) (lf 16912449622) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1450033) (lf 14832853147) (lf 3293443)) (node (lf 117110136348821) (lf 16845856923) (lf 1153045214564843680) (lf 3277139)) (node (lf 6509830161) (lf 565315) (lf 68726792429613) (lf 9664380944)) (node (lf 57727649128487) (lf 7449862223) (lf 16980549861) (lf 98967321215016))) (node (node (node (lf 112709673787525) (lf 16913358972) (lf 112709673787525) (lf 112709673787525)) (lf 3959873587) (lf 123709890978005) (lf 3178789)) (node (lf 12349341832) (lf 68723570810909) (lf 130307497435301) (lf 3424613)) (node (lf 1351843) (lf 15369543813) (lf 13503584176538449985582) (lf 123155772080156)) (node (lf 8560118009301034123400) (lf 14027448465) (lf 8255135803) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 6241820755) (lf 9445872513900345131196)) (node (lf 7674638256168252850312) (lf 9002857884217955877012) (lf 69825364451415) (lf 3506485)) (node (lf 85837127663781805736280076) (lf 8523341879) (lf 9076870068535266164902) (lf 3424633)) (node (lf 125906229436549) (lf 127557309087880) (lf 1153052362330144944) (lf 138549069316126))) (node (node (node (lf 4764803079) (lf 123159530176596) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 52232641470535) (lf 9445881518900173848766)) (node (lf 10537312403) (lf 12416639145) (lf 6510338081) (lf 3293509)) (node (lf 122608365592719) (lf 1144019321196298398) (lf 1908905) (lf 3506559)) (node (lf 127005338443943) (lf 14832771277) (lf 2007219) (lf 15033720928))) (node (node (node (lf 1122439) (lf 15033262176) (lf 1122439) (lf 1122439)) (lf 3288702993) (lf 16846119067) (lf 3449251)) (node (lf 30238650327047) (lf 4094124061) (lf 15504023779) (lf 3408215)) (node (lf 10805829777) (lf 1614019) (lf 15906676941) (lf 138548129792016)) (node (lf 10920940892388331929608) (lf 14027448463) (lf 16443547829) (lf 116559507521576))) (node (node (lf 112711552966797) (lf 12148170899) (lf 121510733455517) (lf 3309863)) (node (lf 50029859676187) (lf 139100906021021) (lf 9003056068993060733092) (lf 3408231)) (node (lf 1351717) (lf 1630279) (lf 17114718415) (lf 138548935098396)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 17114816731) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x53443fc31d0699 0x203c22488109103 0x20f4224883e9107 0x112c223884c910b) (w 0xae2442c885110f 0xa82158c2b10b8e 0xad214bc2970b7e 0x17b431842a184f6)) (q (w 0x18c2444c32b0573 0x1cbc37a488b8b56 0xf261e480808deb 0x188e31385b90c45) (w 0x1a8a313c7390db9 0x1cbc39646dd8e72 0x13f42dd8502911b 0x94e129809089fb))) (q (q (w 0x140e2e385d10a31 0x223e2e285cb0c6d 0x224631885ad0551 0x197c330873d0d52) (w 0xeca32fc6e10dca 0x10ba330c4b1095a 0x10c2217c4370b7a 0x176430e84378b96)) (q (w 0x1b8613882a88d53 0x17e430e489381c2 0x1ce439b48958bb2 0x18c444cc72b112f) (w 0x226e2f684a50c1e 0x36444ec3750865 0x22860b080f6913f 0x1c6a451c4dd0a19)))) (q (q (q (w 0x10c2452c7370e72 0x1cbc35948a781a6 0x22ae39486cc9153 0x16d2456c5f90c41) (w 0x842388c6650e22 0x1c8434d48af8672 0x22c636e86968d37 0x22ce2f283370569)) (q (w 0x13e236cc72f0db1 0x22a434c48b58a7a 0x10b245cc349116f 0x17e430f48bb86da) (w 0x22fe2f088a6917b 0x64c0cc88690421 0xc7c31848c182ee 0x231639c86b09187))) (q (q (w 0x216a463c6451159 0x100c1cf48c98a4a 0x233636e86b09197 0xd2435a869b051d) (w 0x1dac0698772919f 0x234e2e3829a91a3 0x10ba336c66d01c9 0x1a8c15348d586da)) (q (w 0x236620184d891af 0x1f5a46dc2710519 0x188a46ec7df01a6 0x34c42548df8aba) (w 0x1bbc36948e1900e 0x238e0ff83a30d26 0x1a560ff865b0d29 0x239634c872f0e39))))) (q (q (q (q (w 0x7d2473c5e50569 0x70415848e980a2 0x23b62d884ee91d7 0x23be18285db0c41) (w 0x23c63f082c10ff1 0x19ba479c15901e1 0x3343fb466f8e32 0x10c2468c8d10196)) (q (w 0x1e1a47ac4910bb2 0xafc3f848f782b2 0xaf43ec48f98fae 0xe7a47cc8f90582) (w 0x84247dc39d077a 0x1cbc34c48fd8442 0x24062b1862291ff 0x240e36d86f10d3d))) (q (q (w 0x842482c3050535 0x231439b432f865e 0x1b6a462c3510e6f 0x5643ca46db8de2) (w 0x5e40fa490782ca 0x154c311490982ee 0x2436390871e9217 0x24462f4890f8d6a)) (q (w 0x120c269491386a2 0x594078491582c2 0x1bf639c86fc922f 0x100c48cc55d0b39) (w 0x174c15b491b8c92 0x17ec230491d8b8a 0x233e17488ce923f 0x135a349c69303fd)))) (q (q (q (w 0x7da490c1610966 0x1672491c537038a 0xf141d94925878e 0x135c26c83e108a6) (w 0x24a62df861c924f 0x24ae20c810708c1 0x24b62b282670b4d 0x1e3e3c2878f0031)) (q (w 0x241613d85db1209 0x1cc2497c8cd0699 0x1c8439849318d36 0x24d6498860e9267) (w 0x3c249bc48f11a9 0x118c307493980da 0x116431a86049277 0x183222cc20b0412))) (q (q (w 0x233415246059132 0x1caa152c31d1102 0x130430746358dba 0x1ce4358872b069a) (w 0x17b418f82a70d46 0x183c31a82a68983 0xa9a31ac5ed063e 0x1ac41a646a3863e)) (q (w 0xc7c49782a68e73 0x22a6454872c927b 0xbac260493f869a 0x110c33186e68983) (w 0xdcc27f49418d56 0x251630185d49287 0x1c224a3c9350511 0x15d44a4c3a31156)))))) (q (q (q (q (q (w 0x54419283509297 0x253e2fc8636929b 0x1a9e39e87210d4d 0x19424a8c631054e) (w 0x1434789538e32 0x255e181821092ab 0x255a342c7210d09 0x254c367495785fa)) (q (w 0xa224a9c3a3000a 0x199446b495984e2 0x235e2b484f88ccb 0xa9a4adc5b1054d) (w 0xc1c108495d84e2 0x61c27742ff85fe 0x50c168833c92bf 0x196c32c4961828e))) (q (q (w 0x196e13f80ae8cb3 0xa6c19682290421 0x258e13d82a1053a 0x1b924b2c2810ba9) (w 0x17b430546e58de2 0x259e18f895c8de3 0xa2a4b4c72b0c1d 0x24fc307496b85d6)) (q (w 0x25be45b834c92db 0x159c1d949718516 0xd842d2859f07b2 0x1694113859c92e7) (w 0x25de2ce856d12eb 0x25e612081e70399 0x18324bdc6010421 0x1944002497d9152)))) (q (q (q (w 0x1a5438646518ca6 0x182e1dc860a8ca7 0x1a224bfc27b0531 0x198c35546898cc6) (w 0x198e33186a08d57 0x7fa350c95503fd 0x16a4275468f8d1e 0x1b3e36783a292ab)) (q (w 0xc0618082fb0421 0x17fc25a810508c1 0x260e37a86829303 0x13ea4c2c2290535) (w 0x16b431849878ad6 0x124c5c6a31313 0x1a1a325c64d0c96 0x15444bd464d8e1e))) (q (q (w 0x17fc25a86408d0f 0x263618e82ac92f7 0x25e24c7c5f90c71 0xc64329497982f2) (w 0x18b4318823f0aea 0xdee1bd84fe8ca7 0x26462f6831f12d9 0x19024c9c2eb0c19)) (q (w 0x24bc4ae4995866e 0x265e2d6860e925f 0x1a6439689998516 0xc4c4b8465d8cba) (w 0x2ba396c26f0d33 0xa0c062899b8202 0xcc4320499d882e 0x26862d6828a933f))))) (q (q (q (q (w 0x1a7e399869f1331 0x10c2399c06b013d 0x56407949a38922 0x269e0a580f2934b) (w 0xa224d4c31d12b9 0xc94318496f92de 0xb5c16a85d49357 0x116622c85d4935b)) (q (w 0x1bb61d188ab0dd9 0x267a455c2cd0615 0x92c04846018c02 0x26be03780f8933f) (w 0x1cca4d8c229061d 0x814188473384d6 0x17b4461430d861a 0xa2a4d9c4990623))) (q (q (w 0x233415648b19162 0xd9c21749b586a2 0x76a4dcc4eb136f 0x12944d549bb8d12) (w 0x26f62d884ec9357 0x88414c49bf851a 0x89e113861f0b9a 0x3f607e80ff11c5)) (q (w 0x84207fc7210e79 0x24cc37b49c18b0e 0x14542d349c38c1a 0x12cc31d45158b46) (w 0x271e1158130938b 0x27262b8857311c5 0x14624e5c0390345 0x12407b49cd89be)))) (q (q (q (w 0x3e4015829c939f 0x129444449d1819e 0x274e1fc84d89113 0x1c8437b49d5890e) (w 0x3fe07f87008def 0x1fd440186610f11 0x1c0e38787028cc3 0x1e7a4ebc3f309ad)) (q (w 0x276642b887d094a 0x1be2481c903084d 0xa407946f98e1e 0x118c217402981ee) (w 0xa6c16489b08e1f 0x24cc38f49b1853a 0xb62499c60f0e3f 0x157430f49db8206))) (q (q (w 0x23f612188fc93bb 0x10ca4efc04b0a39 0x172431c49e181a6 0x16ec2e8829893c7) (w 0x16ec2e8829c93cb 0x196632c800493cf 0xada4f4c5e30a31 0xb241a049eb8396)) (q (w 0x27b6192889a8683 0xc3a197c335065d 0x11c430943358412 0x177c0cf829c93df) (w 0xa8412482b693e3 0x137428749f384f6 0x27de2f382a093eb 0xd0615089f30681))))))) (q (q (q (q (q (q (w 0xa724fcc38b073d 0x1b942214985930a 0x1ae435b46e58e7e 0x1cfe19782a08d6f) (w 0xd024fdc4dd0a21 0x9ec14d89f312c6 0x1cfe2f2873e8683 0x68a4b1c5ed0c1d)) (q (w 0x27f614e843306e6 0x27fe2018533073d 0x10c2380c7210e01 0xdbc27c4a018906) (w 0x1ae433a4a038abe 0x181630282b88ceb 0x27fa502c5ed0c5d 0x17b44d54a078716))) (q (q (w 0x2064178876c9413 0x18ec2c086869417 0x272c14e4a0d8c7e 0x1aa42e985650aba) (w 0x34c24188a7085e 0x282419288c4914f 0x272e13d88b2918b 0x15e430088af1419)) (q (w 0x38440c48af8bc6 0x17242804a0f8f3e 0x170431f4a118c3a 0x129415c463d8c7a) (w 0xc411581a28c7f 0x94e1f482529427 0x267a1e4c0330791 0x5dc509404d809a)))) (q (q (q (w 0x16262a68588933f 0x13821c6c3610719 0xd8c20d44e186ca 0xdf61af837c8837) (w 0x7420e6c1790399 0x5e40e741d182f2 0x15b62a5856c839f 0x6820d1c1770345)) (q (w 0x5dc0d241a182ee 0x69e0bb81a6834b 0x23f24e5c2bd1395 0x150c2ad48fd82ee) (w 0x15662a185588ab7 0x104a0dcc1710371 0xd641c2441386b6 0x15de2a28576870b))) (q (q (w 0x15d21b5c35706d5 0x5bc0c745758a8a 0x6460b78190831f 0x250a491c0611245) (w 0x175c4c349438bba 0xdee2ee837a930f 0x26324f0c5e113c1 0x175c508498d81c2)) (q (w 0x89e18182269423 0x25ca493c35f124d 0x15144e44973840e 0x195e32b80049393) (w 0x12327c64f0009 0x1a2c0ff40058caa 0x1a2e34681fe8cab 0xe8a0ffc69103fd))))) (q (q (q (q (w 0x1b341d1468d8d96 0x1b2e36883a28d23 0xe8a366c6d30745 0x1b5c20943a38daa) (w 0x1b4638985b48827 0x16d2369c7150b69 0x1cbc36845b58e2e 0x1b4e39086d28da3)) (q (w 0x1952339c6b90ce5 0x1c9c34646558e4e 0x193e394864e8d1b 0x1a42345c7290d15) (w 0x1c6433c46918e52 0x1ae638c86bc8cf3 0x1235ec7190d89 0x1c2c0ff40058e16))) (q (q (w 0x1b1638586ca83ff 0x1b1a35fc6ef0d7d 0x1bbc32b46c78dde 0x1b2e37786cc8caf) (w 0x62334c6af0cd1 0xeac00c46af9066 0xd8e1b180188757 0x621afc35f0031)) (q (w 0xd5400c46cd8f5e 0xd861b0801886ab 0x621b2c3650031 0xec400c43a7874e) (w 0x1b563ee80188763 0x6236bc82b0031 0x20dc00c46ef903e 0x1c4e41d80188e17)))) (q (q (q (w 0x6238ac8230031 0x20bc00c47179016 0x1c8641380188e33 0x62393c7f50031) (w 0x1dc400c47298ea6 0x5e00b83b28033 0xeca397c7b30765 0x4c1d9400d801a)) (q (w 0xece3e6872e8027 0x1382357c7cd0d5d 0x5b436644e182fa 0xd563d883548d9b) (w 0x1b521b2c17d06c9 0x1f0c36b46d58f4a 0x1bbe3db86ee8daf 0x1c4a385c7d10e15))) (q (q (w 0x1eec38a47138faa 0x1c5e3d687168e2b 0x1c8238cc7c70e31 0x1ea439347218f7e) (w 0x1ca63a487288e4f 0x89a00cc7670031 0x61c4df42278bb6 0x4c00683628e5f)) (q (w 0x105c447857f0e93 0x184c2a985008ea7 0x10bc21984630b9e 0x24441a947718bba) (w 0x1ece46683488f5f 0x13ca3eec31d1126 0x23b414444f3830e 0x12bc3a447f5830e)))))) (q (q (q (q (q (w 0x10542a585630ea6 0x120c21886a9082e 0xc9448947498bb2 0x202e02f8a068ea7) (w 0x207e20b837506c5 0x17642418431085e 0xba4175877e9047 0x9d413986a0904f)) (q (w 0xa3c14581851057 0x14e41b983a0905f 0x68a41bc4031067 0x20ee14e89850056) (w 0x1fd647f86f50fe9 0x14e420183770741 0xc7407082a891db 0x26fe03788369227))) (q (q (w 0x70c509c5e70a39 0x1d0435582a8942b 0x384138832b1112 0x157c1ff859c942f) (w 0x12ac25780129433 0x287611886209437 0x248c0fa8221034d 0x224a491c1c50a6e)) (q (w 0x23941454a1f8656 0x239a472c2710bd2 0x243c1a64a21865e 0x289617487ae9447) (w 0xc94511ca230bd1 0x30c06886d4944f 0x100c29f839e9453 0x8641dc88e29457)))) (q (q (q (w 0x28b627684ef0a86 0x28be192831d1035 0x1daa518c9111101 0xd8a519c2eb05e2) (w 0x133a48ec91d0382 0xd7a51ac4af07e6 0x28de21788bf082e 0x224a3eec2e90fb9)) (q (w 0x22c618e82711162 0x146251cc2e91101 0x13b251dc5790386 0x10d234ec69d0df2) (w 0x15bc3174a3d86ce 0x1aee35d836a947f 0x254e207840d12a5 0x1a82520c17f09dd))) (q (q (w 0x18ea0d6c1ad0366 0x6c44fa4a438bf2 0x291e1e2837c948b 0x76a524c27d13b5) (w 0xaa2525c17102de 0x19343914a4d84f2 0x293e0bf829e8c9b 0x1ab2528c5fd0c41)) (q (w 0x14420ffc2f903fe 0x1ab626e82f98362 0x294e06380d906a9 0x124452ac0d70861) (w 0x123445d4a578bb6 0x6be0d782aa94b3 0x21ec00680130e25 0xc9e193863094b7))))) (q (q (q (q (w 0x224209bc675026d 0x183443a4675912e 0x10c2448c5430a92 0x178444f4a5d8162) (w 0x8dc11c862e913f 0x1a34382855a94bf 0x8642ad4a618a86 0xdac32c86c094c7)) (q (w 0x290a360c357004a 0x151c2764a65866e 0x29a62d8851094cf 0x29ae0b8816f03b9) (w 0x27d2536c0430a21 0x1c8a537c239046a 0x10453646f98df2 0x29c62bc85a494db))) (q (q (w 0x18b2539c4dd09d5 0x18c253ac5490a8a 0x13aa53bc3190bea 0x15e431e4a798b62) (w 0x29f62f0884894f7 0x29b253fc4070b41 0x150c5334a8189ba 0x2a0e18c834c94cf)) (q (w 0xd7a4aac9550c19 0x8c0ee4a858072 0x5c00986d6950f 0x15e43204a89801a) (w 0x29f62ed8a7c9517 0xaea326c64d03c1 0x5dc5424a8d8396 0x2a3e2488762950b)))) (q (q (q (w 0x2a4621983c50925 0x1c8a549c57f129d 0x159445e47238e06 0x2a5e2ed8303152b) (w 0x176c456c6431159 0x2a6e0d482ba9533 0x2a7636587070ab1 0x1b3a54fc70d0ae9)) (q (w 0x15e428c46bd8d7a 0xb845414aa18a66 0x96412e86929507 0x15f40e485189547) (w 0x2a9e3218a96954b 0x5c00680130e29 0x17243204aa990aa 0x31c4c289fc9557))) (q (q (w 0x27f644f85e104fe 0x190c54b832f0c75 0x1adc1a64a978bf2 0x2abe53b88e2955b) (w 0x19d2558c6b50699 0x260c0ee46758dba 0x260e26e81b109de 0x1442559c8970c61)) (q (w 0x13742938a4507aa 0x1bfc2884ab58362 0x24fe49f8962956f 0x145a55cc5fd0c3d) (w 0x25b255dc6370b92 0xd324b6c46d05e2 0x1994340497d92fa 0x21ec00b8a5a8ccb)))))))) (q (q (q (q (q (q (q (w 0x262e44b898a94b7 0x2af60bd81770531 0x2afe35886dd0551 0xe7a560c0c706c1) (w 0xc7c33a4ac380b6 0x145c12681cc8ceb 0x101c1cf424d8a3a 0x153c2704ac580b6)) (q (w 0xe7c016839889c3 0x2b261be8398958f 0x18b2565c0c70865 0x88404c4acd8bda) (w 0x2b462bf8976959f 0x2252569c07b0261 0xa7a56ac563091a 0x17142184ad78ba6))) (q (q (w 0x116022838495b3 0x2b6e18d81b5054d 0x145a56ec1b70555 0x28ea56fc5790a66) (w 0xdcc0d14a3b8a6a 0x27c013808295c3 0x12c44eb4ae3813a 0x50c127809095cb)) (q (w 0x93e1d684ad028a 0xd0a573c6d10e75 0x20a19fc33f0412 0x89401783cd0252) (w 0xe32017c09b013e 0x33c07c434387c2 0x17944c74ae980d2 0x2bb6324861c95d7)))) (q (q (q (w 0x1872577c483085d 0x179c4f54af18aba 0x2bce166811293d7 0x277a49dc2db1275) (w 0x157c2d349df8092 0xadc02480f495eb 0x2be62a984ea95ef 0x3da57dc05f06c5)) (q (w 0x2b8257ec05902be 0x26140d14ae186ea 0x2c062f0829a95ff 0x2c0e2b0819d09f5) (w 0x10ba582c4df09f5 0xdcc2164b0795c2 0x2c2e583829c9613 0x169a586c4830c45))) (q (q (w 0x3fc3174b0f8806 0x2c4620184d681ff 0x2c4e0b88173054d 0x2a1258ac3750859) (w 0x2c5e14b829b04fe 0x1b9258cc0a906a9 0xd640708a09094a 0x160431e46e586b6)) (q (w 0x2c660688b189637 0x10ba58ec403099d 0x2c8606a8b1f86ea 0x1764591c44b1039) (w 0x2c642184b25906a 0x115c22e8b23164f 0x1be42754b23964a 0x116c3248b1c964b))))) (q (q (q (q (w 0x2c942f44b2988ae 0x2cae20284d0964b 0x20d45918b291049 0x115c22e8b269647) (w 0x2cb603488ec964f 0x17b418f87110e71 0x133c0a586471072 0x9c41ae835b09a2)) (q (w 0x2cbe201873985d6 0x2c8c404845708b6 0x2cc622388209647 0x1fcc2f08b33903a) (w 0x100c2684b239646 0x2c8c5938b32966b 0x2c9e223881c9647 0x209459bc4491041))) (q (q (w 0x145a591cb231673 0x178c2c28b3b870e 0x2cfe29584ee967b 0x5fc0cf87db1052) (w 0xb5414d829f0582 0xd741ab83550226 0xb040cc829685ab 0x178c2bc86369683)) (q (w 0x4de09b86e69687 0x9c4175871112d1 0x43a373c35d06b6 0x13424b4c16502c2) (w 0x4dc2214b4587da 0x207209bc35b06b2 0x20d25a3c44711aa 0x22fc41187f3165e)))) (q (q (q (w 0x4dc24b8447103a 0x2a4056831d01c2 0x52c0b089690f1a 0x4de41080fb0f62) (w 0x2cbe217802d01e1 0x3c4079806f0585 0x1ec41ba8a371693 0x2ce409b8b19085e)) (q (w 0x208459388091646 0x15fc257863c826f 0x44400b82d11697 0x341aa4b4d821e) (w 0x2d461f98b4f802e 0x2d325a9c831077e 0x2cc440e8481090a 0x2d3641886471242))) (q (q (w 0x258404e82010105 0x2d5600480170116 0x125c5aa8af305a9 0x1bdc1a582b904ae) (w 0x1d442f086b7112e 0x1cd439587310f1a 0x52c0a681530fe6 0xbc449f86e70c1e)) (q (w 0x121441a876f0bda 0x118c41884830902 0x2d4c5a68839063e 0x20245918b39026e) (w 0x1b9e481828a85ab 0xd6c13880b905d2 0xb5459946f786ae 0x240e1b9843285ab)))))) (q (q (q (q (q (w 0x207406786f70fe5 0x48458c83550ede 0x4dc23182d50152 0xf7c0a341219012) (w 0xb5605c828a826f 0x2cfa37bc6f909dd 0x1be61ae8357030e 0x1b44579c71d0bd1)) (q (w 0x8b40d04b198bda 0x250c27c80691647 0x137c2ee8373106e 0x14a4295882d1052) (w 0x1dc259fc7db0a46 0x1bc07a477186e6 0xd741ac82f8969b 0x2d461ff8b5096a7))) (q (q (w 0x18f25aac4b30c79 0x18925abc57f096e 0x2b225acc5d90922 0x191c4e24ac9958e) (w 0x1bde37b85e8938b 0x28025adc4df1285 0x124458f4b5d8bb2 0x18c0784b1f81a2)) (q (w 0x26ee4dd86fa96bf 0x324098802701e1 0x2b960b08ae4804f 0x24e25b0c6630df5) (w 0x1a5c1454b6382be 0x2e43734b658e22 0x10ca373c35706b6 0x10c25b3c431078a)))) (q (q (q (w 0x9ac0504a919522 0x2afe55f834c96d3 0xe825b5c26106a1 0x20c45a84b6d87f6) (w 0x3844a0889296a3 0x12cc3c68821063a 0x224e24b835b06b2 0x20e42f68ae70621)) (q (w 0xd741ad84971126 0xddc27f4ae784e2 0x10ba5b8c19f16df 0x17c07b4b738902) (w 0x2dde2ae84fa96eb 0x9c45bcc31f0551 0x2df61ff801296f7 0x2dfe0078969028d))) (q (q (w 0x26325c0c37309f1 0x9c41454b838362 0x2e1e058828a970b 0x10bc2e986190535) (w 0xa2a5c4c0d313c2 0x17744814b8b85d2 0x29662ec8a589207 0x117e2fe845f0225)) (q (w 0x268e2ec80cd1345 0x2e3622e84570861 0x44c184845d117d 0x188430e82cd0462) (w 0x117e2ec848308be 0x117a5c7c38b0739 0x2094090800f0c92 0x175c578445f966e))))) (q (q (q (q (w 0x117e22f8b2695e3 0x3345c8c05f01e1 0x4840b28447103a 0x117e59b882508be) (w 0x14325c9c5cb0c41 0x23925cac5e90e46 0x117c4104b9785d2 0x1e340b08b3488bf)) (q (w 0x115c22d88350dca 0x116c32384d28dcb 0x23344894b9988ae 0x5943c6876f1102) (w 0xbac5cc8b9b82c2 0x207445f87f304e2 0x20d43728839088e 0x1b96410845708ba))) (q (q (w 0x1fcc07880d3164d 0x4a573c05f15ce 0x2dfc027808d11f6 0x28cc47282d10a46) (w 0x3343f9810f0226 0x2c4223881d01a6 0x2084573805f1062 0x17c078800f12d2)) (q (w 0x1b94007883512d2 0x48459b882508be 0xdcc217408d9012 0x2074089c0d3021f) (w 0x4c5a841219662 0x117e38d85e885a3 0x25a65a986e58dfa 0x14cc29f882d0fb6)))) (q (q (q (w 0x90c4f1851895cf 0x25d42d2826d0482 0x20e432385e30af2 0x1e343a882610ea6) (w 0x1f6c0a5816102d2 0x1c6c44b831093c7 0x191c2f488351072 0x134426c84970c92)) (q (w 0x1f6c4b4882d13c6 0x207440f88be92d3 0x1ec44058821088e 0x2d4606980f4903f) (w 0x25a4160806f1666 0x25a6201880915ce 0x1f6c037881f0741 0x148c292852b105a))) (q (q (w 0x484414840312d2 0x207e20b84308243 0x2ae24b4c013169d 0x20c41684ab98aba) (w 0x2b9e1df82d187e6 0x20843c680e10885 0x125c1ad83590962 0x25a64188968969f)) (q (w 0x2b9c4b48b4f09ad 0x2dfe2298b10969f 0x154c41685330b39 0x1bd438184eb16a6) (w 0x25a436f86e307ca 0x14ac1ae8357169e 0x1b7e5bf8ae709ae 0x278a371c2430b45))))))) (q (q (q (q (q (q (w 0x1b945a9882d0a66 0x20a43ed852b0996 0x1dbc2428b328e07 0x17b4446860f05e2) (w 0x17a441a88390e3a 0x1c0c36f86490c8e 0x20a43ed852b08c6 0x1b7c2408b328dbf)) (q (w 0x291a36fc1211012 0x1bc16083a115d2 0x34c16080f88e07 0x100c29f870300de) (w 0x278e0378a2a8e07 0x15fc17889911071 0x20d44bb89690ede 0x120c23b84850902))) (q (q (w 0x2cc440e84631062 0x1334265814b0a7e 0x202409086df0e06 0x105c03483628243) (w 0xe640258a531206 0x100c3d8883706e6 0x4860908b330a72 0x2c9c36fc4171205)) (q (w 0x291e25884d08e07 0xd2a4eec5d713b9 0x17fc2304a53863e 0x14fc3ed4ae78956) (w 0x2c9e1c3839895d3 0x14a441489bf0fb5 0x26fe1c3882d0a4a 0x20a4295806f0fb5)))) (q (q (q (w 0x26fc1cc839f06e6 0x148c240847712d2 0xd741ad8b18937f 0x2484518878c9633) (w 0x26fc58c88390c8e 0x121441a876f05ee 0x1b9a4dfc2710906 0x26fc59946e785ee)) (q (w 0xefc23c82d0937f 0xfb423d89689633 0xefc23186e70ede 0xb42373cb19106a) (w 0xefc373881d08ee 0xe7a168c271137e 0x2e6c41046e780de 0x9c40b2876f05d2))) (q (q (w 0xb441f684d10fe6 0x250450f49bf8fe6 0x20e4410894181c2 0x125c25884af0f1a) (w 0x1fcc1ad8359137e 0xd6c1ac8940937f 0xe842918b969283 0x30c3b7835500be)) (q (w 0xdb405880d1019a 0x12b44b48b4707f2 0x4844df87f305a2 0x224c41c4b199012) (w 0x1fcc58c878d1282 0x208424b88090242 0x10b42e5861c9127 0x25062ec83bd0782))))) (q (q (q (q (w 0x2c664b48415123d 0xa2c17b80cd0edd 0x10c438880b10d2e 0x105423085b90bd6) (w 0x1ce25a7c35d06b6 0x224c5a7896907fe 0x1fcc13882d1137e 0x1ce604688090242)) (q (w 0x13443b782e91735 0x9c45a383f9019a 0x20d458c882105a2 0x2344df88930e72) (w 0x202409087f305a2 0x17c1c6408d9666 0xb460b084ba8243 0x10c41fcc0c306a9))) (q (q (w 0x1ce623b8415162a 0xa22309c2eb0c25 0x3441fc480985d6 0x20ee037883a87f3) (w 0xe62449c3ef0b49 0x160c2cf49bf86e6 0x2c661c3839e962b 0x2ce25a7c1550699)) (q (w 0x14942f4408d811a 0x2dfe18982ba96a7 0x13e25cbc14f0ea5 0x2c8c27c4b998b9e) (w 0x2c8e2de85cf09fe 0x1a402f870306a9 0xe82075c82101d6 0x55451247038806)))) (q (q (q (w 0x144424181d5104a 0x184441688350a52 0x13f427f855309be 0xa2c14785ad02fe) (w 0x1c6c331888d0dfa 0xd741ac87250e3a 0x184617484630bba 0x11244128b3f0bd1)) (q (w 0x10b4058876f0c22 0x20742ee8433019a 0x1fcc15f87db088e 0x1846410808d057a) (w 0x112441283ed0741 0x10bc1e589691737 0x105459184f901a2 0x20742ee86110b9e))) (q (q (w 0xaf415f80eb088e 0x7d2075c821011a 0x247459146118386 0x10bc089841701a2) (w 0x3ac04687b11612 0x1b7c1d54b9d8bba 0x25a403480e700be 0x132c23b84810742)) (q (w 0xeaa5cec7b1173a 0x1a402f80f30186 0x2e7407587b11736 0x2ce44108447103a) (w 0x1b7e06186de9737 0x25a40688481168d 0x1b7c5ba873906aa 0x20742ee8b9d1736)))))) (q (q (q (q (q (w 0x3ac4108b39088e 0xd560b280f281d7 0x237a075c53901d5 0x190c30e47398c92) (w 0x25a62eb85f90aba 0x1f6a5a3c6f515e5 0x1494295882d0386 0x1bc4504b9b811a)) (q (w 0x100c03783a0973b 0x3ac414852b0fb6 0x7825cfcb37104a 0x61c37d868904c2) (w 0x1b43ed87510df2 0x3ac414805500de 0x2cdc41287031743 0x9845744ba3973e))) (q (q (w 0x5943a8876f144a 0x2e8407b814b02d2 0x2e8c2918b37104a 0x14ac3fa8af295d3) (w 0x2ba415f87db05d6 0x3ac414808d06ae 0x2e7e2918b9e95d3 0x1dbc5d1c2e9144d)) (q (w 0x2cdc412814b02ca 0x2e865cf8ba0974b 0x2e9e24185d90859 0x20e424186451129) (w 0x1e342238ba5103a 0x154c15f80f71142 0x1bd437c84eb0fb6 0xd5c5d085e90e3a)))) (q (q (q (w 0x2cdc412808d06ba 0x2ba441a80eb1052 0xada574c821173e 0x178414e4b378386) (w 0x5fc37b4ba181a6 0x2e7c598881d1742 0x2ba43f9827b057a 0xd741ab80eb1052)) (q (w 0x226c41a40eb811a 0x22fc500882108c6 0xd043c685c5064a 0x3cc39f81611072) (w 0x17844c2829b05b6 0x9ec41887b101a6 0xdc07a4835811a 0x20d45994ae9805a))) (q (q (w 0xadc39682b0906b 0x20b43fa8ab68e5b 0x7040e58b9b0fb6 0xd741ab83590352) (w 0x14945134357811a 0x17942f38839105a 0xba41ab872d011a 0x594058878d0ede)) (q (w 0x2dd407a88a10296 0x2341b9882900be 0x984512435781d6 0x1f6c59f876f0e5b) (w 0x1bc0a581650ea2 0xfe407a80f300da 0x2084223881d06ae 0x1be21abc8350fe6))))) (q (q (q (q (w 0x17a4414871d0dea 0x2084223881d06e6 0x1fcc15f87db01d6 0x3ae0468357057a) (w 0xaf40758b3f1665 0x2ce40468357057e 0x664060829c81d7 0x1bc07b43578bbe)) (q (w 0x1be641d80f487f3 0x6823a8c4af1525 0x41c057476f8456 0x265240ec4190f1b) (w 0xbac1a648298bca 0x20d6032839a905b 0xe6456383c706f9 0xe941f98ad09077))) (q (q (w 0x5c37749958c8e 0x2a4e4238013001a 0x1bba524c3311491 0x1bba55bc0c1019e) (w 0x1a82064c0bf0192 0x2b6c1558315014a 0x9f414c4ad1854e 0x98c0fb42998332)) (q (w 0x179c1594b31837e 0xe841f181209667 0x10ac1be41218732 0x178c28b4037806e) (w 0xeec22783a29673 0x25962f38964967f 0x2e6e2bc85e30a3d 0x7d25cfc0390341)))) (q (q (q (w 0xa545d2c1f90482 0x5443a24ba992ae 0x2ec32c4bab82ae 0x31c32d4bad816a) (w 0xfb45be4baf882e 0x2bae1978aea96fb 0x187411882c90421 0x20ac1454bb18c42)) (q (w 0x22ee24088ba9057 0x19e407181af031d 0x19e6349868f0cae 0x20225d9c15f01dd) (w 0x1be2404c16f02e6 0x34c15e827b0bc2 0x2ed63dc84470f6a 0x27c407a805f0d99))) (q (q (w 0x1ed40698bb50dbe 0xaf413d87b9088e 0xbc40a68a2293e3 0x2ede22487b8976b) (w 0x1c8e2f487230a1d 0x34c5dcc4470f69 0x30406786cc9777 0x2efe0a6834c977b)) (q (w 0x27325e0c4030b41 0x1b7c36649cd8392 0x2ede5db87bc9787 0x2f162048169013d) (w 0x286c00b800d0d99 0x2f262b188bc978f 0x2ee222fc6dd08bd 0x1ee42ed816d114e))))))))) (q (q (q (q (q (q (q (q (w 0x3844508782914f 0x2ee422f82aa9773 0x5cc0b888a700de 0x229e4f887ab0f72) (w 0x2ef40794bcb8a46 0x2ee43c1805d02c2 0x2ee64f887ab01c2 0xe844ab8bbd162d)) (q (w 0x100c0378b311016 0x1f240b685250f8a 0x2cc64538bcb0bb6 0x279c4f2806f1751) (w 0x1f240b6855d09f6 0x2cc43e081990bb6 0x255c58b49e79796 0x16745de84f90afa))) (q (q (w 0x100c26f880b0aba 0x14a429587c50f82 0x2f2c45389e70f46 0x19242ed87c902da) (w 0x24562598914914f 0x111c3e987830f6a 0x1a0436e86a3131a 0x1b324f3c17302e2)) (q (w 0x2cc60068013002e 0x13641f383cd08a6 0x10245e280a109ae 0x95c130874702d2) (w 0x279c5358a4b00aa 0x8424f3c6490f92 0xa440ce857d1572 0x137c2ae84fb0b3a)))) (q (q (q (w 0x14ac3e287c10806 0x19244f385230a52 0x1ee445382c10f46 0x27c43d587c902da) (w 0x178c4c748a78bb6 0x19a402b49e78af2 0x292c2bb82610e1a 0x143c288838103ba)) (q (w 0xc00081710a52 0x1a240fe817502de 0x638d86fd0e4a 0x1a8a001c8a7176d) (w 0x104a0bac17302e2 0xbc415241fd8d8a 0x5840b287830eca 0x5c41608bb9135e))) (q (q (w 0x1eac00187cf02e6 0x11243de8bbb13e2 0x202c5968bc28007 0x14ac152c7c50f82) (w 0x111c3da85e90a52 0xc3d184490f7a 0x191c53d87c48827 0xc4c3c180010966)) (q (w 0x5d4589898d0fa6 0x1e8c20987250d56 0x27c43d581710006 0x63dc84490f7a) (w 0x2022001c41713f9 0x5d600087a711fe 0x1472209c57f1125 0x28aa334c1c50716))))) (q (q (q (q (w 0x2a406886cd009e 0x1bc0a2814701e2 0x11243de81610966 0x1e9c4b387d30586) (w 0x2c4c18987b50002 0x1eac15580e10f06 0x5cc0b881750d4a 0x14ac15287bc8153)) (q (w 0x1e8c2f484490a52 0x1c743da80a9057e 0x11243de40a982ea 0x15840d08b2d054b) (w 0x17741b9894309f2 0x14ac3e287c109be 0x148c00087a30a52 0x1b3406180f48d8b))) (q (q (w 0xdd429287c51246 0x100c41b83a10f82 0x148c00086c500de 0x11243de80a90f6a) (w 0x111c0ba871d0bd2 0x5d614082b28153 0x26da362c2db1215 0x24543de46cd8162)) (q (w 0x1f3c4b387d30892 0x1e9c22387b50152 0xaac07087830002 0x2cc23d1c17302e2) (w 0x134c4a084b1095a 0x1f063e4848309b2 0xa923e2c06f01e1 0x1e8c4b387d30c8a)))) (q (q (q (w 0x1e9c05487cf02e2 0x19243de41718002 0x1e8e05487cf0892 0x17642418b931401) (w 0xb6c3d182a51013 0x23fc46d82890162 0x5bc0b981710d4a 0x2a43e784470f6a)) (q (w 0x13620b8c0010f4e 0xba43b247a387b6 0x1e9c16d8809019a 0xc941a647658002) (w 0x12ac3e48bc69127 0x2bac52183e50ac6 0x231c44a8231065e 0x17643e4816d0bca))) (q (q (w 0x5843e0416d8906 0x136420287468f83 0x1e0c449814b029e 0x1acc0b687d30f82) (w 0x120c3b2828911fe 0x5bc0b984490f7a 0x111c3da80a90f9e 0x5c43d580010f4e)) (q (w 0x2a432487ce8003 0x2732000c2a50002 0x43dc40a98bce 0x5b60b288d88003) (w 0xffc2d3416f8916 0x102426b41718ac6 0x5943e2417382d2 0xde1e28036854b)))))) (q (q (q (q (q (w 0x2ada1e2c64313cd 0x191c51a474781a6 0x1e0e29289fa8ecb 0x28ea3d3c5251501) (w 0x177458447ab8bc6 0x1ee62eb8ab88f6b 0xa623dec543167d 0xb041ab42998bbe)) (q (w 0x1f060a687dc86af 0x2652001c0150005 0x191c3a447c9875e 0x1f3e00389228e93) (w 0x2a5a3e9c0d3146d 0x5544b647dd8bca 0x242e2f08b88914f 0x2a2a48ac5271305))) (q (q (w 0x261458549238bc6 0x146c2e1851e9283 0xd5e13f83568a37 0x1f3a28fc5271489) (w 0x17844a0406180c2 0x14a429588668f9f 0x257e26e895e9283 0x124406b843711dd)) (q (w 0x29b435048ef8bb2 0xa2411b82c5014a 0x257415581db051a 0x9c435586890cc6) (w 0xa2211bc0010362 0x198c11b81db042e 0x85e0d882710d12 0x29bc11f866503b5)))) (q (q (q (w 0x8de28f81b10a4e 0x9453680a50cad 0x1b7414684ef0556 0x1a0c34088ff0dea) (w 0x1374151808d04e2 0x40d88527030e 0x85c00e828c858b 0xa8c04682710cc6)) (q (w 0x17bc20785b4842f 0xee4531865706d6 0x13bc2768a2d0042 0x76c01f82170df6) (w 0x1afc38282c503ba 0xa8c04686930caa 0x6c42938511156a 0x61c138823709ba))) (q (q (w 0x86000851f0a8a 0x8de2fb84110b69 0x17c41b589530b69 0xee43678a610d72) (w 0x103435d42c58002 0x17dc11b85b50c96 0xee410c8021058a 0x85c37d84ef09da)) (q (w 0x151455a82a3011a 0x77401f81db0a3e 0x13740d885270a22 0x63414640218002) (w 0xb16322894e846f 0x10362b282690b4d 0x2992208c40509b1 0x256c28745b58bca))))) (q (q (q (q (w 0x17c64348a888bdf 0x17de2fc85e50ba9 0xc0e2b283030c45 0x199602e81c103e9) (w 0x2b02340c52b0fdd 0xaaa06cc43101b2 0x642341c0dd04f2 0x30407941918cee)) (q (w 0x178457f8ba08cef 0x126c42c46a181a6 0x12643d0449b893a 0x226a24cc49b0f26) (w 0x15344e0449b8656 0x14862f185210d73 0x134a260c2710981 0x10407246bb8f46))) (q (q (w 0x17a23d1c2a9054e 0x384156489b914a 0xdd441a432b8656 0x127c25188e2906b) (w 0x1adc1a548a58002 0x256e32285b492a7 0x25b62dd85cf0869 0x3f2329c0010ca5)) (q (w 0x44e440fd8002 0x20be000882e9307 0x192a0d6c0010359 0x4002464b8002) (w 0x193e000864e800b 0x194232cc0010cb1 0x432b46518002 0x1a4e00086928caf)))) (q (q (q (w 0x1a3a34ac0010d29 0x432a468f8002 0x1a2e000868a8cab 0x238a4cac001155d) (w 0x455148e38002 0x7fe00081fe936f 0x2b42360c0010d81 0x441549c18002)) (q (w 0x27260008bac9057 0x7da000c0010cf1 0x25c233cc05d0382 0xc9424e898902a2) (w 0x195c33f81b8939b 0x37c11e85090cff 0x127433a8967014a 0xafc44149e78dba))) (q (q (w 0x204c292881493e3 0x27c625e89f093f7 0x2d324fec2bf1031 0x3ac2f489e713e2) (w 0x74c058849d0c66 0x1ad448686b10046 0x54419289cd069a 0x273434d8288939b)) (q (w 0x2ac4192849d1312 0x1f8234dc32502a2 0x2d6c42849cd8892 0x12f444249e7909e) (w 0x148c29489e713e3 0x61c0bf85e90892 0xa2435a890d139a 0x1a6c1a686b311fe))))))) (q (q (q (q (q (q (w 0xc9424e898902a2 0x273632b86928d37 0x1f824f3c503056d 0x1d02500c84f030e) (w 0xc9434d8a2d955a 0xee42ad469b82a2 0x61c26e895f09da 0x8b411085a08ab7)) (q (w 0x199e3258666946b 0x63e0c786570cf5 0x19ee0b1806b01ed 0x5c00680130e41) (w 0x19641d14a3790c2 0x29160c3828c9477 0x27ca494c5cd1251 0x1bac23a49f3857a))) (q (q (w 0x8c0c744758d1a 0xc220c7c2890516 0x15d2346c2010412 0x2e44cc46eb8472) (w 0x266644688ff08e2 0x2202525c32f0c81 0x298618e82a9119a 0x2cda16ac2e905a9)) (q (w 0x3442174a638bce 0x100c2ce4a6586ea 0x2e02535c54b0a9a 0x153c2a585dd0a5e) (w 0x2a06296851894f7 0x145a544c0d301e5 0x153c2a6851900a2 0xdcc2ee84f89517)))) (q (q (q (w 0x260a54bc54f0a96 0x2a8e31782b90942 0x2252499c9330bd1 0x6c40ef4aad8906) (w 0x26ee4dd84ec955f 0x1df2558c5e30c71 0x13e255bc87716b2 0xd8255cc4fb173e)) (q (w 0x111c42a4ac18186 0x2bfe0a6875295a3 0x52c0b088c50f39 0x191c43b887b01ee) (w 0x11244308a6b0c92 0x79c42a8b0b84ae 0x1534299851903d2 0x2b0407841e78a9e))) (q (q (w 0x21841d0816906ea 0x2154224806d080e 0x2a2c28b81e704da 0x1f342a682070a66) (w 0x2b44423854f0416 0xd2c16d829e83cf 0x2b8416186b701a6 0x17a41d08b0b0e4a)) (q (w 0x9b4295840500da 0x95c10582070fd6 0x21ec18f85c70b6e 0x21842f388170bc6) (w 0x29ec43485330892 0x2b4442381e710aa 0x130c266814694f7 0x30c50b84310f3a))))) (q (q (q (q (w 0xb0443b83611006 0x2c2c048864906ea 0x1f341358a6b0e06 0x112443083af0416) (w 0x17142db838b00de 0x21ec105820f067a 0x14cc2f388170bc6 0x215453d8ad1108e)) (q (w 0x29ec03789ff03ce 0x79e42a844910c2 0x133613d82bd0d41 0x152c2a885d90c39) (w 0x21a446084fa94f7 0x153c2a5820f0416 0x1c6c355898a9183 0xafc158498b8e4a))) (q (q (w 0xba41758ab69517 0x2ade2a5855105b6 0x230643485df1181 0x13b2568c4410559) (w 0x218210dc21b043e 0x211c1be844b0e06 0x7d40cb83a916a2 0x2304271806f0582)) (q (w 0x69c01a80f8843f 0x2c407848c183da 0xafc40b88e51617 0x1ebc0a588c103ea) (w 0x2adc54b88690a4a 0x2154223806f108e 0x79c4378257040e 0xd2a10fc21f1006)))) (q (q (q (w 0x27243de48b7916e 0x18344b181b70ae2 0x257431788c30516 0x1b7444b88ff111a) (w 0x9c41a586b10d66 0x230617585ed063e 0x1a8a55bc06d073d 0x1c9435581b114d2)) (q (w 0x1b22534c71b0dfa 0x11041ea83850cb2 0x18bc01e801f04f2 0x1a8c53481db055a) (w 0x6c418f8311155e 0x1c9434486ab0bda 0x14a42f4871b112e 0x1941c6839e87ab))) (q (q (w 0x1e0f383af000e 0x79c1d7838d156d 0x1106223884680cb 0x21a44af84cd1005) (w 0x1c0c1b38441152e 0x2154003806500b6 0x1c7437a83d5102e 0x167432488770bd2)) (q (w 0x152c2a688610812 0x81c13682571062 0x87c3f585290416 0x2152003c1e710de) (w 0x1e00380658892 0xf5613c864f0cd9 0x153420486470b39 0x199c02b464f8a96)))))) (q (q (q (q (q (w 0x193c032886080af 0x87c136800710f6 0x1902003c20b040e 0x1664003421f8966) (w 0x205c18e879c8c83 0x18e431e85e50966 0x193e2a685510626 0x1df439282f112a5)) (q (w 0x21dc46c84850bd2 0x111c4238aad02d2 0x152c105820704da 0x193c42a852304ae) (w 0x1904003853f0ccf 0x17a2032c06510c2 0x34c22046419316 0x262c3558ad08cdb))) (q (q (w 0x6c418f872514d2 0x24ca434c5e90d93 0x1df443b85ed05e2 0x136423184850906) (w 0x111c430884702d2 0x166c499c5230892 0x82c103826d0b32 0x2154032887b000e)) (q (w 0x2152003c0070a7e 0x101c56285991266 0x73c028820704da 0x19600381e70416) (w 0x218451580510719 0x79c1d788550892 0x196003806503d2 0x191c53581eb0ccd)))) (q (q (q (w 0x1c42a844910c2 0x1c32003c06510f6 0x1832032c5770d2a 0x5fc14741e78bda) (w 0x7ae1b3870e83d3 0x14022cdc1870511 0x9cc144466782fe 0x1c3e13b82a68e1b)) (q (w 0x1e0a499c6550e09 0x87a0d9c1b30706 0x120c53d421f866e 0x15342a8821e92a7) (w 0x226c15c421f8bca 0x6e4345867c8aa3 0xc8c18c86929317 0x29ae54488469457))) (q (q (w 0x29ee3ae81530699 0x1924220c9530881 0x29aa4a9c85510ee 0x28243ce8161088e) (w 0x254c2f4871b112e 0x242535c855057a 0x34c078804700da 0x82c4b083af0416)) (q (w 0x18a4223884702c2 0xc44444879d092e 0x205c2f4871b112e 0x11e42a895314d6) (w 0x77c0c281810359 0x786418854103c2 0x4c21d7c95310c1 0x266442348898102))))) (q (q (q (q (w 0x254e05f80c30efa 0x21bc535c5e70575 0xc640ef81e10352 0x1a2435b834b0626) (w 0x1d720f0c5e90e4a 0x1540f0826116c6 0x28c141895301e2 0x58438e82eb0d5e)) (q (w 0x1c6c44b8a090f3a 0x1fac02388030bd2 0xa3c0c0882e83c3 0x222254bc8310a82) (w 0x45c078877d00b2 0xd2c1918a970162 0x118c1d4820706a6 0x16407843a98076))) (q (q (w 0x984417875d0162 0xec1d4825d14be 0x1adc418854103c2 0x258c2f687250cc6) (w 0x58438e888d05d6 0x1c6c44b8a090f3a 0x1fac02388030bd2 0x3445974889857e)) (q (w 0x9c3be8999108e 0xbac4b184631112 0x1e740b0871d111a 0x17a438d88971412) (w 0x2a5a013c0471006 0x2c401d83a914be 0x1fac01480f303c2 0x5844b185ed0cc6)))) (q (q (q (w 0xbac504879d004e 0x1c74446871b112e 0x200c2f487250d6e 0x81c10786070616) (w 0x78643083af008e 0x1741d4c9530d5d 0x78407b802901e6 0x28243ce8161004e)) (q (w 0x17a438d88970e3a 0x181c185880305d6 0x11c103820f075e 0x11d2013c85510c2) (w 0x1ef402081171392 0x18bc1a683d7089e 0x259c18888e50552 0x9c40b8271063e))) (q (q (w 0xbac30689630776 0x223444b83af0bda 0x1c7438d86b70d56 0x20c42a085e90e4a) (w 0x9e43080471006 0xa407989cf0751 0x16447940478562 0x40401983c90d5e)) (q (w 0x334217812f0262 0x14520f0c207090a 0x9843ae86470812 0x15402481df039e) (w 0x6a4003854b0416 0x1914220420b8fd6 0x3d410582b68753 0x1c94344866d0bca)))))))) (q (q (q (q (q (q (q (w 0x2d3413d82bd0bd2 0x14621d7c66d057a 0x2abc43785210726 0x81c036875d04c2) (w 0x153c10787cd0a9a 0x293c0ee439380aa 0x21bc24281b1061e 0x17142e385e30862)) (q (w 0x81c02a820b0726 0x1c94344866d041e 0xebc40b83a90bd2 0x2202105c5e10fd6) (w 0x5943ce877d05e2 0x82c423439382c2 0xe4c336844701e2 0x1c9435b83af102e))) (q (q (w 0x82e1d488770bd2 0x21ea220c5330a31 0x82e43080270416 0xe4c10582c1135d) (w 0x1c9435b83af102e 0xea443b85e90cda 0x82e013887b10c2 0x1d7432384090b45)) (q (w 0x1c2a5854d04c2 0x1456323864e875f 0x1adc17583af0696 0xd321d7c5e90e4a) (w 0x19ec189875d029e 0xafc1758165008e 0x53428a834c808f 0xebc3f580470efa)))) (q (q (q (w 0x17a4392871d0d6e 0x1e741d4887705d6 0x29ea023c803043e 0x191c2d184090c9e) (w 0x111c42381e10efa 0x1aac1c989130f3a 0xbac2f487250d6e 0x9c41d488770616)) (q (w 0x15341038047102e 0x2184003854b041e 0x82c401802710f6 0x15345e0402790aa) (w 0x148c43080070a96 0x38c3284007804e 0xd2c0ea895c804f 0x1e2248006808f))) (q (q (w 0x75611d823f0a1d 0x3d20f0c26f1535 0x33449c420781a2 0x1e8c00286708417) (w 0x83e0668b62800b 0x772003c00710a9 0x7760c384dd042e 0x2daa10bc2831335)) (q (w 0x13c0a1421f82ae 0x8fe259895a8477 0xa3a1c9c5570c19 0xa3a1d4c18705d2) (w 0xe4a1d7c2e70316 0x192446c439385de 0x150620183988a2b 0x17c385454b8a66))))) (q (q (q (q (w 0x153e29c85a68a9b 0xaf4482464f8aba 0x72c28e466d8196 0x7600e8a868ce3) (w 0x2e6a33dc2bd1031 0x5a43a246af8a66 0xb9c147475d82c2 0x17d4193477d8302)) (q (w 0x17d60428052864f 0x14b42bc84df1671 0x11bc23386ce8f3b 0x157429c84fc8f47) (w 0x1c36172870c8f7b 0xb1e15382c70e21 0x237c16d81e91421 0x5843b141e98aba))) (q (q (w 0x1dbe018876e8f9b 0x1fae0c082f3051d 0x2ac2401c2730e21 0x15e454048178af2) (w 0x144a418c5e309be 0x14b427c45138362 0x215606e8a4c908f 0xd322b5c56b0341)) (q (w 0x211a08dc11b022e 0x1c108484789be 0x218600389268423 0xc0217fc00705fd) (w 0x1c4bb4301800e 0x21de00388ae90df 0xcba43dc00711f9 0x1c4ab432f800e)))) (q (q (q (w 0xd0600383409113 0x288239fc0070e7d 0x1c00648af800e 0x4e0038012801b) (w 0x286a00bc007002d 0x1c3ee48fd800e 0x24160038bb08fbb 0x2df2493c00715d5)) (q (w 0x1c5254953800e 0xb1e13b82c6800f 0x1a4a4abc00d0e4d 0x5c38b495b8636) (w 0x1b44504977801a 0x26be00b870a9337 0x2726037853f0e05 0x273e00b801312ad))) (q (q (w 0x286e00680170da9 0x2224510c3391635 0x293626e84ec9497 0x234a527c3390421) (w 0x16b414448d38b6e 0x2a062bc886e94f7 0x26be0068013135d 0xa240c782150695)) (q (w 0x2a1e1788768831f 0xa7253dca7b0c1d 0x13ba54bc17b02ee 0x10245b44a9b89ba) (w 0x15bc31e4aad82d2 0x241c3e687769563 0x2ade29f8b0e8f9b 0x2a6247bc8f70ed1)))))) (q (q (q (q (q (w 0x1b52525c6431496 0x99c1084ac580d2 0x14fc0f98ad184c6 0xccc196821095d7) (w 0x2c3e1388912865b 0x290c4c783e50971 0x2c4e2b788a28973 0x3400b80130031)) (q (w 0xd3e537834e9637 0x29be25a84b7146d 0x2cbe201853f0b49 0xa22598c53f0825) (w 0x298a59bc2e70316 0x59449c4b398506 0x167a59fc7690e96 0x2d6e29a857904ce))) (q (q (w 0xfe250dc0131435 0x4c4bb43f993fa 0x27f62a984ec92ef 0x289c3c34b6982fe) (w 0x2a2e1968a8a96fb 0x2e0631786eb0695 0x2e2632483f309a9 0x3ca5c9ca5f0695)) (q (w 0xe0407e4b9b82c2 0x2e7e0ca898681fb 0x29225d4c57d0a31 0x2e92524c2110d0e) (w 0x6f40fb4ba58a7e 0x12c45c44bad84c6 0x93e086824e9763 0x8425dbc64915e1)))) (q (q (q (w 0x14fc4744987930e 0x261a474c06f13c6 0x904444829913ca 0x1c4a14cc1f503f2) (w 0xc0414b498780ba 0x242414c4bb98196 0x29e415442998332 0x2eee2d6862e94f3)) (q (w 0xa5c13e81930421 0x155c4524bbd8536 0x11ec24480169783 0x16142f182c49787) (w 0x157c1b784fc858b 0x2f2e1988ad0978f 0xe325c9c3231725 0x2f361ce83a107b2))) (q (q (w 0x74207fc0ff13e9 0x119c47141d18482 0x24cc2ac4bcf88de 0x278c43089c89267) (w 0xccc15d4bd18806 0xe0c1c08a3a8667 0xa0435c85028703 0x14dc30846b99666)) (q (w 0x256e18a895a8c23 0x178c2c38339131d 0x28ee17f86208b0f 0x1bcc34486fd0041) (w 0x13740c384ed0df6 0x1b74163402184e2 0x18e41f28a42858f 0xb6c14746f38bf2))))) (q (q (q (q (w 0x1fae3f5882e97a7 0x1b1614786c50e5d 0xcba397c57b0a35 0x682417c3c50aca) (w 0x15ec2d24bd58452 0x13e42b584fe97af 0x14ac42d456b8bae 0x175c5bb4bd98fc6)) (q (w 0x1e9429587c316ef 0x2f6e291817702fa 0x2f760e1806f03ed 0x2422340c68110d9) (w 0x14ac3eb490980de 0x100c3274bdf8ffa 0x1cbe1c3872e8c9f 0x2b4416582c91665))) (q (q (w 0x2d6e2b28b5a97c3 0x2f5a46bc36f11ad 0x158c2d34bd787de 0x15941084be387f6) (w 0x17242fe8aa50c46 0xcc41084be58c42 0x279e2f389e697cf 0x249a59dc57b1675)) (q (w 0xc1e17f83070b02 0x1672526c5271499 0x1cdc4c44be98b06 0xc7c49e834d17d7) (w 0x18b418c898297db 0xcc4527462d8c62 0x293e2968b048663 0xb6c2a9869d0511)))) (q (q (q (w 0x16d653785b48d3b 0x28aa537cb630ec1 0x59426c4a2b8d96 0x2fbe1648308960b) (w 0x13fa199c1c90665 0x1a41bb80f1006a 0x2fae5f5897086ef 0x106a199c5e70665)) (q (w 0x259416c80ad08ba 0x22dc14540ad8502 0x32216cc271063e 0xafc47540c9819a) (w 0x117629c8bc68837 0x1992397c5330e5d 0x19143a84665857e 0x23ae293895e8ea3))) (q (q (w 0x19e20b8c64902e1 0x19240b74679857e 0x257e0b48b2a82df 0x2e724b2c06b1559) (w 0x177c5b84aad857e 0x193e324864e9657 0x2cea552c5e71549 0x14a45574b3b8a66)) (q (w 0x1e2f28006955f 0x292202bc0eb00ad 0x3c1274a498602 0x2af655e8bbc849f) (w 0x16d2183c643060d 0x178406c45b5847e 0xd661ac838081b3 0x156a1c0ca970681))))))) (q (q (q (q (q (q (w 0x149c010455b8a4e 0x194e53a86528043 0x3e24ccc2f71331 0xf6428b4b7182c6) (w 0xfbc2c185a4973b 0x2ef6090859c8b07 0x1bfc156843d0a21 0x1ecc4c646a58d4a)) (q (w 0x17042e682ba8dff 0x104c5e5863c8f67 0x17c1cf4bc78afe 0x2f5c12081cc9797) (w 0x275a5f8c5330e5e 0x2fac1a649d7895e 0x23f400b895697d7 0x2af24abc4af0956))) (q (q (w 0x14ac3cb4abd9112 0x14943f34bf38f0e 0x21725fac9410fca 0x21ca5fbc7e30a52) (w 0x291a5fcc7ef0a52 0x174415a4a4787da 0x8a455c4bfb8b86 0xd8255cc4df149e)) (q (w 0x2d6c1974bfd8716 0x1eaa5adc643078a 0x21ca3d5cb5b02fa 0x1ffa5adc86d0a4a) (w 0x21725ffc7fd0a4a 0x5845e848c99192 0x2af62ed8abc97a3 0x176c4448a510421)))) (q (q (q (w 0x1f0c29287c694a3 0x1f542bc89e89803 0x18824f4c17902fa 0x1b12601c5c90b76) (w 0x1b160c388ff0dea 0xebc147818d1055 0x20ae2fd861c875f 0x250c2b5803515dd)) (q (w 0x301626f852f06e6 0x23d2603c3f509a1 0x17d2604c0c5082e 0xd421745f580b6) (w 0x17e450e88949817 0xe2c2fa4a1d8bb2 0x190c43245f58396 0x51a607c649181b))) (q (q (w 0x2a4a608c4b10116 0x250a609c479090e 0x27a60ac4df0a5e 0xde42804c1787b6) (w 0x842280c5d90ad2 0x123458d4c198486 0x66c1bd4b1b88fa 0x122c3b9419b89be)) (q (w 0xd8450a4c1b8906 0xbcc3494c1d86ca 0x172c57642e385c6 0xa2a179c56314b2) (w 0x10141d04c1f84e6 0x124451d4c2186e6 0x172c3da4a3b8bb2 0x61c0c080009847))))) (q (q (q (q (w 0x6151808d04e2 0x161e2fc85871475 0xb6019802d0135 0x3ac325866b0179) (w 0xca40d5895c8067 0xdae35f836a817b 0x195a325c2bf1671 0x344390466b8166)) (q (w 0x21404d46bf8186 0xef41ee80129673 0x2e141748776877b 0x6ba612c0b1019a) (w 0x17ac4d541af81c6 0xb6c17486210f9a 0x2f945f08bdc984f 0x176429a81c3057e))) (q (q (w 0x2f762f386490906 0x2f861b1835f174d 0x19245f2c48311b1 0x61c4de859a9853) (w 0x2bc430e885b0aa6 0x1fd40588a3c937b 0x13b251ec5d90d8a 0x154c2ae885b030e)) (q (w 0x1fd4366828e9857 0x216c5ec81870d9b 0x1a5454f4c2d8fc6 0x2cc05b8656953f) (w 0x175c52742e385c6 0x22de45b859a949f 0x166a617c1650ee5 0xba42cd4c3184e2)))) (q (q (q (w 0x14e45cc89029867 0x2e662ec855d06e6 0x171c44f81a3053d 0x2dc11b4c358b8a) (w 0xa3c13a86c0846f 0x11f420a842c8d83 0x14cc4f44c378bb2 0x15742968ab89873)) (q (w 0xecc20a85d49573 0x17da61dc17b02fa 0xb2c2ea45f78502 0x25a450e84e10612) (w 0xf1425c847d082a 0x168a165c5f90bb2 0xb2a61ec5650446 0x11f42c086211476))) (q (q (w 0x17e42ec84b9131e 0x28ee1ed8c3c8973 0xcee10082050675 0xce62fc83391209) (w 0x1a24331801d1489 0x61c0108a4d0df6 0x860d882710a4e 0x9bc494869d0c41)) (q (w 0x26f234ec2bb0f66 0x198c2ec8a3d0b96 0x1ece38e86f50e4a 0x154c21a836709e5) (w 0x188431189298b96 0x1b1405887b305b6 0x1ece2ec871d0dea 0x172c2d889fd15d9)))))) (q (q (q (q (q (w 0x120c2ec8a3d0b36 0x18824dec1870dea 0x26f416d8b0d1252 0x120c2ec86c50162) (w 0x172c21646c58dea 0x1c7433186c49253 0x2d8414749bd8e4a 0xd9c2a980b109e6)) (q (w 0x105461b8aed16ba 0x61c24185d90bf6 0x10d405881e889e7 0xf942d141e98bb2) (w 0x12e24fec3f31712 0x1efc2f285b5065e 0x244c3ca44b995aa 0x1a5c1e286dd0672))) (q (q (w 0x9c4010828910ba 0x22542a984b91022 0x61c3df85d9143a 0x28ec4a740218ff6) (w 0x16d62bf85e5124e 0x28ee61480e916b9 0x1fbc51ec4ab1639 0x28f44364a458906)) (q (w 0xb6c2418a4509e6 0x28f62558b4289e7 0x1854279868117ea 0x3400b8be089e7) (w 0x120c3b246158026 0xac42e28a3a948b 0x13744dd81a90d3a 0x14cc3e088731036)))) (q (q (q (w 0x9b43b085a504c2 0x1e843468bef0f02 0x5840b2816907ca 0x120c2ec8be5099e) (w 0x1a043f7818707e6 0x13cc30a8a4510da 0x13ce2a985630aca 0xc2452d83e51879)) (q (w 0x5941b68403163a 0x17f42fd8be5174e 0x176444a861d0b96 0x59461446158906) (w 0x1594279820d0612 0x23fc36244f38c2a 0x1bd406989b88c2b 0x217426e81b10d4a))) (q (q (w 0xf8418982490a42 0x1054447898f146e 0x154c45f85c50b9e 0x204417e8ad5112a) (w 0x2a9c4448581124e 0xc7437f45218f7e 0x21740a987950362 0x90c299875916ae)) (q (w 0x168c2ce825704ca 0x11f430d8a3707de 0x160449388110a42 0x1ddc3df82db1112) (w 0x14865538ad511de 0xd9c0bf8ad713c1 0x1a9437a84eb09da 0x1a7606984dd0362))))) (q (q (q (q (w 0x14cc5f88049073d 0xf8434e885d0d5e 0x30d44c7894f0626 0x176445e855301a6) (w 0x15fc493881107de 0x216c5ec87bf154e 0x2a6423e8a370fc6 0x2f643f1852115aa)) (q (w 0x12dc510452190b6 0x168c1fb87588d3b 0x1d22352c25704c2 0x1b163d287ef01a6) (w 0x17643a487651875 0x1b7453c46ff8906 0xd2435b86b10df6 0x1e8413080e1063a))) (q (q (w 0x1bfc43686810ec2 0xd9c1e382db0aa6 0x5a40b085c50b96 0x2bbc40486a90296) (w 0x120c0698c29117e 0xe45d043498d8a 0x1bfc40d82bd099a 0x17142e585d3078e)) (q (w 0x34c45f8aef0d52 0x174c3e746c58906 0x160a37dc48316ba 0x6f41b147cf8a7e) (w 0x1a3457589a31812 0x2b62346c06f0412 0x4cc45882cb0162 0x17642fc862105b6)))) (q (q (q (w 0x105425a891e8597 0xb2c3ca8b57146e 0xbfc4828211059a 0x204453281a70d1a) (w 0x2b543df87fb0972 0x17642fc8621143a 0x10543e78a368597 0xb2c5288263117e)) (q (w 0xb2e56a87bf143a 0x176425c85b51529 0xfbc1cf42ff8f7e 0x148c464838700de) (w 0x1f045e387948973 0x104c1cf825707c2 0x204429f806f07de 0x21943df87fb05fe))) (q (q (w 0x2af41318b308827 0x28dc20980d30582 0xb2c248847d0eee 0xb2e4328ad50f7e) (w 0x104e23e848d146d 0x2e7c5688b150421 0x14ec2ae85c90bfa 0x1d2447e8ac08b6b)) (q (w 0x10541668ae68d1b 0x231c50e89cf0612 0x201c614816515aa 0x22c23e0c4830bb2) (w 0x1e8420a82e914ba 0xdb43468a5b0f02 0x5844f189c914ca 0x120c2ec8c2902ca)))))))))) (q (q (q (q (q (w 0x1f3e3e08483163a 0x206c5ee86650719 0x24b41b681a70d1a 0x2c744f189c914ca) (w 0x120c3e784030a7e 0x296c20a88be8d1b 0x14fc59781710b02 0x120c1818a5104c6)) (q (w 0x3a447483608f9f 0x69c20a84310186 0x5844f18a650976 0x2c741f089e2912b) (w 0xb6c01048b18906 0x862ec85f90c42 0xb121d9c3b306c5 0xc0c52842c5895e))) (q (q (w 0x1a240d881dc8607 0x231e4ba832e83bb 0x2f9a482c5210ff5 0x17c234ecb570d3a) (w 0x1dea48fc4b7096a 0xb6c17486210922 0x1f9e2ec87e70b36 0xb6c1748a8f0c41)) (q (w 0x249e2ec87870b36 0xce458d8c331435 0x249c2c384b7096a 0x1f9c5a183c51872) (w 0x2b542fc86290bb2 0x1e5c48f8b428673 0x9c4489833910ce 0x77219ccad50bf2)))) (q (q (q (w 0x2b8a2c3c18714ce 0xd423f3c20104ca 0x105c57d491f84b2 0x249e532843101e2) (w 0x249a4a7ca650999 0x124449349b981a6 0x14cc5eb49bb819a 0xd4442e82571477)) (q (w 0x1c9435b831f0d92 0x247e191891e948b 0x17643d989b90ff5 0x20424dcc14b0f7e) (w 0x1ddc17f82e91862 0x241401084910826 0x8642d87e30a42 0x1054522836d146d))) (q (q (w 0x34c45f8811085e 0x1ecc53287fb099a 0x2d8a17fc85b0fc6 0x1d643ca85218162) (w 0xba41308a27051e 0x1c943318187144a 0x1a407a47b38bd2 0x1fec06984cd057a)) (q (w 0x1ddc52288110f66 0x1f8c17f84910826 0x1c94331802110ca 0x112442d8bd90bd2) (w 0x1b401780f08043 0x5343ac87950116 0x104c3bb83ef02a6 0x840a589b90922))))) (w 0x1f8c42d8bd90bd2 0x218892 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,959367887847751827),(2,51509329287318229683920250671667920900),(3,77078245444448234050519202),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,10920940888539839766533),(16,77380587534781438852661335),(19,119989097627488584571437060),(20,12349341829),(22,7674732831760427630725),(25,3099179116718851145732),(27,125359158239381),(34,1468220762757849127),(35,792375319181330021054232731685),(38,113260906021007),(43,81073589989720068),(48,8523422683936004055175),(50,38085258972469627871150124),(70,1491011),(84,8781695141208258961583),(86,5071206585475893837494702375919799),(94,11437553313092724973609),(100,86321663098964),(108,66498779337645340180627590),(117,67),(126,144296839149681463164869650319338067173403),(127,314473646274736963223181312038),(135,125908847075476),(137,125908847075509),(141,1441203012210237461),(144,1076487869727113412),(155,8191295734861366821023),(182,140752589652125),(183,16980385949),(184,1139538264174731440),(185,140752589668497),(186,9076653871010986516646),(199,435612606965043339685143058709363996901382),(200,14315123789751604518916),(205,8560329707623531487365),(208,810742502202318980),(209,1026915284316102788),(210,1026919682362613892),(211,1026919682631049348),(214,2150190453584585897409895756611588),(215,11437373169107428777991),(217,13208332683068834127879),(220,10847144907794660253702),(230,819750800968704134),(231,1035923583082487942),(232,1035927981732978822),(234,13208337187768711503919),(238,8783169755489673232327282944024617),(240,1107989974219120679),(243,1711437685778645052),(244,6247616059697836295596586126835765),(245,117107921231941),(254,2150158273189152981948456065581074),(255,307041168527758110209454997532),(259,117110337503365),(261,117108727062673),(263,117108659953809),(264,102266259734690),(267,7748456757111532191891),(269,13134550210374361653293),(271,1441205211233591313),(275,9445872477612233072813),(283,11363649242107862032389),(285,8191250673024489439367),(287,1148557008301383839),(294,609136625549358428175966994566),(295,8302021209459294101648),(297,131401304367238),(331,846777897163456660),(332,76473118411300978417803400),(336,1107989974287311029),(338,123706400809108),(344,104465954168998),(348,1720444885033271358),(354,1148557008704381135),(355,15237452002731508555814),(357,5192923325111742849688117942419543),(360,9371959421970788499617),(362,1387155418031472669),(364,4685743240939995267092),(369,262463237855265752723526688774),(377,9335151503315935338701),(380,108202698242201285109932073),(384,851279847053607069),(385,9445872497403442348194),(387,9408978992213727133853),(390,138551150149788),(392,1720444885033271351),(403,1720444882952609823),(405,11437553330685045162015),(406,860288145685758111),(407,1148522920622260386),(408,1148522919883980959),(409,1040432131183337631),(410,1135011021691650204),(412,3457034776188761689157838827846873630426718261),(413,105015575683230),(415,139650796011678),(416,628947897897719350262158868628),(417,126458804101254),(420,42540427879315699656154032128880468023),(423,7261894951168312449306245361688608),(426,123707407442068),(427,125906229469331),(428,262474421489161483201370275844),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(437,1824004033674256388),(443,9003056068993060438149),(445,8560320698775009263749),(446,1026937276964839556),(448,76775866442592694123798676),(450,1468220762757849094),(454,126457663250566),(457,1711436586065633325),(465,15053020595190753755202),(467,923326993851793540),(468,11363649242107258052628),(469,932334193106534532),(471,6247244631740855176926266120110086),(472,986377388634980484),(473,65894242622850078675615876),(478,1076480171736342663),(482,140204712976574),(484,108313439240333),(490,212945636062480596847296561156),(508,1135000025568346166),(518,9445872504002324045969),(520,1153045214430232721),(521,9335061429123894853728),(525,104465886945415),(535,120960574849172),(539,1130537661654278292),(544,1108016365720846502),(556,5213203264276220065956782671282351),(558,15369609380),(559,2547816),(570,2150173130585465956269840052797468),(588,139648580722783),(589,38388006873161902185701407),(604,8412724217738882261088),(608,4686035998005652791334),(614,8412674664949647474820),(624,15436906723),(633,348491185187354211583509033171256037007413),(638,1062977070777794724),(640,9335083949870810767524),(641,1071984270166614182),(649,108202919607636518030991401),(650,139103322210464),(653,1071984270166769830),(655,13208364209366676987945),(656,10671497237),(672,127558449938628),(677,127008694124740),(678,1134987379641188476),(679,1153051262348558512),(680,572025879132880958),(684,1639370194458083372),(685,901327947572958998693593579561),(693,626467786025566774630070681732),(694,1135037413527748780),(698,1648378493358686254),(699,1648386740299874350),(705,1153049061848645807),(707,8783169831047536958241606363160617),(708,1144045712428351662),(717,11363649245956354228265),(730,77380587638366978658607266),(759,886458763938104537795170590758),(760,1026940575633997924),(762,1040432129908023431),(763,77078356151936474907369655),(768,9408947493956987871391),(770,38388007008281438160666684),(773,14020088513049064480837),(776,8523224525001905701000),(777,1711436585126035509),(778,8458398706495720766269118749253673),(785,1153060608667254972),(787,3383639),(790,7748194942240954539450896461873196),(794,38388006873147058443141158),(798,1153061708313116862),(799,14093884498192089202719),(800,4685941420764680347686),(805,127005875314835),(806,13909313432329279275016),(807,139103590686896),(808,1787965337157812228),(809,115457101795687044351639596),(810,1751958533056086060),(811,1823994134176776196),(812,1842008532686258180),(813,945855437886095507),(814,15385147558008749203476),(815,12655038443398636167190),(816,8302039248048467902494),(817,3547445),(818,1044935730206638215),(819,9003074083391570214949),(820,9076843046387410346119),(821,122406174444905658178387972),(822,139100503318685),(823,3252503),(824,74357498236005667501957255),(825,3547421),(826,1860056471401062422),(827,101167217770643),(828,1044935730676441223),(829,1135008823070654518),(831,252559716987521837668862312452),(832,1144039660952993897),(833,1396163716931960851),(834,3449129),(835,1148555905367113890),(836,3547433),(837,1769972931565568044),(838,348491185187354211584136222470314333814871),(839,1783483730447679532),(840,14499618272979467206722),(841,1819512527466643500),(842,1842030525603495980),(844,7046926481275104788500),(845,572010483016966175),(846,9445881497455267430559),(847,15790975927630359339028),(848,68916630859771112412479620),(849,1396185707164614694),(850,633897239908253894097582301225),(851,3137847),(852,9445872506202152935572),(853,3547447),(854,108202698242202934377373737),(855,140203236311206),(859,3547457),(860,5172588922931881048809895034667170),(861,1153045214430617760),(862,12064648055249806393410),(863,1008923424519667808),(864,6247190154823450928067180809715718),(866,5192923325111779743182865250107446),(867,3318087),(868,113945944440104513876451369),(869,14942340130748496445506),(870,69292256807204661012440982612533911588),(871,14610298737421724516418),(872,1878068121400131634),(873,1896082519909613618),(874,756685010740740136),(875,1026900988382969956),(876,3416405),(877,3514709),(878,3383607),(879,15369674899),(880,1396149973036736534),(881,9445804952206936891567),(882,2941032),(883,127557309087913),(885,1648378493358686257),(886,12950091770787864870978),(887,954843394345042004),(888,1711437685778645084),(889,9445881522749001294014),(890,3416421),(891,468429893160960036),(892,9003038029852519579796),(893,76472860084826352446144660),(894,3383655),(895,631425893818114611566316454036),(896,3449191),(897,127558449922184),(901,1134987379439861884),(902,1387177408666705956),(903,1396149973305188390),(904,1860053722890649650),(905,1143994578694602878),(906,80273342496854),(907,819735405523927094),(908,1035908187637710950),(911,3121529),(912,1008886589873487968),(913,495453140528414758),(915,810728206269186100),(916,657604719426961424),(918,3837161480653973463057),(919,15503843494),(921,936841641964216462),(923,3137857),(924,1139536614907412668),(927,9408668240540769550498),(931,99515802632276),(932,9408979012006949699732),(936,1148557009711014095),(937,572014330502184991),(942,123705862897680),(946,140202833838287),(951,98967322140813),(952,114856402431532421088256060),(958,1387137825308483604),(961,1612345298226036774),(966,8080619758073603588243),(967,711649014467035166),(974,140203236565190),(977,119688268305299409180672066),(979,1612345298225651719),(981,1148557008704037033),(983,57178631569440),(986,125908847075538),(988,1153060608197230779),(990,139103590449316),(992,633901772974199539195358199860),(994,11342708884),(996,9408974512256620175567),(998,88517128732700),(999,5192923324204642625088927015649406),(1001,8117526758669507674244),(1006,9408979010355669147810),(1011,62871669679760696772010126),(1013,51177427936563469212387985891740778502),(1018,126034354072493372836585513),(1025,15237560097920202006581),(1028,9445872500154369015956),(1029,15503990919),(1035,1153061709118496958),(1038,986386185466314899),(1039,1098999269652856979),(1041,9335065928322052685958),(1043,138548934582325),(1044,9408965508355497320607),(1045,9445872510601273245915),(1046,1441220604396478496),(1047,9408979018605227597986),(1048,140203236565158),(1049,125908377272456),(1050,959381083127947397),(1051,125909182619784),(1053,8744801651410431770822),(1059,1099008066954502340),(1066,1396163717401862163),(1072,9445746390018014355616),(1076,4685941425714160394281),(1079,77380550686333686760734924),(1083,77380661335267430309839007),(1085,105015844151461),(1087,1441184869798641695),(1088,1441184869798633501),(1089,15033876534),(1090,1835220),(1091,1835093),(1092,1139514621721690274),(1093,1720444882952806462),(1094,3416445),(1095,1153061708313116883),(1096,208924121587772),(1097,1441221703773716511),(1098,23204059493917212255306193129032153229551461482657),(1099,3383679),(1100,3137917),(1101,3137640),(1102,1098995421160833157),(1103,117112082702469),(1104,123707407458440),(1105,13208364209916567396422),(1106,2576128491667288936085707345477676),(1107,563017030140674077),(1108,3121473),(1109,1135011022027194523),(1110,1148557009576755388),(1111,9408668240540568223906),(1112,9445872500154369171625),(1113,1148519072331612319),(1114,9003074083391570215081),(1115,30527664611779644701933609),(1116,1391646373744869408),(1117,1099002018432434381),(1118,9445881522748867313852),(1119,120960574963893),(1120,314474552710761668426156384304),(1121,1720444884831944759),(1122,4686035992507624718367),(1123,633902377916810261919564226722),(1124,1035953273654026336),(1125,127558449938568),(1126,2629943),(1127,18740305775091140891222036),(1128,81919253839900),(1129,1112492474403037332),(1130,120960574922900),(1131,9335151507164830122189),(1132,140752589652128),(1133,1387138925356941332),(1134,756686656652083240),(1135,1153060608197492924),(1136,1143996227424780340),(1137,262470492037476332793191841836),(1138,468407350286786580),(1139,1148522370933645490),(1140,1013411082570858631),(1141,13134545706772720951337),(1142,125909181988997),(1143,1153060607123431581),(1144,101710597357608),(1145,87421711712392),(1146,1139527817807241364),(1147,756693250768879644),(1148,101708449873960),(1149,127557107761288),(1150,1148541615004549255),(1151,3416373),(1152,1153060607593390268),(1153,125908377288852),(1155,88521222914078),(1156,127555698237603),(1157,9482765981703577469109),(1158,3449209),(1159,3088705),(1160,2629736),(1161,1396163716932059167),(1162,31133566403654604560826376),(1163,123705595429000),(1164,9445872507302470000848),(1165,1139541563179573473),(1166,63777626210742465494925444),(1167,1441221702901375008),(1168,1153061707440586911),(1169,1148555359436914878),(1170,9445804950007913750725),(1171,9003002016997144002708),(1172,1130537661654278340),(1173,9224371956933029240979),(1174,9445872504002324045993),(1175,2287666511357753475104),(1176,3121461),(1177,32947139744644019507281964),(1178,1391681012522254396),(1179,117111746961556),(1180,10738630801),(1181,1711489367120257146),(1182,4685743240939793858592),(1183,4686035995257343541280),(1184,126459138875433),(1185,1044961022799683748),(1186,74357940935341590908985522),(1187,37783433282875301464260644),(1188,13540387581146570522690),(1189,274854729019115366590001463342),(1190,1441221706256875551),(1191,8412706206639847809192),(1192,38387896201690914952200230),(1193,123709689569415),(1194,940942028867007175288410374204),(1195,9408852910117267865652),(1196,1387141674270367780),(1197,1819512527802261548),(1198,1396149973036736550),(1199,123709958094993),(1200,76774980719648480066527374),(1201,1711437685778513980),(1202,123706400710796),(1203,1396185707164639270),(1204,140204712960220),(1205,1387177408264028180),(1206,1022438075987951764),(1207,2287666510258040504352),(1208,2287666510258040471572),(1209,77380034150470326601253037),(1210,1153052362061512877),(1211,981897982156128310),(1212,833265998501306502),(1213,9408947493956786569375),(1214,4612235516959716245536),(1215,9002857885867559002276),(1216,9408830389920510238877),(1217,314470321470415540720478142508),(1218,9002839869819446468756),(1219,9371707178055021658238),(1220,1720444882952634419),(1221,262474118076930293647676858374),(1222,1396163716931960863),(1223,9445881522749001547966),(1224,4686035995257209282592),(1225,1711436586065690677),(1226,63473212927221098099327446318045315116),(1227,1711436584052031539),(1228,1878069769794920477),(1229,123707407458449),(1230,959367336615452819),(1231,125355601207437),(1232,1387176309222187028),(1233,139102516822173),(1234,101165741351060),(1235,12349243425),(1236,1396146124611698719),(1237,1720444884831887391),(1238,9076897086833086128283),(1239,1135026966690889852),(1240,623995531322313148935049543828),(1241,14093884498192760496183),(1242,2287643989510319243286),(1243,1819512527466668073),(1245,9335151496714972823709),(1246,7647102322349653949311228697813033),(1247,1044961021927227590),(1248,421967749342159458715783104809592705564676),(1249,1607853794636169276),(1250,9408965512753745215647),(1251,66497856833789775383339156),(1252,15101100201),(1253,140200014946463),(1254,262463237744553761983627837444),(1255,981897982156111924),(1256,9002839869819446362245),(1257,1153045214430601376),(1258,1153060607928934560),(1259,1153061707440578720),(1260,1144052854421422175),(1261,75564874335441879278280861),(1262,1153060609606852796),(1263,9076843046387410083975),(1264,117112082825397),(1265,15101116585),(1266,1022420481855627428),(1267,8781695141205239062694),(1268,127558852305022),(1269,1040432681274720391),(1270,4686035995259021262879),(1271,14020088505352013185053),(1272,1736801),(1273,135252212621487),(1274,13208364209916567396390),(1275,1040435979876753589),(1276,1044962121102721159),(1277,1035953270835454006),(1278,633901773380081959710890524832),(1279,127008694124680),(1280,1026913079789002789),(1281,1099005867797004493),(1282,1720444885033402430),(1283,127008693616775),(1284,1720444885033213983),(1285,1135007172124975158),(1286,77380661402821425928437922),(1287,9297978755151536250903),(1288,77380587570812985120686244),(1289,8560329705973257527462),(1290,8560329705973257527465),(1291,4686035992508094652447),(1292,9445804950009323200717),(1293,981897982156013608),(1294,9445881522747256512685),(1295,11437553330685045284895),(1296,1153061707238989983),(1297,57178765885472),(1298,468403501526155293),(1299,572014331307491359),(1300,959359089606967336),(1301,314468809833471633322033012780),(1302,210560637960224),(1303,139650191056927),(1304,468407350286606365),(1305,98966516506685),(1306,1071984268623061157),(1307,1008926177124515936),(1308,1441182120885346333),(1309,140752992198832),(1310,9445881521098727366875),(1311,1720506457818873918),(1312,13134824931601100324932),(1313,9445881522749001416894),(1315,1013430876330262687),(1316,77075699505508196780597405),(1317,77078356052853982623973535),(1318,13134568225872583925796),(1319,1139540463600836772),(1321,1441221703773904944),(1322,9003002017000365400221),(1323,1139527817807437981),(1324,139102516822221),(1325,1144034165945630846),(1327,1720444884831576111),(1328,2213857014314522877974),(1329,1040432681274720425),(1330,14765695109),(1332,113945944440104512735600681),(1333,1040435979809603750),(1334,13208337187768711176199),(1335,1144001726459658256),(1336,9445881511203122577584),(1337,13134568226422474448964),(1338,210015244607582),(1339,210015244501051),(1341,114859316620739711664037924),(1342,134702322122836),(1343,1071986469256954001),(1344,633902378433319108630298624204),(1345,1441221708136013856),(1346,108312969494662),(1347,756690507694317608),(1348,117110337872032),(1349,6752283043033477562527),(1350,9076838520244908998791),(1352,623995532539951397781544075412),(1353,981901280825409620),(1355,1098979476296196244),(1357,13134550211474074664996),(1358,269902968788186869195566759980),(1359,33551602663459632861003820),(1360,1148553160413692070),(1361,519972560685230346670207241320874834755615),(1362,1044962122311065775),(1363,140204712566957),(1364,119860593524822),(1365,9408947493957323702462),(1366,123707340431519),(1367,10920936392637465042952),(1368,1153061707239112815),(1369,1860056473280430142),(1370,13208332683068297371689),(1371,1153051262079860905),(1372,76473561142190686250369192),(1373,633902378211985201893505482950),(1374,76471347307691621823561876),(1375,2287666511357552099350),(1377,1044949476047986823),(1378,756685010942083112),(1379,127557309087877),(1380,8560316187478465282246),(1381,9002970490152766840979),(1382,1720444885033402462),(1383,52292129844532700460974216),(1384,102266461036706),(1385,66498484090639526938181777),(1386,1153061709319676109),(1389,1396172513025081391),(1390,11437445226701466550279),(1391,1148553160413692102),(1392,959375034069352613),(1393,515044718053547161499015979150),(1394,140752589545631),(1396,13221953669),(1398,9335178535360133865692),(1399,1139534415078654100),(1400,1153060609606852828),(1401,3407976),(1402,9445777926760882086064),(1403,9076626847213796098183),(1404,13135149190774271000644),(1405,950348591616041092),(1406,101165741252743),(1407,572014330502176797),(1408,7859159753297432559764),(1409,9003056068993060610221),(1410,1153045214430625949),(1411,8117526753722108256404),(1412,1099004217925476562),(1413,10738532373),(1414,9445872506202488479932),(1415,1396163716932083743),(1416,140752589668512),(1417,13208945174268498190406),(1419,73751743860435318383739014),(1420,1044962121103302792),(1422,140752589668572),(1423,139102516387973),(1424,120960574529669),(1425,70126147096801536703266948),(1426,486445941139456068),(1427,1044962121103302852),(1428,139103322202267),(1429,1044961022799421573),(1430,15369773189),(1431,1153052361591488681),(1433,8523251547150365376678),(1434,123709958095008),(1435,1387164214124494893),(1436,62870046294216368882516103),(1437,135255434215631),(1438,1148545463832297679),(1439,8301791519273241509904),(1440,1031427680908943508),(1441,1153061709118496990),(1442,1013431976714690720),(1443,2924648),(1444,100067639034004),(1445,1153061707440578750),(1446,12349415572),(1447,1441205211233746973),(1448,117110337872008),(1449,25233776741),(1450,9445881514501254660255),(1452,9335178530960543547549),(1453,1144040764491153513),(1454,1139534415078768788),(1455,87970863521925),(1457,10671521937),(1458,36875853429412795251048468),(1459,1098995421161300116),(1460,13135149224309576999010),(1461,1441185968370745361),(1462,127557107744904),(1463,9003056068993060470917),(1464,828748653032251528),(1465,1013427027905642644),(1466,12349341831),(1467,1139538264443338916),(1468,1396185707164614678),(1469,1396185707164639254),(1470,50780714166956048863526944),(1471,1107986125593821247),(1472,7748786737422446591969367220011068),(1473,11437445244293988294687),(1474,1387141674270367764),(1475,1387190602873348146),(1477,1387137825643929620),(1478,1098998719897100436),(1479,1044962120297414791),(1480,10738630791),(1481,14094753694022032130095),(1482,495453140528414790),(1483,572014330502176785),(1484,139103590588564),(1485,123707407458452),(1486,74357719601440902302277839),(1488,959367887847833764),(1489,4685941398222678515741),(1490,828758550046343304),(1492,9076843046387410395302),(1493,86871083065377),(1494,8560118008751278063751),(1495,117110136324243),(1496,9335065932173363380383),(1497,828749752543879304),(1498,563007132186959901),(1499,1139548160047980764),(1500,6789217066326187851933),(1501,1720444884026376243),(1502,9445795942810135429316),(1503,1441185969645805597),(1504,172884213794315999365151217887529065201710),(1505,1013431426018943123),(1506,1013406682913554568),(1508,9445881522748867059900),(1509,127557309087879),(1510,1044961570541600902),(1511,2535563671855448907461402672087084),(1512,140752589234335),(1513,1387212592636002324),(1514,851279296895164548),(1516,1026943871617933408),(1517,139099496538217),(1519,1026919682362122292),(1521,1153060608398696624),(1524,9445795942808659026095),(1525,38386863039906499495460884),(1526,4685896366076239069216),(1527,860291444757594268),(1529,1026913084621266974),(1530,126459139391593),(1531,1035951070872674400),(1532,1144040760464621673),(1533,124807321944247),(1534,1040440926202380420),(1535,1035953270701236276),(1536,126459139350633),(1537,1153060608063275196),(1538,76473081517835373134643368),(1539,8302034753246746378385),(1540,139102516387987),(1541,990909029164556421),(1542,1157564207488548960),(1543,141304223744096),(1544,8301967182756507279505),(1545,9335065932723455115348),(1546,127008962683044),(1547,67405252188283597323616392),(1548,860289795288826018),(1549,1139534415614607388),(1550,574474000446768720772995268740),(1551,1387141674538803220),(1552,8560320698225253294216),(1553,138004079018197),(1554,93095553211020109020586037),(1555,519993997083112900439873707220750303731765),(1556,139103322153120),(1557,7221164288196992495284364654321705),(1558,69292256827015030467160094876545548341),(1559,1013426475196121116),(1560,11363649245956488470569),(1563,139102919499972),(1565,75566940622994009411387555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743904,get4 s2743904 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743904 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe04e822f15c5 0xc245f782cd0281 0x284414a8434813b 0x99410842958bb2) (w 0x198c1b981e884cb 0x2ae45fb85e90e4a 0x172c22485d9050e 0xa520f4c02115e2)) (q (w 0x172c0f487fb06e6 0x1124010855d15e2 0x1a941ee854e83d3 0x1ddc512829584ae) (w 0xbc111809c85ff 0x1d643ca83f70116 0xbfc0a58153029a 0x15743fd8ab917ee))) (q (q (w 0x2e62017c7770fc6 0xfbc2ce409d81a6 0x27401742ff8a46 0x7a4248848d0826) (w 0xbe22480210bb2 0xbfa0f4c2950f5d 0x103214acbf70af6 0x22c3f382110a72)) (q (w 0x5343ac879507ee 0xba40f4814b02a6 0x7a63bb87bf0aba 0x1fea17fc2bb1021) (w 0x104c14a81e9013a 0x1ee446f8491091a 0x157422487e3005e 0x1b41d040218042)))) (q (q (q (w 0x17644948620805f 0x34c15e8340813b 0x166c36087f483d3 0x29d443c4295830e) (w 0xbb412e83528683 0x44c532856a87ef 0x334217440d86e6 0x153e0e58052886b)) (q (w 0x46608c811711c9 0xe82352c5d91375 0x1b061b9806f0a7a 0x2c62013c0dd004d) (w 0x173c46b40dd87e2 0x1a960ac86a487e3 0x143214cc53d0531 0x1c4a21fc5af087e))) (q (q (w 0x2ff41ce45af810a 0x66c03786df06e6 0x1ece60a81770337 0x34c3f3c2c11699) (w 0x4c1f88a5891af 0x30dc1ce83d9071a 0xdcc2ec806f0d82 0x199413381a687e3)) (q (w 0x79415d48df8cf2 0x7962e885c317f6 0x25b431280b117a5 0x5aa482c5c90bb2) (w 0x7743fd49299516 0x21743f1881110b6 0x28e43c341dd90be 0x1e5a4b6c7d70ed2))))) (q (q (q (q (w 0x1aac4de82711226 0x1e224dcc6490e4a 0x25b44dc87ff1706 0x26ee39286ab0d6e) (w 0x1f6440986150fe1 0x5844dd4a118c92 0x120c32488d902de 0x1c6c37e81dd1422)) (q (w 0x11242f487250e3a 0x21a460741dd97ea 0x843f189bb9022 0x28e65fa844910ba) (w 0x10545e583890975 0x22fc0b088230e92 0x2c7446c840301a6 0x28e4522c6490906))) (q (q (w 0x3b43504a5183ba 0xdfc20188d9073e 0x26f437e87a90a22 0x13740d885e90e36) (w 0x1eb43e384830c92 0x2c3df87a50f86 0x2fd42248a5102f6 0x19245f683488d43)) (q (w 0x1b14513878a937b 0xf9c12a81a9137a 0xb6c2c585950976 0x1aa43a48415067e) (w 0x34c45f81611012 0x192418184970296 0x2c7446c8bf50906 0x192435081dd0906)))) (q (q (q (w 0x1b241a442559472 0x1e943d687c70bd2 0x28e432481dd04aa 0x2fdc4dd41dd97ea) (w 0x112442e80210fc6 0x120c6118aec84ab 0x17640ee855d04aa 0xc8c2b9862e83bb)) (q (w 0x2d6438285eb0caa 0xb7417387770ab6 0xee414a82db05d2 0x23ac0d98c2b149a) (w 0x111c30384dd030e 0x1c94331844910be 0x225c37e871d0dea 0x2e6212ac5e90e36))) (q (q (w 0x1ddc174828f0162 0x13e40bf89050922 0x15741b985390f7a 0x1c94331825510b6) (w 0x1f8c2ec87fb0bd2 0x9562248021181e 0x2e84485898515c1 0x9ec2ec82bd01a6)) (q (w 0x21740108bf704aa 0x1bea12ac1dd0892 0x22b219fc2bd01a6 0x1d6a1a4c7ef09e6) (w 0xee6324874d0c2a 0x15741b985391779 0x120c2ec834889e7 0x2df21a4c7d70c92)))))) (q (q (q (q (q (w 0x225c0a58161184e 0x1f5c1a485e90e36 0x192446c84490bb2 0x3a415a43498906) (w 0x188440485c10b9a 0x1ebc1a882db0626 0x17640b483b904c2 0x1c740a586490906)) (q (w 0xd242f487250d6e 0xd26241864911b2 0xbce24185d905e5 0x13cc5fa833f0691) (w 0x77412a86490806 0x9560688b2283bb 0x189219fc4151301 0x4c2b4850117aa))) (q (q (w 0x17c4a9839b0712 0x176453281130e4e 0x173c2e58373186e 0x13ce24187b5082e) (w 0x2e9420981970fa5 0x14fc0378583175a 0xb040698abd04c6 0x29dc4e645018f7e)) (q (w 0x3c43e68b37046e 0x6d40db88550876 0x2dec6128a1f04e2 0x6de42f831f12ce) (w 0x299407a88df0d7d 0x156e15f806f0a7e 0xfbc1d0842b01e9 0xafc2ad85698826)))) (q (q (q (w 0x198c44b81b71022 0x17a4392871b0d56 0x140429f806f0ff6 0x1406224885b0596) (w 0x2af41b38a411749 0x1fec06982c11216 0x198c37a8897036e 0x1c9438e871b0d56)) (q (w 0x303c26e87bf0bd2 0x156a0dbc06f0892 0x204415f856916a2 0x140429f806f036e) (w 0x2efa0dbc44910b6 0x9c56e450185d2 0xc544ad868f0cae 0x112446481b6804f))) (q (q (w 0x1a320dbc0eb03ba 0x1f3a2adc6491162 0x156e2ad86491162 0x15a625280e10ce9) (w 0x160e58e834313c5 0xe240088a451129 0x2c744f18583125a 0x120c2ec853f0806)) (q (w 0x261a2c5cc290c92 0x23f42c145958186 0x19241798b1d0b16 0x6de0ee81b70906) (w 0x160e1f783fb0019 0x6dc1f8c53d07e1 0x156c0ee41b783ba 0x6dc3e3844910ba))))) (q (q (q (q (w 0x185612b8a528b9b 0x21742e686290b15 0xfc40db81dd0892 0x207c39041b783ba) (w 0x5340ff41dd8d7e 0x6ac1a8834b0436 0x263418e85b104ee 0x303401041ff9226)) (q (w 0xb8c3bb421b8892 0x236c0d7859b0d4a 0x1fec0c38271017a 0x11243df885f104a) (w 0x104c03680dc817b 0x52c0a989270eb2 0x6be29987bf0bb2 0x27c493808b0825))) (q (q (w 0x1d64036815f080e 0x6bc1a8825704c2 0xfc6352877685c7 0x34c17187950f7e) (w 0xc7c2b48795017a 0x1f8c3df81b70bb2 0x198c35586b70e36 0x112442d85e90e4a)) (q (w 0xfbc59340bd8436 0x30b43fa841306ce 0xb8e29987e310b6 0xd8c1b68b3b0025) (w 0x10d453285cf082a 0x1ddc24889a31812 0x1efc3fd82e305d2 0x17a439286630e3a)))) (q (q (q (w 0x112405e88110bce 0x20442f381e9036e 0x1efc0db85d9017a 0x2f610d86290892) (w 0x190c05e84490595 0xd3210dc44910ca 0x112418f8c25035e 0xba433186b7036e)) (q (w 0xe741c38412835f 0x18460e8a8514ca 0x1efc15f864b0c22 0x1e52030c06f0a6e) (w 0x20442b481af07e2 0x6dc3fd821b00c2 0x1c6c39280bd0f7e 0x2f446b84490bd2))) (q (q (w 0x16442c7882a80c3 0x23ec1cf851b146e 0x29940ee838b038a 0x176425c806f0826) (w 0x11240308bd90a46 0xce43e04061836e 0x141416286450c52 0x1ff40ff8660817b)) (q (w 0xee41a089b904c2 0x5a4179849712da 0x30a458e816502c2 0x225c24186070c92) (w 0x1c7437a80bd0e36 0x1c9435b86ab0cc6 0x2f60db80610bd2 0x17a438e83491421))))))) (q (q (q (q (q (q (w 0x156a05ec0bd00c2 0x1840db862913d2 0x18841068308835f 0x12ec49685fb112a) (w 0x5bc20189e307c2 0x19246148b1d17a2 0x19a20eec4830bb2 0x7fe2e785c50a6e)) (q (w 0x14dc0d7c1af03b9 0x2f603081b7017a 0x2c7459d86ff05a1 0xdb424186491852) (w 0x172c2e7841515de 0x6dc06988bf0b8a 0x2f603080bd0906 0x77610682090605))) (q (q (w 0x7fc41182c1152d 0x7fe06985d916ba 0x30c073836113fd 0x192446c880b1046) (w 0x39e2418a6517b6 0x2f40738523035d 0x39a0d7c1b700c2 0x18405e81af03fe)) (q (w 0x2940194061836e 0x103430b8020814b 0xdcc27c8c050043 0x14bc3d984df0bb2) (w 0x8205ec061036e 0x17641b984f909e6 0x6dc29787b309be 0x8605e828700c2)))) (q (q (q (w 0x186174815512dd 0x2f60aa81570e85 0x39e3f7831f0fb1 0xa220d7c1a916fd) (w 0x19f40c6868b05ba 0x38c59b81b90cfe 0x198c4ae88550552 0x81a0c6c2710d56)) (q (w 0x14a45ca41b780d2 0x7fe38f85e88373 0x81e2a185491325 0x151c2a285290e45) (w 0xb2e39b862e8437 0x124a168c3250c65 0x173c20a84f90abe 0xb761b98903085e))) (q (q (w 0xe941fd85891469 0x11a401942e38402 0x3ac32886cf0f46 0x12b423b84d08607) (w 0x10bc12a842c8673 0xd062588c0684ab 0x4de258813709a1 0x218c424883710d5)) (q (w 0xca40da80fe8693 0x6d623c8b1c81ff 0xcf2194c1530e59 0x21fc40d43b984a2) (w 0x111c3fc43f18f42 0x1bba209c7f7081b 0x213a216c021088e 0x2a4a25cc7e10a56))))) (q (q (q (q (w 0xcfa279caa9088e 0x14f427e433f88fe 0x115424944fd86e6 0x11562f0842f0866) (w 0x20c22a3c06d0e99 0x2d9a2a4c79d00a2 0xc3a2adc5bf0ba6 0xe8a091c123059a)) (q (w 0x24342f4458988ca 0x1cc45a389548b17 0x111c406458b8b16 0x12b40da4591901e) (w 0xbc4468829a8b9b 0x1ac2308c28705b6 0xba434d46179566 0x19940338c1c8cd3))) (q (q (w 0x192c15f81c303ea 0x111c010883e8c97 0x173c333828e8cfb 0x154c0878b090162) (w 0x1774307860d08c6 0x334494466786e6 0x2dd407a8195012e 0x2f3402886650cf2)) (q (w 0xdcc0cd86c1073a 0x25e03782bf0a7a 0x6563fc80210825 0x60c526821903b5) (w 0x1c7437a87250d12 0x19962ae8a4e8337 0x17b433cc89b0c5d 0x1a3651989628cff)))) (q (q (q (w 0x1ea446885e1053d 0x5ec16d82eb05e2 0x5400586ef02ee 0xeec23a46a18022) (w 0x12a637684a88d53 0xc8c30683bb1781 0x17b44b18acd0632 0x223444b89e90cfe)) (q (w 0x17a436b871d0e36 0x111c37786a1182a 0x2c00a85330f76 0x1f2c3d881770022) (w 0xc7c1658a528d8b 0x7cc15f82570e2e 0x1e942f6806f1212 0x305436b852b13d2))) (q (q (w 0x2c00a86ef0d42 0x148c0bc81770022 0x29ac38b42cb8d8a 0x5ec00a8313063e) (w 0x1b160bc80110016 0x1f1c3dd84470595 0x1f4421687ba8597 0x2c00a856f0596)) (q (w 0x15544a446cf8022 0x1b5c1a5860d0dd6 0x1c7460a86b7111a 0x1a84251849f0e4a) (w 0x111c2a885e90dde 0xb2c3e587b102ee 0x1f442f687c70d8a 0x2c00a8011085a)))))) (q (q (q (q (q (w 0x5844d987be8597 0x2c435880f1112e 0x285c16c834b0f0a 0xb0412b872705d6) (w 0x5dc037890903e6 0x4421687d102f2 0x1eda16cc00b002a 0x1f0c60a86eb888e)) (q (w 0xb2c16c86d50a56 0x443dd81770a66 0x1f1c362800b002a 0xb2e29182ca85b3) (w 0x14642f382d90e2d 0x4400580150596 0x1f1c3dd817d02f2 0x1c4c2f184408597))) (q (q (w 0x5e43e386cf0596 0x44005801502fa 0xb6629f87a48597 0x16b433386d7030e) (w 0x34c393828b051e 0x4400580150162 0xd6423287be8883 0x30ec28886830eca)) (q (w 0x1c5c2e285cb0362 0x1ea42f084cd117e 0x14fc36a8189030e 0xd9c1b684dd09de) (w 0x118c087842f0dae 0x54306860f0776 0x148c3e580110016 0x98402a8aae821f)))) (q (q (q (w 0x2d8c0ac872901e2 0x1b5438b89130f0a 0xa7c16082bd061e 0x5ec1018ba10bc2) (w 0x10b4165820d02ee 0xc3e00580150022 0x1dc436b859b05b1 0x43c2d6830f0e4e)) (q (w 0x1bd444686fd0882 0x1c6c35586890cc6 0x1bbc35087250e3a 0x5dc29184470bd2) (w 0x5421687d10596 0x1c9a087c0110016 0x183c2d6830f0b36 0x10bc03784630daa))) (q (q (w 0x1b5c20e86a1179a 0x1c9433186890d56 0x30042f4871d111a 0x14140be81771286) (w 0x4421687d10596 0x4c216cc00b002a 0x55c3b387bf090a 0x1ca41e4814b02a6)) (q (w 0x7cc12b826b0f5e 0xc2c2cd87a500de 0x5e4101830f0e4e 0x1aac20e86a1041a) (w 0xb6439286630d12 0xb2c2828c010bd2 0x250c36b842d0fa2 0x2c00a817d02ee))))) (q (q (q (q (w 0xafc48442038022 0x61c13887a50e2e 0x836008800b002a 0x1d9432c85890f7d) (w 0x6cc0c48ab504f2 0x172c36a87171876 0x22fc16082bd0b8a 0x8343d48ba10bc2)) (q (w 0x80c2d6860f08c6 0xdb453984ef0aaa 0x223437e82d906ce 0x17a438e871b0dea) (w 0x1a8436b8c0109ba 0x5dc0bd841d1286 0x14143e587b102fa 0x5421687d10596))) (q (q (w 0x1bac08780110016 0xa2c106828e82f7 0x30042f487250cc6 0x1d1c4a187270dae) (w 0x2c422386ef0d42 0x5f40bb810f02f6 0x10b43e882cb0a0a 0x43e008800b002a)) (q (w 0x1c5c0bdc4cd0f51 0x14fc36a86c911d6 0x1dc421786d706ce 0x22344b1844108c6) (w 0x1c9438e86630dea 0x111c2f486ef0d42 0x10b43e881770a46 0x80e00580150022)))) (q (q (q (w 0x6cc38b829502f5 0x198c36b86d50d92 0xeec38d86fd0e4a 0x1c74446860d12c6) (w 0x17b42828c010bd2 0x10b43e8841d0d42 0x5ee00580150022 0xafc12b8a530e2d)) (q (w 0x5ec037890903e6 0x30042f487250d6e 0x5dc20e89430d42 0x1f44282817d02f2) (w 0x2c00a8011085a 0x43c3ea86eb0406 0x15c4254410f8596 0x2d405d800482f3))) (q (q (w 0xf4c47140b584e2 0x5408787148177 0x274a005c0110016 0x11428640118902) (w 0x223430940458a1e 0x5ee242842e821f 0x1bc20bec47709a5 0xbac55f42038aa6)) (q (w 0x8a44e3420d84e2 0xb2e0a788c4852b 0xd420dac6450369 0x34421942d992b6) (w 0x30406787148617 0xd660698b00861f 0xf4e02e80670e29 0x1adc26e81d5069d)))))))) (q (q (q (q (q (q (q (w 0xd3e38d86fd0e4a 0x2b2202dc05b1671 0x223453d442d870e 0x22344cb859a8883) (w 0x23fc220446591fe 0x9840a783528883 0xfd42008a5a8953 0x77c1c180568803)) (q (w 0x1fbc5fc81ad0a22 0x15e439883910f2 0x6b61b98b230f69 0x16ba1c1c0391815) (w 0x57c07880990186 0x1436175896e8133 0x3ca288c5830741 0x3e22c4c0f70b2a))) (q (q (w 0x5842c480d10056 0x28bc138850c8b13 0x148c38145959036 0x118c220871d0bd2) (w 0x5fc01580390706 0x123c23f800c8073 0x166e26e86f6891f 0x284a2d7c5e11595)) (q (w 0x1214583461389be 0x2a140618b4c8cb3 0xd34189841b1392 0x2382333c81b057e) (w 0x3d40bf80b1051e 0xafc33386b311fe 0x199e037884b1036 0x2d6c231880b0fa5)))) (q (q (q (w 0x16b40cc81970c1e 0x1acc5308807111a 0xfc407085951462 0xbc40bf87d50f42) (w 0x65e151802110fa 0x1c4c41b880b16b5 0x1c743e285e90186 0x201c4ac803911fe)) (q (w 0x65c2c481610582 0x1124432806f0cce 0x8443e82f102fe 0x1c4a01cc84b10b2) (w 0x1b7c596883700be 0xfc603680a0832f 0x95c130876102d2 0x65c340899f0f5e))) (q (q (w 0x21922cac7ef0806 0x21f417885950892 0x212c42c80390042 0x165632685e88073) (w 0x33422482a510c9 0xe43c0884b10b2 0x19640b28294854b 0x3342248865090a)) (q (w 0xe43c082a5052b 0x216201cc84b10b2 0x20a14ac84b052a 0x27c04d82210062) (w 0x11dc52d84010116 0x21456740318902 0x34c389876f0342 0xc41c180f10186))))) (q (q (q (q (w 0x1d843d0886500da 0x1e040a9814d02aa 0xe40a5884b052a 0x69c1e186c0852b) (w 0xb0404c822b0106 0xc42c4838303da 0x1d843d0886500d6 0x1e040a9814d02aa)) (q (w 0x52c07840318296 0xc601880cd0133 0x69e09688ab0261 0x53c43285890f41) (w 0x7bc035876102ae 0x212c01c82950062 0xbc40a983528063 0xf7c1cb85a08073))) (q (q (w 0x12c40a38c1104a6 0x88c1188111067a 0x296c09182cd0402 0x12142408477053e) (w 0x105c2d78baf04fe 0xaf45c887130fa6 0xc43ea80f301e2 0x48e42585e10042)) (q (w 0x1ebc0f7c1970d01 0x1e043b082f104c2 0x1fbc0a5816502d2 0x289214ac02110fa) (w 0x1fbc130815303de 0x65c34085e883df 0x22340188770832f 0x21f417581970e3a)))) (q (q (q (w 0xa5409188070042 0x7ac3fa42a59096 0xa94436868108ca 0x1fbc091880705d6) (w 0x65c38e829510fa 0x2a32091c84b0042 0x15c18981eb8bce 0x9d440d82590696)) (q (w 0x61413785b104e6 0x2e1401d81ef0fd6 0x1c4c3c0828f0516 0x30c066877d05d6) (w 0x1bf409180b111c2 0x1c6c35b86890cc6 0x8443e81970e4a 0x1fbc425883910f2))) (q (q (w 0x2c434c405790b2 0xdd4185412385d6 0x9ce2248858832f 0x5ea13ac47f0861) (w 0x1214268417b819a 0x105c0638430852b 0xf5c31740c78bc2 0x10444b83030622)) (q (w 0x11cc35880230166 0xd342868971157e 0x17b4138893d1322 0x2daa152c2f1063e) (w 0x1b438142cd829e 0xc2e3238a708607 0xfdc08e834f01f9 0x28cc0dc86b70ce6)))))) (q (q (q (q (q (w 0x1e2426e87250ed6 0x17a403880b1024a 0x10bc0a584b30ffa 0x236458e8539079e) (w 0x20143eb848106da 0x111c0ca8ab70fee 0x15bc1da88010fe6 0x15e43ff85a70a46)) (q (w 0x124a038c3ff0b46 0x273a07ec3a5075a 0x47622983db077e 0x2dca092c8d10861) (w 0x1a9c19541b986f2 0xd3e192893e867b 0xb2a1bcc1690821 0x19d435842cb84c2))) (q (q (w 0x1aac38085ee8787 0xfcc1ff89ce87b7 0x1d041ed873c87bf 0xfec57a43db8c5e) (w 0x10461b9817a8803 0x28cc2c4c1530f5d 0x157c42345af8ed6 0xe561ca842e8bdf)) (q (w 0x1fea326ca09100d 0x28cc51846598892 0x1a6622487f88ccf 0x1fec26484cb1621) (w 0x18ba08ec11d0d32 0x7fc4b144c9863e 0x1a9e5368adc8d43 0x1636312858d0c41)))) (q (q (q (w 0x2bea168c49d05a1 0x30c39346c580d2 0xdc403e83ce8d9f 0x135c08e84d280fb) (w 0x114405381fc86e3 0x7f6333876a814f 0x11463b588d111e5 0x273a333c0cd122d)) (q (w 0x79427c46eb8902 0x1bb63218ad483cb 0x1baa0b3c16709a1 0xc7c10f46eb88ee) (w 0x17c1c5854e8de3 0xb241118c188a9f 0x16ec2db8aa08447 0x16e1fe805a8def))) (q (q (w 0x40c15d804d0281 0x5bc3b9404d8502 0x21240a0c83f0207 0x218c208877e87fb) (w 0x10461fe802110d6 0x1bee52384ad135d 0x1fb44a781871009 0x138c50780e107f2)) (q (w 0x133440c43f98f3e 0x1fb40c38913100a 0xfe4221837f13c6 0x262444585a909de) (w 0x1bd431388971356 0x1c9438e871b0d56 0x134424b8a6509c6 0x843cf83250806))))) (q (q (q (q (w 0x191c43e86fb0bd2 0x2364268836706da 0x100c0b28485086a 0xff401088630efe) (w 0x19521fcc4470822 0x19c21fec321062e 0x2512208c5e70716 0x94415d44ef8832)) (q (w 0x2a62f381c90152 0x284c1f18a03002d 0x94620c85df09be 0x9ec16482af0535) (w 0xf1c59d80168593 0xa44313c4ff09f6 0x137c2f380ad13ee 0x106420b85cb0bbe))) (q (q (w 0xb241288518815b 0x137c2f380ab015a 0xa4c31340ab8bbe 0x180c169865b13ee) (w 0x179c05585d5135a 0x2ae2ef827b09be 0xa7a056c2f10ee5 0x67427d82310182)) (q (w 0x9ec26f81c90422 0x94605580150bbe 0x844149856109f5 0x177c13d80a9056e) (w 0x137c12880ab002a 0x8c414f40a98bce 0xa462ef819d09f6 0x2a41488ba90421)))) (q (q (q (w 0x179c00a80ab04a2 0x104200ac27b09be 0x112439040a989be 0x1bbc22387148157) (w 0x2cac00a80a904a3 0x177c58140a989be 0x13fc1bd835e8523 0x145c0e58361033e)) (q (w 0x542ef84df0a32 0xa4e2f380a90016 0xd8427c858f0731 0xa4c2088b2b06e6) (w 0x177c26f80a90016 0x1fba00ac52f002a 0x22bc1c040a99412 0x1f82149c27b130a))) (q (q (w 0x1e52164c7df088e 0x13f21bdc759029e 0xdcc2ee853b03ca 0xd6c1ae880283cb) (w 0x15d438486910d16 0x113c11c83bb0432 0x258c4c9889107ae 0x1cd4318862f0696)) (q (w 0x23fc33188970d66 0xbac2f686070d2e 0xf5c227894a86bb 0xd2c318862f0472) (w 0x1c6c44b87250d6e 0x264c1dd86071122 0x223417589630bda 0x43405743818e3a))))))) (q (q (q (q (q (q (w 0xd7c50d84170186 0x194a27ec37506da 0x7bc2f689631132 0x94c28b85c91052) (w 0x118c1578397028e 0x291c5cd87ed01e2 0x14145ae81610962 0xe1c1e881cb0bce)) (q (w 0xdd426687d705d2 0x70c5b1874b06e6 0x10bc2a580fc83df 0xeaa129c115070e) (w 0xeaa266c0c301a2 0x1da4078899d00d2 0x94c266878711ee 0x94e3f08021099a))) (q (q (w 0x13fe23b84811435 0x13fc2bac4490fc5 0x2674562458f885e 0x1e1c47b876901e2) (w 0xa0c27e45cb9452 0x1e1c2c7837506be 0x202c2ba44fd9452 0x1f8439784fd0fc2)) (q (w 0x21ea2c7c00b0fbe 0xac40fb85d58502 0x192c15f806f14c6 0x98401c45378a6e) (w 0x17844e581e88c4f 0x2dd409d82b083d3 0xad209dc1cb0a9e 0x30c14180af0272)))) (q (q (q (w 0x152c0554139882e 0x6dc055c36106be 0x2fcc1758a228ca7 0x52c09c83130f12) (w 0x30c14180f3056a 0x1e22001c0030dbe 0x52c137827b0246 0x27ac09d82b101ea)) (q (w 0x194c0e5805f16ea 0xe0e985e70006 0x48e291861317e5 0x14cc15d85d10821) (w 0x72c2f38a230626 0x100c2248bd88273 0x4e42918bcb0c26 0x4e60e5838b03a6))) (q (q (w 0x7ac09e813f08c1 0x17442e783bd006e 0x146c309839d0b92 0x72c1c584111796) (w 0x153c299803780be 0x4ee02f814b01e2 0xea45e5852f0f2d 0x1e543a28663080a)) (q (w 0x17a40aa81530e4a 0x4ec3c481230ec6 0x52c07880b1019a 0x72c1c581d30272) (w 0x11443c4412380be 0x48c09cc2f105d6 0xcdc4e2412380be 0x258c30786810bd6))))) (q (q (q (q (w 0x291c1b680168277 0x2f6409d8463085e 0x299436b80c30dae 0x2f640b0813b08c6) (w 0xce209dcbdf05d6 0x2f6409d813f82c2 0x24342f484490a56 0x74c35986b5111a)) (q (w 0x17c406188d48277 0x7ae5328a470dae 0x17c43138c110eb5 0x7ac24284810ef2) (w 0x1a439441eb8672 0x3344ce80f116c6 0x26740348726856b 0x4e61758a330272))) (q (q (w 0xd84390835f0a95 0xad4078815700d2 0x55e0a580cd133a 0xad600c81530e51) (w 0x1dac29581870b29 0xef613081530ef2 0x198c232811b0751 0x1c9438e83450276)) (q (w 0x61c2f485950806 0x1d6c2a387430a56 0xad436f83bd0eb2 0x154034806d017a) (w 0x27fc51b411b857a 0xd841d383b102aa 0x30c06884cd0032 0x52c0ab811b01e2)))) (q (q (q (w 0x14cc1ce411b8bce 0x1a020abc36106be 0xc4c19b8a23127e 0x16ec55280910292) (w 0x114c22b84331206 0x14cc1d08583082a 0x3445b1837503a6 0x3f4048ca6508c6)) (q (w 0x34453280f102c2 0x107409981390c0e 0xad61b68b6c81fb 0x16ec2998b3b002e) (w 0x3c408681611522 0x105c0618283015e 0x179c30380fd02ae 0x12e42ca40fd8016))) (q (q (w 0x55e0e987f91402 0x4e408d813b06a5 0x107400585e703d2 0x8cc12b81570266) (w 0x10bc1e683bf0796 0x17c02a80f306da 0x1a40e986df034a 0x7a44ce830d01e2)) (q (w 0x42c10886070bce 0xa0c1998417015e 0x9842c441578016 0x74c3ba84b90eae) (w 0x15c29586a0834b 0x2a44323846303d6 0x25d4157813b124e 0x15ec39783ef0b76)))))) (q (q (q (q (q (w 0x14cc0ab80171676 0xc08d80fd01da 0x4340858211034a 0x267409c8b630666) (w 0x1b7c0618283015e 0x181c004800f082e 0x10740e981e90266 0xe72004c00b0bce)) (q (w 0xdd40348091070e 0x46c00485330156 0xc0f481230272 0x2c2f3841d0266) (w 0x3c40ac81a48007 0x3440348b63001f 0x3a02bc7f905d6 0x17c2a785f5006e))) (q (q (w 0xbac29980570e2a 0x179c0f480030ff2 0xb72001c0090016 0x1a4476837702b2) (w 0x13e411681a101a2 0x137c2978c1506e6 0x74c00180098bba 0x2c2f381e90c0e)) (q (w 0x3e0e185368007 0x7bc08f80731149 0xc8c18c82130ce6 0x258c49f82110e6a) (w 0x118c3f780fb0216 0x2a443238153015e 0x21bc3a586d50862 0x14cc2dd85d10b9e)))) (q (q (q (w 0xfbc5b1811506ea 0xeb41298b3b0af6 0x13f451485cb074a 0x1f840e481cb05d6) (w 0x1fa42c780090fae 0x179c0f48003001e 0x3ac0998607083a 0x117c35140038016)) (q (w 0xeec4a440098b5a 0x17b4350860d1702 0x1adc2f6860f089e 0x225c38e888d0e4a) (w 0x15441eb85e90e36 0x90c34340378cfe 0x183202bc30b1686 0x1ce177834b0432))) (q (q (w 0x258a048c14d1189 0xc7c178834b1152 0x3b62418c128157 0x100207dc4ab0369) (w 0x2c2da40fd8a72 0x46e2a28a9e8217 0x66a08fc64913f9 0x2a5c14941238a4e)) (q (w 0x4ee2ee82548273 0x2d20abc5270b0d 0x14943cb40b581d6 0x1494435419b8f32) (w 0x100c18541a590e2 0x7261e481a6836b 0x13420e5c36f0bdd 0x28f20f4c4bd0f9a))))) (q (q (q (q (w 0x20720f5c6470bfe 0xcbc50641ef8506 0x5d619781748433 0xcba10cc5e50431) (w 0x14ac3f642338016 0x2494437425390d6 0x1a1c120851884ab 0xfaa149c5e30b92)) (q (w 0x80419a42dd87e6 0xcce29487ae861b 0x217219ac6471241 0x224a1a2c85b11d6) (w 0x111c42043778786 0xf3a1e1c84f077b 0x2dba03fc07f0ace 0x1ec02d43c98a5e))) (q (q (w 0x10063248b0c80b7 0x154c44b8a3f0b41 0x288c4be86b10a46 0x207a202c5ed069a) (w 0x54c5b540c5818a 0x111c010884288a3 0x185c449445f90a2 0x843ef44fd864a)) (q (w 0x12b40be45378fda 0x153e138897082fb 0x21ba050c3cd0141 0xf36271851f0ade) (w 0x11822c1c8610e05 0x87a2c3c10508f6 0x11a10fc5e9121e 0x9a023c6ab0d6e)))) (q (q (q (w 0x1a42a6402795b6 0x17fc25a863a8a9b 0xf3e23183ce8b13 0x1c2c20a80351205) (w 0xe741f7838b135e 0x305436f854d0742 0x21242ee81cb06e6 0x1fb42948871088e)) (q (w 0xd642b852304a6 0x1d7c129c1691271 0x1fb418e891108a2 0x2d8a2a6c67b006a) (w 0x2444228458f81a6 0x121443e877f063e 0x1f442018927066a 0x19ec2c7875f02c2))) (q (q (w 0x34c16080350fda 0x11dc45f44518bc2 0x34c46a458f882a 0x1f9c57045958902) (w 0x10bc2f08ba1130a 0x16d645f85d301a6 0x1e7c16080d30a99 0xfe42da845188a2)) (q (w 0x16d4160803510ae 0x90c13643f990c6 0x169427a856c8a9b 0xcec219854d0b46) (w 0x15fc0b9863d111e 0x10ce1f98647095e 0xfe424284510efd 0xa8c21943f990c6))))))))) (q (q (q (q (q (q (q (q (w 0x16544d785e101a6 0x4e2219c1330b1e 0x178421988190bca 0x10ce1fc886301a6) (w 0xfe443180d31735 0x1144219879e88a3 0xfe61fc8a888867 0xc9427ac9110599)) (q (w 0x21f41fc81690ebe 0x218c3f680350866 0x34c3f384510f3e 0xd42248856806b) (w 0x21242238856806b 0x13d201ac03507f3 0x13745924433863a 0x100c19a44518a4a))) (q (q (w 0x153634c87fa89eb 0x4741ca45b589ea 0x1fec4ad821e872b 0x6cc1e686570c8e) (w 0x60c37287f31002 0x9343ff89150312 0x60e3eb81950546 0x1a2416681af03bd)) (q (w 0x9842f487250d6e 0x60c3f885b50f12 0xe442db85bb0b7e 0x10c41b3836d072e) (w 0x151c02a87f9085e 0x2f7c3fe80a30fae 0x30c1ca806f0dbe 0x1a402f8727082e)))) (q (q (q (w 0x121432c40a38fee 0x65440282610b5e 0x2f7c3eb85470ff2 0x1a402f87270dbe) (w 0x28e051806f0fee 0x191c008895706e1 0x62613083328307 0x272429987d70ffe)) (q (w 0x1fdc051836d0742 0x273c22388051466 0x12ac25787f9032a 0x1d340b2814b098e) (w 0x15a0d7c7fb02d2 0x7ac31e83df12ea 0x15e32387a90af2 0x28e3fb80a3106d))) (q (q (w 0x148c02b8bff081a 0x9363238b1c8367 0x6b62428b210359 0x842199c38b1585) (w 0xcb415d804d038e 0x9a4132404d8976 0x99623880aa838f 0x2d3a1b8c6c10fad)) (q (w 0x151c6104395863e 0xb2c2a8874d0a46 0x111c3fb84a5064a 0xf360018788872f) (w 0x6544028807072e 0x1fec3fc84470fee 0x151e32687f8872f 0xf322d7c4630d41))))) (q (q (q (q (w 0x17a438d88970a8e 0x20140e9839717be 0xe5e34c8413032a 0x1f5c007c7a9001d) (w 0x6bc31e4397872e 0x1a643fd86470306 0xf361cb85790826 0x1adc16681730e99)) (q (w 0x15c29185e90e4a 0xb343a640578c8e 0x1c9403886b704d2 0x148c4e785e90ace) (w 0xf7c02b8975095e 0x1fe42bc81eb0c8e 0xcdc3c487d70a9a 0x3c1e683130466))) (q (q (w 0x27240d0400f872e 0x11741b78b2d05c6 0x2c4c12a40578a72 0xdc45ff407186fe) (w 0x1ffc20185e90a52 0x9a620687f7001e 0x1ed40f284630405 0x1ffc2948bff0fae)) (q (w 0x7960ca8805001e 0x13744fa81e10da1 0x78638d86fd0e3a 0x6b4101c4630d19) (w 0x7843fe85390f6a 0x22340f2843f155a 0x28243c486fd0e3a 0x18bc1898acd0ff2)))) (q (q (q (w 0x1ffc134871b112e 0x65440285ed001e 0x13420d6c40d0fee 0x125c0b082950406) (w 0x201450487890572 0x1ff20f0c7f9032a 0x11cc3da89950726 0x28cc4b1846308d2)) (q (w 0x17b43f988010ed6 0x1320f2c195100a 0xdb402d85bf00fe 0x4dc39386611176) (w 0x57459082950672 0x18ac0f28485133a 0x15c420181e10626 0x28243c481ad0ae6))) (q (q (w 0x1c7438d888d112e 0x18a43ff87a904d2 0x1fdc0ca88050ff2 0x492026c00f081a) (w 0x1342db876b090a 0x10343fb86990ff6 0x1342db88ba80b7 0x10343fb86990ff6)) (q (w 0x1343308b34809b 0xbc44b1846302c2 0x225c504878900b6 0x9a438e871b111a) (w 0x20143fc86990ff6 0x6243eb404d832a 0x1bac51987c90a7e 0x9340a581650e9a)))))) (q (q (q (q (q (w 0x191c0c181730146 0x60c0d788050fee 0x1fdc00787ff032a 0x12f40268807081a) (w 0x100c4df404d8a9a 0x3d202dc52317fe 0x23e448e80d100ce 0x105c15187a90fae)) (q (w 0x28e20687f7009a 0x29941ba811d0735 0x5a4313874c823b 0x199c5c886b70ed6) (w 0x17a439384290e4a 0x1b143eb811d0736 0x1ea41bf805b13c6 0x6544028417001e))) (q (q (w 0x1fdc026841507be 0x784403405b881a 0xaec0b483130306 0x1e0c31381a90e9a) (w 0x20dc33387fd0ed6 0x174c2e287a90d8a 0x16c20a83df082e 0x1c7444687250d6e)) (q (w 0x17a438d88970dfa 0x3c3ff80a30a52 0x1fdc0268195100a 0x1952007c54d081a) (w 0x60c2a6404d8636 0x654402405b8826 0x5943c481b303fa 0x1fc402d8161035e)))) (q (q (q (w 0x16e2a684bd001e 0x12944028a3306ed 0x1e243fc819501c2 0x1fc40a5816102ca) (w 0x16c403800f0a9a 0xae424b8b348147 0xd3423186b1112e 0x1fc418f854d1322)) (q (w 0x28cc02d8807001e 0x1dc36780f0823b 0x2142a68339139e 0x1ac39984130116) (w 0x1e243a6840912ca 0x153408e814d02a6 0x23443e240778ed6 0x1dc08a87f9088e))) (q (q (w 0x1de0518195100a 0x1b7c596880b0e4d 0x17a42948bdf0ffe 0x782051c7d70a9a) (w 0x1fc418f854d0806 0x1c6c4468897001e 0x1dc20980a30e3a 0x59a007c05b100e)) (q (w 0x112c426405b890a 0x28e324891880ef 0x18f408ec2230b45 0x2aa4257857f07e6) (w 0x15744ee8479090e 0x4962fc87bb176e 0x4762b1811d0c45 0x2e409bc2f71709))))) (q (q (q (q (w 0x131c262811c82cf 0x15e41628b431552 0x17e43dd83c503d6 0xba445c828a823b) (w 0x2aa20c1c0b904e2 0x182a0c4c479090e 0x12bc5544195876e 0x241ed41ad8956)) (q (w 0xa42004c31f0362 0xef20d7c4df0a5a 0xaf409c41b38042 0xca0f0c5bd0b8a) (w 0x2afc01180db01be 0x12b425885f08067 0x12c04a83ea83cb 0x794222885a8097))) (q (q (w 0x1ec427820f1082 0xa1409589da812b 0x84436b86031256 0x22c04480850be2) (w 0x1d403d80790f86 0x2540ad8147012a 0x27c1ec80528257 0xee412482430096)) (q (w 0x1f0c198832d0422 0x12c10489608097 0x12e3e18331065a 0x12c2f881050285) (w 0x4ac04a807b02b6 0x4040a1404b80f2 0x1d40ad804b0dae 0x4a4230404b812a)))) (q (q (q (w 0x106416982cf015e 0x4f42f882110dae 0x12c0458089010a 0x1ec03a80950256) (w 0x2562025c7c300f2 0x2e82023c663008e 0x2272029c27b057a 0x17b4302407581aa)) (q (w 0x216256858680f3 0x22617b84711269 0x120446a409582ce 0x4a60ff81e681ab) (w 0xe1c2a5412b85ee 0x135c22984d8827b 0x51e223884a8287 0x111c3b9415b90b2))) (q (q (w 0x12415841678eea 0x7fe100856c83fb 0x80e42884471085 0x79c104c21d051d) (w 0xe0c1b1420f85ea 0x31e2f08431018e 0x213a134c67d1099 0x291c4bb41b38366)) (q (w 0xae627780168523 0x69a15dc5ad1325 0x53c3a742cf82ba 0xb8e066835485a7) (w 0x1a5201dc03b075d 0xaec145433985de 0x61c47f86cc8577 0xdc6231846486ab))))))) (q (q (q (q (q (q (w 0x24c44b1438386aa 0xe6e2018582872f 0x123a0ffc1ff0b41 0x1d459085cf1676) (w 0xebe138896a80eb 0x2192118c2310ad9 0x8d40c6427384e6 0x38c0118656846b)) (q (w 0xa241458b3712b6 0x198c4ae82ab0d06 0x9c4151808d0d56 0x2d602080b481c7) (w 0x258c39a86ab16f6 0xbac18f84c10d36 0xaa405a82a68557 0x22dc2ac40b584e2))) (q (q (w 0x252c38381fb04b2 0x113c1dd83d70d96 0x224430683110c5e 0x11c39a874112c6) (w 0x9c4151808d0bda 0x105413a41fb85d6 0x7ee18f81fa84eb 0x7ea1dbc9df13f1)) (q (w 0x12443ba41fb8c0e 0xece00683b28773 0x1dd21deca870fd9 0x89404143cd85e2) (w 0xeca04dc09f0136 0xa1415c42258026 0x83618e820c850b 0xa944b181170515)))) (q (q (q (w 0x312152c2f104e2 0xc7c4b840c5890a 0xc5402642b984e2 0x8ee11d838c809b) (w 0x24da1d9ca89001d 0x123c53243db819a 0x136425784fe87bf 0x12ac269440d89ae)) (q (w 0x10341f984ff1436 0x2bc36a44138022 0x16f42df805f020a 0xdb449380f11436) (w 0x1e945328435019a 0x10a62238536820b 0x1f8c0b084ff1669 0x28a401d87e4887f))) (q (q (w 0xef400780570162 0x4142ca80d50006 0x1c9407383230cc6 0x1fbc50d85510bd2) (w 0x10fc24b84b3095a 0x1fb427f87e90fb6 0xee3f181611852 0x4ec47d838b17e9)) (q (w 0x10bc51480d300be 0x4ea02bc52306da 0x14cc0da40e786e6 0x6d645f800e8277) (w 0xc8e3b483bd1461 0x3a21fc14b16e9 0x1b8c31c40d781ae 0x32c00744458b02))))) (q (q (q (q (w 0x9fe13f800e8197 0xb6c1de85630801 0x9bc5c3855a889f 0x239c07480d488c3) (w 0x138c4a7800f08c2 0x2c44d088dc88c3 0x1f942ac81b90c1a 0x198c446870508c2)) (q (w 0x97c392871d07fa 0x288c3d785e90626 0x1fa420683790e96 0x28c43ec83ff076a) (w 0x289c3f786470ed2 0x3a0dcc7df089e 0xa7400741938326 0xa86150800e853b))) (q (q (w 0x3a14dc29b001d 0xa7c00740d381a6 0xa5e14b800e853f 0x3a060c0c1001d) (w 0x176c00740cf819e 0xff62f0800e876b 0x3a206c5df001d 0xaf400742c18582)) (q (w 0x9ee13d800e857b 0x3a184c2870611 0xbec007427d84fa 0xbf617e800e85f7) (w 0x3a0ccc199001d 0x67c007419d833a 0xb0e14382c2833f 0x3a0d0c2870341)))) (q (q (q (w 0x25fc0074305860a 0xc06180800e889f 0x3a230c9e1001d 0x26140074227844e) (w 0x123e4d8800e88f3 0x3a260c889001d 0x274400744c58e7e 0x134e4f2800e898f)) (q (w 0x3a26cca57001d 0x29f400744ef8fa6 0x151e3ee800e8a6f 0x3a2a5caa7001d) (w 0x44c007454d913e 0x156e5a0800e8227 0x3a2c0cb17001d 0x1be400745838e8e))) (q (q (w 0x16d632d800e8b0f 0x3a1abc357001d 0x19dc00740d981b2 0x176e477800e8b97) (w 0x3a2efc9f3001d 0x292c00745e18cda 0x17d6524800e8bdf 0x3a301c8d3001d)) (q (w 0xa1c2b546059772 0xa6614c800e8ad7 0x3a0eec1dd001d 0x1154007460b8c22) (w 0x18461438b4888ab 0x69a1acc359001d 0x4e400741a7850e 0x72614381c88273)))))) (q (q (q (q (q (w 0x3a00ac015001d 0xd4007458f8b1e 0x14e029800e806b 0x3a187c30f001d) (w 0x31c00741e183c2 0xb3e14382ce818f 0x3a2cac595001d 0x295400741af835e)) (q (w 0x39e14380e6801f 0xc3a106c0e10419 0xa1e07980f700be 0x1e421e4c4df0791) (w 0x1e4a309c021088e 0xa7a311c791088e 0xce213ec27d05f6 0xaf415042fb85c2))) (q (q (w 0x23fc44682ba8673 0x25f4274850c8c57 0xbac2f6831f04e2 0xd7e005835e8c9b) (w 0x209c472465386ea 0x17a432e871c8caf 0x2a8a32dc2f70cb3 0x11a40bc46618bda)) (q (w 0x5e6350867f0aa2 0xbc40bc84730d41 0xa9c2d882f882f3 0x1c9438d86ab0dfa) (w 0x16dc2e3829c854f 0xa9e0d882a68cdb 0x1bf41898ab10a25 0x13e2289c71b054e)))) (q (q (q (w 0x13e61b7855f0a72 0x19c613882e9157d 0xbac17483b910ad 0x264c1dd85588773) (w 0x1dd22acc2eb0c1e 0x23344d4467385d2 0xe5c14546779102 0x11ac13882eb0556)) (q (w 0xe5e175892e8557 0x167a150c3130541 0x1dd2111c98f0446 0x4de05880cd026e) (w 0x1b7c48186c501e9 0x2132235c0d30f76 0x1d4c12b844b0c9e 0xf3442c814d10ae))) (q (q (w 0x32c29484c50eea 0x113c14d8851033a 0x10343dd827b002a 0x67616d846b107a) (w 0x2dc2262c64f1109 0x131442b83cd0196 0x95c130875700da 0x9fc14d44c588d6)) (q (w 0x2cb4405830f0e2a 0x24342f4852910a2 0x10341a888850d6a 0x32c07c459f88d6) (w 0x1d5c3ba806d0cf7 0x1a060a5814f029a 0x6742cf831d101d 0x215a0cec68105b6))))) (q (q (q (q (w 0xf4c14c80cb079a 0xa6616d855b06ae 0xa643f084c50339 0x11ac4508884833b) (w 0xc3c02f819d0f26 0x1c5402f80f4833b 0xa5c14d819f04fe 0x67616d840d033a)) (q (w 0x221407a88e9061d 0xd5c1e9819908d6 0x1e4c0af8286833f 0xd34130831d0eae) (w 0x67c3f0819d06a6 0xa5e0a5828682bf 0x2ca442b415f82be 0x216420c82650b6a))) (q (q (w 0x6a439788311552 0x15414e817f03b2 0x1dd407a827f04c2 0x72c18787150eae) (w 0x202c596816902ca 0x14a4442828710a2 0x1ad448686850bd2 0x11ac41e840d02be)) (q (w 0xd4a02ac19f0fc2 0x1c9435b8261052e 0xc3c079415f8bd2 0x14a40af875700b2) (w 0x154407801510a2 0x7660ce819f0fc2 0xa1e1d283f50135 0x1da0ecc1d901ed)))) (q (q (q (w 0x57c3ab81d902d2 0x203c00a88510a52 0x6740cf87e100aa 0x39200ac46b107a) (w 0x1a8c156804304f2 0x19bc0d88529054e 0x1c94355868f0236 0x12e42f44055863e)) (q (w 0x396066890280ef 0x1fbc21482eb0d41 0x1b14419415f8fc2 0x39a0cec6df0016) (w 0xfbc11240e78a72 0x10540ce819f877e 0x11b432e41d98dbe 0x764073429785ee))) (q (q (w 0xf041ec822481cf 0x177429e88b5073a 0x1b1420a85cf06e6 0x39c0ce86df0016) (w 0x39c0cf811281cf 0x39e36f8415033a 0x21343ba829710ad 0x6762978b8e8227)) (q (w 0xe841cc805f06c1 0x7664678774833f 0x76422488cf0eed 0x7dc0fa825702fe) (w 0x8ec189814b01d2 0x832074c0b10292 0x1d643ca881102a6 0x52642683490eee)))))))) (q (q (q (q (q (q (w 0xee43c986b31101 0x112444187750226 0x138c04b80e90292 0x2c40728461083a) (w 0x114c20384031206 0xefc009847d08ae 0x17740cb819f07de 0x39c3da800b0dbe)) (q (w 0x14e41ce804f00a2 0x13e1b9805f033a 0x2144089852915e5 0x1dda04bc4490fc2) (w 0x25c5fb83490cb6 0x4c0ce847d009e 0x39420e84e300be 0xefc23189030162))) (q (q (w 0x67c1f784030f6a 0x1b7c2ee81970a72 0xdcc07384610016 0x124c037856a809f) (w 0xd841d88365073a 0x67c1df8403009e 0x3943da81970a72 0x2c36f80e708c2)) (q (w 0x9a2027c3730bba 0x105411240978906 0x170c55540e5882e 0xcbc31c40e7896e) (w 0x18645f484c081d3 0x52620182948227 0x26a0cec04f17e9 0x3340688059010e)))) (q (q (q (w 0xe943d284cd02d2 0x166426b409b87ea 0xb441a802f07c2 0x5a41fa8287013e) (w 0xb5c003402d80da 0x23e4088815f040a 0x105c14180f3015e 0x1f641d687a50756)) (q (w 0x1f8401087870646 0x21c268846316be 0xb41f383e90116 0x1e0b4809b07ea) (w 0xd0425780a90f0d 0x5a4003848500b6 0x10a42f4871b112e 0x2d2a003c3f50fc2))) (q (q (w 0x11a4515402d8c8e 0xb43f786a108e6 0xe41a6825f0626 0x1f6c3f483bd02a6) (w 0x1adc010876907a2 0x1f8421485e90e4a 0x2d12003c0070e96 0x26ac3c384b102ba)) (q (w 0x1d943f7402f8bda 0x225c0038485005e 0x1f8421485e90e36 0xbac47c83b2800f) (w 0x53c0d4834d0656 0x146c35b86ab064a 0xf840ce87410f0e 0x2d1401784b107ca))))) (q (q (q (q (w 0x10a40b287650fde 0x121400385230fc2 0xbc0668b3e805f 0x95c202402f822a) (w 0x1e1a01cc091064a 0x10a40a5803902c2 0x1e1c0a6803880b7 0xef402d84d10962)) (q (w 0x10a41f987650fde 0xbc3b487e10042 0x23c00181cc80b7 0x130c4f682dd0f0e) (w 0x1f2412a80490fde 0x4f44ff872f077a 0x10a4010804f070e 0x118c01785230fc2))) (q (q (w 0x6742bd83f300b6 0x1b40e44007800e 0x4b409780f1045e 0x41425d845b0b1e) (w 0x3340bd816509a2 0x13fc3f080210806 0xe2017c629000e 0x1f84214814d0806)) (q (w 0x4fc3c340398ed2 0x1f8401083bd0072 0x15c01d405b805e 0x13fc25e805b1436) (w 0xef401c8787000e 0x100c01787e10042 0x33402b81b8805f 0x12ac3c38a1b01aa)))) (q (q (q (w 0x104c0a5824d0966 0x107401787ef0c8e 0x1c27f87e10852 0x127419340078aea) (w 0x1e00387e0805f 0xe618e80e10ce1 0xee50483251459 0xe8a003c0070591)) (q (w 0x1b8202bc4a1094e 0x11202dc95d0082 0x21e36187090aee 0x17ac2d48af90c49) (w 0x16ac04482d48117 0x1a7c36d84270b66 0x23e24389008113 0x6d2048c3dd1739))) (q (q (w 0xe204dc0d303c2 0xc7c1c04039829a 0x2a610982ce813f 0x4163aa84470ead) (w 0x1eec30d81130311 0x17e4322861c8223 0x22605c8088827b 0x57e37681ad0499)) (q (w 0x2cdc17e417b8906 0x8f4597898b15a2 0x262431980410ade 0x225c33a88ff14ee) (w 0x1acc29585250972 0xd345118bed0d62 0x19243dd885305b6 0x117a0cec84f063e)))))) (q (q (q (q (w 0x2aa4228819f9676 0x154c2e085fb06ce 0x10046018621013a 0x2c740a58497033a) (w 0x120c42788d905e6 0x5ec42c86490bb2 0x135a04ec04f101e 0x289c29180a307ca)) (q (w 0xb6c324812510b2 0x135a0bdc18907e6 0xfcc0bd87930962 0x1aea0bdc6490312) (w 0x13e455441b98c92 0x2bc42e485fb0372 0x5ee32485d702f6 0x2bc42e485d709f1))) (q (q (w 0x53c3ab41b98c92 0x47c5d881c70f26 0x17ec2fe81b91552 0x157432487bb15e2) (w 0x2b943c9411f82f6 0x122c0c48775029a 0x47e324817b023e 0x15bc05c8bbb12e1)) (q (w 0x1ac40518111112e 0x289c19288930a46 0x1dd441e81610f26 0x216409384830996) (w 0x52c16d8649024a 0x148c48d4111823e 0x225c317856f144e 0x52c16d88930d62)))) (q (q (q (w 0x17ac42c8325023e 0x1924092811115e2 0x4440b087928223 0xaf44074111823e) (w 0x2b940c4411f802a 0x5ee08886490e72 0x168c291856f0cf1 0x14a40cf41b98b4e)) (q (w 0xc940dc82570ea6 0x1c0bd8793029a 0x17ac3ba83f30216 0x122c0c485c10b92) (w 0x2164088873913ba 0x42e32481250aba 0x95c57f816f0ee9 0x1494216845e8223))) (q (q (w 0x42c42781110a46 0x44620e83f3074a 0x14942d2857b08bd 0x44451d417b8a46) (w 0xf9c571419f8c92 0x1d5c0b48b1102de 0x159429f8007059a 0x1c9435b8325074a)) (q (w 0xfcc088817b0bd2 0x6e6085884f0c92 0x192416681730ead 0x168c1f28ab7000e) (w 0x1c9435b83250372 0xfcc088817b0bd2 0x6e6085884f0c92 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,1040448624193167485),(2,51509329287318229683920250671667920900),(3,1376296),(4,4685968447862754172969),(5,163),(6,119860593524869),(7,9003002017000365203508),(8,1153045213960839328),(9,119860593524871),(10,125906430115892),(11,119860593524883),(12,702641815212294172),(14,10920940888539839766533),(16,16980287575),(19,421967749342211455522458759613479662010372),(20,12349341829),(22,140202833731774),(23,1720444883153936415),(24,139649050722388),(25,13958151613706472358162651153004986389),(26,16912449588),(27,314474552821527721053281304636),(28,391843407708020765),(29,4686035992508430024735),(34,886463599641382996314285588558),(35,15975159623998408925225),(37,8412431456273702166628),(38,1751958533391704108),(39,1876181),(41,117110270623796),(42,4203863351810606888801880052937981225244893214),(43,123315119551120690450546719),(45,1396149973036736519),(48,3578947602616963858461),(50,38085258972469627871150124),(56,487326889838390690202381182843642421502053),(57,14020966716627682312237),(58,9076897089582066278533),(59,206723488219222),(60,4686036004055584063548),(62,8707854109071897763973),(63,8117504253867792375965),(66,9224385467181551575197),(67,7951590967784583843016944327966766),(68,37782326446710080015867933),(69,7221164290312465483973489165377604),(70,1491011),(71,1153060607928934588),(72,9076843046387410673871),(74,4612235504314862706717),(75,139103053717600),(76,9933226017),(77,120960574742580),(78,1139534415078539350),(79,113945944534679554886131765),(80,66800826302577616448790664),(81,9335124485567065891024),(82,3099179117818564100100),(83,2150170652589545835751205056823317),(84,5111724359634686218524970929528877),(85,4686035995256873680925),(86,954848891298807869),(90,767548819398283230912360726549),(93,2150170653798176453410861072367660),(94,85771571437601),(96,10000425012),(98,1099002018432000147),(99,66498779134963013769019444),(100,86321663098964),(101,10537312308),(103,10000310324),(105,14295408692),(106,123709353992340),(107,117108525670452),(108,66498779337645338905329716),(110,1044962121035686024),(113,1072088114281993254781722206246),(114,117112150016204),(115,9408911459111648346271),(116,633902378359595186575514108066),(117,67),(118,1139534415615606868),(125,140204712927451),(126,140752857964720),(127,314473646274736963223181254703),(129,1139534415010627612),(130,14228258832),(133,139103590686806),(135,1878069771338743861),(136,626465669593504995464593448991),(137,5132034007548267252140013348208692),(140,3837341632337058996253),(141,4095636594410358423596),(142,77380661434351573471076438),(143,125899853185076),(144,1076487869727113412),(145,13909308957866978517030),(146,9445881522747860590678),(148,572025879401398332),(149,4686036004056255078429),(155,93095147094406916448116789),(156,9076897063741529686068),(157,140203236532400),(158,9408979022453854183644),(159,1013430326977495199),(160,1139527260400418844),(161,1153045214363517088),(163,139652204838999),(164,1013431976244543645),(171,1072164286016540534145626316841),(173,17047388286),(175,9408979012007419879510),(179,14228357148),(182,140752589652125),(183,16980385949),(184,1139538264174731440),(185,140752589668497),(186,631423775873361286408464285858),(188,172884213733463819398538863880952267128861),(189,77380587444700097972871269),(190,9445746396066267529375),(193,25691961310803129731907613),(196,1139534415615606870),(198,589386673847065438610858651662851745628200),(199,435612606965043339685143058709363996901382),(200,14315123789751604518916),(201,95119098552372),(202,1711436586065436741),(203,134154714497157),(204,125905424130100),(205,1035953269224841246),(206,5132014198390837545255597358112800),(207,626467483646452312050720481311),(208,774711505958502453),(209,1026915284316102788),(210,1135033565236396137),(211,623988277066311086771828523061),(214,1148541615004549206),(215,127008962355252),(217,16980410468),(218,120960574963764),(219,14295695493),(220,626468088109362119365307834399),(227,102266460979345),(229,134155922612429),(230,819750800968704134),(231,1035923583082487942),(232,1035927981732978822),(234,13208337187768711503919),(238,1153060607593242676),(240,116010758864948),(242,8412728730136951906404),(243,1711437685778645052),(244,8302034753246812422172),(245,140203236532443),(247,986388934245384339),(253,4686036000754431860777),(254,855785096552194183),(255,623993719446414914264226988207),(257,15436775526),(259,208915598762037),(260,11363685274753373151252),(261,117108727062673),(262,4612077861835095932959),(263,114859316629765052390809620),(264,102266259734690),(267,7748456757111532191891),(268,9445881505702342918306),(269,58830784634918),(271,468427691721564177),(273,5192928284428498133166724539195554),(275,9445872477611964604468),(280,1135037413527748797),(281,140200551833772),(282,4828255632155160073100154074422081500387541031),(283,11363649242107862032389),(287,1148557008301383839),(294,140202833854684),(295,8302021209459294101648),(296,116558031536260),(297,15100706961),(298,77380550686333686760734917),(306,4686035991408582983709),(308,16980377696),(313,17047486590),(314,1098998719897116820),(317,12282388532),(318,9002853371271070253108),(319,12013690932),(322,74357940935334443680751763),(328,557139516642199178836859674678),(329,631425288912419899384035377314),(330,8302034749398522790045),(333,9002857885867223187508),(334,9002839868169239298100),(335,9002857882567748780084),(336,1107986675684335668),(338,940927521831035338323241902109),(341,38388006895679352244461621),(344,104465954168998),(346,127557644689544),(348,4685743240939995136020),(349,114859316620748507757060116),(350,12416639028),(352,12416524340),(353,101717040758837),(354,1148557008704381135),(355,15237452002731508555814),(357,4686035992507154948113),(358,1441185968370737169),(360,1720444884026662943),(361,819734300642779167),(362,1387155418031472669),(364,122113314174696521050980384),(366,8781663611061588770958),(369,123709353820317),(380,108202698242201285109932073),(381,1842040974185308206),(382,139100906020916),(383,74357202903426512999678006),(384,851275997957562420),(385,127558449922193),(386,139100905775156),(387,9408978992213727133853),(388,851282595698409525),(389,9408884439714115485872),(390,138551150108828),(391,81922609561652),(392,1720444885033271351),(404,468403501056368657),(406,860288145685758111),(407,1148522920622260386),(408,1148522919883980959),(409,1044962121102794887),(410,140202833739935),(412,135252682399796),(413,105015575683230),(414,14130777965446639697951),(415,1148538315798208669),(417,126458804101254),(418,881482829618542753614930550825),(423,4686035995257209094175),(426,1032508491542867359161358131241),(428,959370087072415796),(430,11400659863431501299765),(431,108311694327940),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(437,1824004033674256388),(440,126038670718711153870413865),(443,38386863030896550052356118),(444,140752589652113),(445,1008893187614048289),(446,1026937276964839556),(448,113945944534679554886189109),(449,1032506372676056076587421311017),(450,1468220762757849094),(454,126457663250566),(457,1711436586065633325),(458,11806488217657130016797),(459,4611965271844411719712),(461,9445777924561254482056),(467,923326993851793540),(468,11363649242107258052628),(469,932334193106534532),(471,1387177408398270484),(472,986377388634980484),(474,16980549684),(475,9076843046387410665607),(476,995412621409099829),(481,15302557796),(482,140204712976574),(484,1099005318040682629),(486,85770296279101),(487,8707800064226497757277),(490,212945636062480596847296561156),(493,14295867549),(495,117111814070405),(504,936845490254913676),(507,1441176622521909277),(508,16913170556),(510,16443416628),(514,62870636445900539160920096),(518,16443547700),(520,1044962122311065735),(525,104465886945415),(535,120960574849172),(537,468404600568012817),(538,120960574849181),(539,1130537661654278292),(543,12349136929),(544,15385147558008749203492),(546,77380661420849021664755887),(551,9002857885867558862900),(552,59380540940356),(554,623989487504961895269804441652),(556,5213203264276220065956782671282351),(558,15369609380),(559,16980426854),(560,117112082825268),(562,126035128835757662777286697),(570,2150173130585465956269840052797468),(572,9002839868169843277876),(583,623995531322313147284305641524),(588,139648580722783),(589,38388006873161902185701407),(596,1441184868859109393),(604,125355600715862),(608,1139514621251829812),(611,9002839868168970739764),(612,1720444884832075831),(617,1022420481855488052),(620,1139527817807241268),(624,15436906723),(631,8117526748222268145716),(633,119860996194508),(634,17114603679),(638,4686022485557838610463),(640,1441185969176043549),(641,1071984270166614182),(646,4611965270744698748960),(648,1044954973471834245),(649,7647102322954005687761189808300073),(650,139103322210464),(653,1071984270166769830),(655,13208364209366676987945),(656,10671497237),(667,134698496589876),(672,127558449938628),(675,9408979010355668992052),(676,140203236565127),(677,140204712501300),(678,117112082309172),(679,2287666511357753425940),(680,572025879132880958),(684,114861382656092462492590124),(692,1860056470931300383),(694,1135037413527748780),(704,73751743860435316169031732),(705,81922609545268),(707,9003038029852318007348),(708,9445881518898898518175),(709,4612172464368527114300),(710,9335178535360335151292),(711,123709756710964),(712,14228570166),(714,123709353992244),(717,468430992873914404),(727,995365345026703420),(730,945840594076459060),(741,101165808377908),(742,1153060607929049247),(746,860288146155643045),(749,1153060607123234868),(751,135252212572212),(752,139100503121972),(759,77078356052853981348880436),(760,1026940575633997924),(762,77075441242078467832651828),(763,77078356151936474907369655),(768,9408947493956987871391),(769,1112492474402766900),(770,6789185535631103860788),(773,73751264200020963558400052),(776,100066296758325),(777,139098824826910),(778,1441249196060934199),(779,1445725307562344510),(785,14228373534),(787,1441220602986995729),(789,15385147566804842225684),(790,7748194942240954539450896461873196),(794,38388006873147058443141158),(798,1153061708313116862),(799,14093884498192089202719),(800,4685941420764680347686),(805,8560329682331811217570),(806,38388006931716393587351584),(807,139103590686896),(808,1787965337157812228),(809,117111210000518),(810,1751958533056086060),(811,9297861631869779877908),(812,4612154443370196279316),(814,15385147558008749203476),(815,12655038443398636167190),(816,63473212974265539158703144723340951583),(817,3547445),(818,139103724937380),(819,123709353599112),(820,572010482547023901),(821,122406174444905658178387972),(822,1112490274037334068),(824,2287643992258695634966),(825,85767678828597),(826,1860056471401062422),(827,2213857015964260098077),(829,828750302903599156),(830,139103254085719),(831,572025879535616062),(836,3547433),(837,1769972931565568044),(839,1783483730447679532),(840,14499618272979467206722),(841,1819512527466643500),(846,9445881497455267430559),(848,572025879132864572),(849,1396185707164614694),(850,1139527814586032285),(851,886458763716739102561779728391),(852,2211045119104011747347490360803356),(853,3547447),(854,108202698242202934377373737),(855,140203236311206),(859,3547457),(860,5172588922931881048809895034667170),(862,12064648055249806393410),(863,1008923424519667808),(866,116009349562505),(867,3318087),(868,113945944440104513876451369),(872,1878068121400131634),(873,1896082519909613618),(875,1026900988382969956),(876,3416405),(878,3383607),(883,127557309087913),(886,140204712829133),(887,954843394345042004),(888,11806488217656794357777),(889,9445881522749001294014),(890,3416421),(891,140204176105638),(894,3383655),(897,127558449922184),(901,1134987379439861884),(902,1387177408666705956),(903,1396149973305188390),(904,1860053722890649650),(905,1143994578694602878),(906,80273342496854),(908,1035908187637710950),(912,1008886589873487968),(919,15503843494),(923,3137857),(932,9408979012006949699732),(936,1148557009711014095),(937,572014330502184991),(942,123705862897680),(946,140202833838287),(958,1387137825308483604),(966,8080619758073603588243),(967,711649014467035166),(974,140203236565190),(979,1612345298225651719),(981,1148557008704037033),(983,57178631569440),(988,1153060608197230779),(996,9408974512256620175567),(998,88517128732700),(1018,126034354072493372836585513),(1029,15503990919),(1035,1153061709118496958),(1043,138548934582325),(1046,1441220604396478496),(1047,9408979018605227597986),(1048,140203236565158),(1053,8744801651410431770822),(1066,1396163717401862163),(1072,9445746390018014355616),(1076,4685941425714160394281),(1079,77380550686333686760734924),(1083,77380661335267430309839007),(1088,1441184869798633501),(1089,15033876534),(1090,1835220),(1091,1835093),(1093,1720444882952806462),(1094,3416445),(1095,1153061708313116883),(1097,1441221703773716511),(1099,3383679),(1104,123707407458440),(1105,13208364209916567396422),(1106,2576128491667288936085707345477676),(1107,563017030140674077),(1110,1148557009576755388),(1111,9408668240540568223906),(1113,1148519072331612319),(1118,9445881522748867313852),(1120,314474552710761668426156384304),(1121,1720444884831944759),(1123,633902377916810261919564226722),(1124,1035953273654026336),(1125,127558449938568),(1132,140752589652128),(1136,1143996227424780340),(1137,262470492037476332793191841836),(1138,468407350286786580),(1141,13134545706772720951337),(1144,101710597357608),(1146,1139527817807241364),(1150,1148541615004549255),(1151,3416373),(1155,88521222914078),(1159,3088705),(1161,1396163716932059167),(1163,123705595429000),(1167,1441221702901375008),(1168,1153061707440586911),(1169,1148555359436914878),(1171,9003002016997144002708),(1177,32947139744644019507281964),(1179,117111746961556),(1180,10738630801),(1181,1711489367120257146),(1182,4685743240939793858592),(1183,4686035995257343541280),(1184,126459138875433),(1187,37783433282875301464260644),(1190,1441221706256875551),(1192,38387896201690914952200230),(1196,1387141674270367780),(1197,1819512527802261548),(1198,1396149973036736550),(1199,123709958094993),(1201,1711437685778513980),(1204,140204712960220),(1208,2287666510258040471572),(1209,77380034150470326601253037),(1210,1153052362061512877),(1212,833265998501306502),(1213,9408947493956786569375),(1214,4612235516959716245536),(1217,314470321470415540720478142508),(1220,1720444882952634419),(1222,1396163716931960863),(1223,9445881522749001547966),(1224,4686035995257209282592),(1225,1711436586065690677),(1228,1878069769794920477),(1229,123707407458449),(1230,959367336615452819),(1233,139102516822173),(1234,101165741351060),(1235,12349243425),(1236,1396146124611698719),(1237,1720444884831887391),(1242,2287643989510319243286),(1243,1819512527466668073),(1248,421967749342159458715783104809592705564676),(1249,1607853794636169276),(1252,15101100201),(1258,1153060607928934560),(1259,1153061707440578720),(1260,1144052854421422175),(1265,15101116585),(1267,8781695141205239062694),(1271,14020088505352013185053),(1272,1736801),(1277,1035953270835454006),(1279,127008694124680),(1282,1720444885033402430),(1283,127008693616775),(1284,1720444885033213983),(1285,1135007172124975158),(1287,9297978755151536250903),(1290,8560329705973257527465),(1291,4686035992508094652447),(1292,9445804950009323200717),(1294,9445881522747256512685),(1295,11437553330685045284895),(1296,1153061707238989983),(1297,57178765885472),(1298,468403501526155293),(1299,572014331307491359),(1304,468407350286606365),(1307,1008926177124515936),(1313,9445881522749001416894),(1315,1013430876330262687),(1321,1441221703773904944),(1327,1720444884831576111),(1332,113945944440104512735600681),(1335,1144001726459658256),(1337,13134568226422474448964),(1339,210015244501051),(1343,1071986469256954001),(1344,633902378433319108630298624204),(1345,1441221708136013856),(1352,623995532539951397781544075412),(1357,13134550211474074664996),(1358,269902968788186869195566759980),(1364,119860593524822),(1367,10920936392637465042952),(1370,13208332683068297371689),(1373,633902378211985201893505482950),(1379,127557309087877),(1380,8560316187478465282246),(1382,1720444885033402462),(1384,102266461036706),(1385,66498484090639526938181777),(1389,1396172513025081391),(1391,1148553160413692102),(1394,140752589545631),(1396,13221953669),(1403,9076626847213796098183),(1406,101165741252743),(1410,1153045214430625949),(1413,10738532373),(1415,1396163716932083743),(1416,140752589668512),(1422,140752589668572),(1423,139102516387973),(1430,15369773189),(1433,8523251547150365376678),(1435,1387164214124494893),(1437,135255434215631),(1438,1148545463832297679),(1447,1441205211233746973),(1449,25233776741),(1450,9445881514501254660255),(1452,9335178530960543547549),(1453,1144040764491153513),(1454,1139534415078768788),(1457,10671521937),(1458,36875853429412795251048468),(1460,13135149224309576999010),(1462,127557107744904),(1466,12349341831),(1467,1139538264443338916),(1468,1396185707164614678),(1469,1396185707164639254),(1474,1387141674270367764),(1475,1387190602873348146),(1477,1387137825643929620),(1478,1098998719897100436),(1481,14094753694022032130095),(1483,572014330502176785),(1485,123707407458452),(1489,4685941398222678515741),(1492,9076843046387410395302),(1493,86871083065377),(1497,828749752543879304),(1498,563007132186959901),(1505,1013431426018943123),(1506,1013406682913554568),(1508,9445881522748867059900),(1509,127557309087879),(1511,2535563671855448907461402672087084),(1521,1153060608398696624),(1525,38386863039906499495460884),(1540,139102516387987),(1546,127008962683044),(1547,67405252188283597323616392),(1549,1139534415614607388),(1551,1387141674538803220),(1556,139103322153120),(1559,1013426475196121116),(1560,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743904 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17cc02283690d79 0x15bc2a9862f08a2 0x13740dc85a50b4e 0x1bf444b819f08be) (w 0x4440bd85e90e36 0x19244108853064a 0xfcc1e8810b109e 0x16741f189e2808b)) (q (w 0x44629f83f30c92 0x154c27583671391 0x17a438e86f50222 0x203a088c10b109e) (w 0x216450a81a90d46 0xb141c3857b0a36 0x16c426d84dd08be 0x1c94355853f0222))) (q (q (w 0x446085884f0bd2 0x106c29f838d0dcd 0x1c2f286f30f56 0x12a41898859101e) (w 0xba428088931102 0x5bc3ba84030c92 0x1e4c0b487570296 0x2d4c22f417b82c2)) (q (w 0x27241608580833f 0xc3c449807705b6 0x5ec1da811d10b2 0x19240a581610f26) (w 0x1c740cf880b0d66 0x62203bc10b109e 0x23644ea8ac907c2 0x14cc03b8c291622)))) (q (q (q (w 0x1c740cf86490806 0x5ea03bc10b109e 0x67c1da87250d6e 0x14542b1811d027a) (w 0x213c32481891552 0x1a08ec0fb0216 0x1d5c29284330222 0x17940b9845f101e)) (q (w 0x4743a884af058a 0x213c32483350f26 0x2faa088c4030216 0x6d424b80b105d2) (w 0x20f404b8b1d16ba 0x1e4c1928045029a 0x1dd432484bd15ca 0x476088885902de))) (q (q (w 0x203c29285e708bd 0xb6c3c9819d144e 0x18840a58161092e 0x4740c48515099e) (w 0x19242db85c10b8a 0x2164201810b109e 0x192c04e413d8222 0x13c416a817f107a)) (q (w 0x1674568855303ba 0xd9c2d4856f0b4a 0x272431889890c66 0x149425c889708be) (w 0x224c51386b10a46 0x23fc085884f0f76 0x5bc3ba80770dea 0x192426784970296))))) (q (q (q (q (w 0x5843c983250806 0x1de08888590a2a 0xb6c17483b50c41 0x58425d85fb00ee) (w 0x19240c48515099e 0x4440b787750806 0x26c2928ba280ef 0x20f422f8097013a)) (q (w 0x173c022814d1676 0x1dc572811d0f26 0x1dd40888859027a 0x1924085884f02de) (w 0x7e40034045897a 0x16ec2e8829a80ef 0x4760cc80068223 0x4f6060827f0539))) (q (q (w 0x204a02ec05d000d 0x7d4003417b809e 0x1aac11a895c8313 0x6761eb811a8333) (w 0x16b44c481b98992 0x114c1e58aa88393 0x114c2468aa883b3 0x29601180a483bb)) (q (w 0x7d60a9814d0e89 0x7e639081550031 0x8960aa81510ec5 0x1e3a117c0cb01e5) (w 0x33c0608019029a 0x1640fa81668033 0x269c069801901ee 0x10fa00cc2bd0296)))) (q (q (q (w 0x111c1874059857a 0x6402c8b9b0b06 0x16dc23c4019857a 0x7f4024832d056e) (w 0xaf44d3405984f6 0x6600c80cb03eb 0x1dda0fecbab06f5 0x181405e875902a6)) (q (w 0x18c015866d0bbe 0xaf40a580cf01de 0x1c82031c0190016 0x3bc0f08059042e) (w 0x16600582bd0196 0x304067cafd03f1 0x1ddc0a9875903ea 0xaf40a5879500b2))) (q (q (w 0x2f202cc0630032 0x32c0608225019e 0x269c0318019057a 0x1dda02cc2bd00b2) (w 0x1640a68151045e 0x660a582bd0032 0x16620185390145 0x1642031c649011d)) (q (w 0x1c52047c80f0042 0xec4279870b0042 0x2f600583ab074e 0x3a060c53f000d) (w 0x5dc063400f87fa 0x33e3228124818f 0x24ca074c5e501d1 0xbac30541258a86)))))) (q (q (q (q (q (w 0x3fe2b980fe82ef 0x2a72053c35b014d 0x5345d141e18a86 0x7e6175862a83eb) (w 0x22112c0e508c1 0x17b45c940098a52 0x88e3218222845f 0x2089c61b0225)) (q (w 0xbdc0444001830a 0x61613380068113 0x1a0c9c193000d 0x14c400342358a76) (w 0x99e29a80068477 0x1a135c26b000d 0x98c00341e383c6 0x1ae035800684c7))) (q (q (w 0x1a037c06f000d 0xafc003406780ce 0x6ee0dd8006850f 0x1a0dec1bd000d) (w 0x71400341bf837e 0x70e0e18006838b 0x1a0f6c1ed000d 0xb0400341c18382)) (q (w 0x7c60f88006852f 0x1a0fbc1f7000d 0x74c0e6400783e6 0x73e0e981ce839b) (w 0x6820d1c1d30345 0x74c13641a183a6 0x74e0e982c283e7 0x1bba136c27700a9)))) (q (q (q (w 0x150451b844b009e 0xec41d3836106be 0xe7214cc5390756 0x2b7a14ec0c100de) (w 0xbac1c142a78bc6 0x149415fc5e90e3a 0x13c36b8461053a 0xa9c38c844b0dde)) (q (w 0xd8c05e836506be 0xa72160c72106c2 0xa76005835f06c2 0xb0e295804f0dad) (w 0x17a436b83830e39 0x2f400582eb0532 0x73214cc29d0586 0xaf41ac42498492))) (q (q (w 0xeac112429d84f6 0xd7c14c800b074e 0xd8428b422584a2 0x1c4c1b285790016) (w 0x16c430484ec84a3 0x942146c28d051e 0xa662f1825184ce 0xab413b823d0391)) (q (w 0xa6438941c98552 0x13241c981c88533 0x68a0e4c5ed063e 0x9ac0b542a988f2) (w 0xa1c03781888587 0x4342568144858b 0x5161fe829e821b 0xa7e0c282630421))))) (q (q (q (q (w 0xb2603780c1073d 0x2062167c05d0449 0x3da16ac08f1412 0x9d451b42d780d6) (w 0xbce1fe80d7126e 0x288c106831305fd 0x2324078814b05d6 0xb0217fc38b00a2)) (q (w 0x1efc1c882ff0f1a 0x9a4431884d009e 0x10d407282f307be 0x16dc19f879508fe) (w 0x24dc51b82750b7e 0x26a440842c1819a 0x1dc00382870352 0x2a6c0bf829f0182))) (q (q (w 0x216c3df885d068a 0xc8e0e2851c85ff 0x95c408828700ed 0x4b40a587af161e) (w 0xb2406084070102 0x814084817f05d6 0x21741a282ff1536 0x1c7435586f5054e)) (q (w 0x17c42d85e90e4a 0xd9c160878d0e42 0x9d42dd85bf086a 0x28dc23f833f0f2a) (w 0x9a443182f301ca 0x13c0668937109a 0xc8c464405f87be 0x1c8402f85230a56)))) (q (q (q (w 0x13c42d82c10f1a 0x16ec2db80e507be 0x24dc51b82750b7e 0x834483405f819a) (w 0xa1c40880f10296 0x2134066806f01ea 0xafa084c26910c6 0x216c084812d8a56)) (q (w 0x4261348863009e 0xab416381d500c9 0x147c091843d0872 0x1aac26e81b105f2) (w 0x19638d86fd0e4a 0x8943ca81010b69 0x6a45e585cf131a 0x1abc29982a700ea))) (q (q (w 0x19442e83870bc6 0x14ac2f487250d56 0x13c42d862910be 0x3341fe83d1109a) (w 0x1d6084805f07de 0xdd42c0812709dd 0xb241d080f90712 0x33403782970182)) (q (w 0x131a102c3ef07fa 0x2bdc0d180c7024e 0xaf414e827b0452 0x1d440885e500a6) (w 0x33402787bf040a 0x221408483fd00be 0x1d618e854e80bf 0x216a084c067059d))))))) (q (q (q (q (q (q (w 0x9a4431804f025a 0xc340e782b2824f 0x9ec14e8af7091e 0xff406985e5057a) (w 0x204455a8064839f 0x1bf4299885d039e 0x13c42d85e90e36 0x18a442f884d04d2)) (q (w 0x196291812700be 0x73c26e82f91021 0x17a438d86fd10ba 0x248a102c52b04d2) (w 0x17fc229834b0626 0x28dc07280d904ae 0x15e406e83330b42 0xdfc2c58553040a))) (q (q (w 0xe841cf836706da 0x189c3ac806d080e 0x14ac2f487250d6e 0x218c02782f110b6) (w 0x1efc093806504d2 0x196442805f0eee 0xba405c84710cb1 0x5fc0e082c48173)) (q (w 0x1afc472828f1022 0xa1c45940d98162 0xa2c472826f1022 0x204414380f481bb) (w 0xd2c12b8006824f 0x2cdc01381a902fe 0x49c13880e312b2 0x36406e80b70166)))) (q (q (q (w 0x1aac35b885f104a 0x17a439286630182 0x13c42d82f1109a 0x376037826910c6) (w 0x49e14b80d301e9 0x17c3bb806f01ba 0x1e54443883f00ca 0x13c443883e81bb)) (q (w 0x37606e85051192 0x146a102c06f01e9 0x9420e2c38b038a 0x2a440cb8b8d015e) (w 0x1bdc28c85030b9e 0x15e40e285e30c52 0x9441ba8510815f 0xc4c4bd8a91082e))) (q (q (w 0xa5c078814b072e 0x1bc2f18629040a 0x2bc0d48579038a 0x65e0a5861081e3) (w 0x28dc4bd8313072e 0x16ec1fe8b3b056a 0x1afc05781a901e2 0x218c0018811038a)) (q (w 0x221c41f806f04d2 0x178c3ca805f0af2 0x37442e80650a46 0x6a407183fc8453) (w 0x71435f80af01e2 0x17a440887250af2 0x218c13382f10006 0x2134134885b0452))))) (q (q (q (q (w 0x37442e8885009e 0x17c3bb885f0f2a 0x9ac53f40dd80ca 0x3e42c0816b0462) (w 0x13c14b83fd08aa 0x279a071c06f056a 0xe440881c3050e 0x15e40e286bf01c6)) (q (w 0x2134099877704ce 0x7040fb40e384d2 0x3d43d786bf04ae 0xa1c02788c900de) (w 0x232451888110182 0x9a443182f101c6 0x1940278777029a 0x2f8a02fc05f01ba))) (q (q (w 0x17c44240658182 0x10c449d829a80bf 0x30406c40dd87fa 0x17a439280f50cc6) (w 0x218c096828705d6 0x7f206cc8850cfa 0x1e540fb803b04d6 0x148c46480030386)) (q (w 0xbac096828701b2 0x219433e888510c6 0x366426885b00be 0xaf407a80d31109) (w 0x14e45b640d981b2 0x13c44240e386de 0x13aa06cc0d901e3 0x8f44528555032a)))) (q (q (q (w 0xab403985b104ee 0x1aac37a888d16f2 0x1c9438e843b0d6e 0xc7c2f485510cfe) (w 0x225c0e4416b8bda 0x1c7438d86ab111a 0x52c58541c98e4a 0x49c1ae864d075e)) (q (w 0x218c0b5852b0a4a 0x216c426888504d2 0x364408831f01e2 0x17c432885f104a) (w 0x6a40bf800681b3 0x7f6078885a824f 0x9ec15e82a900a5 0x4b403483fd01a6))) (q (q (w 0x7f427180d9110a 0x5aa034c26910c6 0x218c03488110a56 0x217c41281fd04d2) (w 0x1bc426805f10ca 0x7440c4406981b2 0x17540fb40d980ee 0x8420b5c2b1056e)) (q (w 0xcbc14082b10376 0x61403b41bb915e 0x2b6c0cc818e83a3 0x11c02d834b10aa) (w 0x1aac35b831b04e2 0xb9460f418f8cc6 0x5d62f281748333 0x1c3a0fec1351445)))))) (q (q (q (q (q (w 0x8a612e89b712b6 0x1740b5c16b0311 0x75405d42318382 0x260c31788a3159a) (w 0x13b205dc5ed09ba 0x155c4e185570316 0xefc222418b85ea 0x158c5e4861d0982)) (q (w 0x7120eac3b50bf2 0x1da0e2c0c10af2 0x6f402482110326 0x69602781a48093) (w 0x6f613381bf1751 0x3400980170449 0x15840c285a6801b 0x9140f94013846a))) (q (q (w 0x6fe2968a18802f 0xc2c11ec9750525 0x1240f842458af2 0x11dc25584d48093) (w 0xffc2b385a283e3 0xa06257800c84a3 0x892149c4ab0019 0xa0c084429b80ce)) (q (w 0x9ac03580768507 0xa9e103887480d7 0x1da0eac1d50019 0x9f413180490536) (w 0x4f411a80cb0c0a 0x12608e8297081a 0x5214dc28701ed 0x17fc27942a9852e)))) (q (q (q (w 0xace323802d0c76 0x191c01685890019 0x17e225805e857f 0x6660cc812503f1) (w 0xa6a0fcc16502cd 0x7e214dc16500de 0xb241fc839b0172 0x100c223806f008a)) (q (w 0x22205cc6470182 0x594267816708c6 0x38c1cd8367035a 0x100c03782c90e06) (w 0x111c06783f90c8e 0x2e42918525109e 0x2e64428203088e 0x2e2c11b866b12b5))) (q (q (w 0x13ca067c2e9169e 0xc4c12b86f300ca 0xba40a685010f5e 0x20342f2829b02ce) (w 0x100c4908791161e 0x1adc41e864501f6 0x1962f487250d56 0x8b41e384f70ad9)) (q (w 0x289412b85a700ee 0xcd43818791029a 0x59c20180c10c8e 0x19403782870536) (w 0x2c3c27a879080cb 0x1aac4428065101a 0x2e441e85e90e4a 0x28c2bf80ec80cb))))) (q (q (q (q (w 0x78c0ba40a392d2 0x3f422e829f03da 0x86401684ab09e6 0x100c32380130466) (w 0xe6c0a5820c8027 0x1bc27a82c90f22 0x28c4248013101a 0x210444284030c8e)) (q (w 0x20f403285230a4a 0x4e00580b91086 0x27ba032c19303a1 0x19ea051c167079a) (w 0x1c41cf40b982ca 0x100c32380450e06 0x1bc154884f0182 0x111c2f4871b0dfa))) (q (q (w 0x4c223805f10a2 0x3ee131807680e3 0x80c29282a9109d 0x1c60098071088e) (w 0x2e603782970171 0x1460c4805101b1 0x47442085250b35 0xb241b3805102fe)) (q (w 0x210c44284030e06 0xa5c03780c100e2 0xa5c03281bb0026 0x1c43db801300de) (w 0x8cc35c40138182 0xa1c16281f70442 0x1960e1826700de 0x190c41782231179)))) (q (q (q (w 0x942038c5790bc6 0x18dc07481ad030a 0x178c0e185190b92 0x3a632382670af2) (w 0x60c0ec816d02cd 0xc4c2578793029e 0x18e431b83310eae 0x25d42ce825704d6)) (q (w 0x178c201813b048a 0x3a440786470af2 0x4c133805f088e 0x178c55d416d8016) (w 0x844142829882eb 0x72c1e481bd167a 0x137c0d7811d081a 0x71413385e30c52))) (q (q (w 0x4c00580648307 0x191c3a881d480cb 0x60e0058182830b 0xffc12a806f0741) (w 0x6140c187c9001a 0x99c0c1c1eb0c8e 0x4c2f1800b0af2 0x25ca0b6c05f02da)) (q (w 0x180443b8175053e 0x99c2bc85e30966 0xe6a0bac64703d6 0x1bc01c82c9185e) (w 0x1e44032880d0806 0x99c323883d02ea 0x5b4009800b110a 0x99c0c1888480cb)))))))) (q (q (q (q (q (q (q (w 0x4c2f180650af2 0x53451240658016 0x5d60b18ad282db 0x60e13c840f0e21) (w 0x64e3b98c1b1609 0xfe2026c04d0321 0x64602f8447008a 0x18f41b785790241)) (q (w 0x14e420186470566 0x6ee11081a08243 0x4840d6845d01fa 0x1944278b2d0672) (w 0x17c32384470626 0xdc446c40fd8bca 0x1ebc38e814b0032 0x14cc11e41218bd2))) (q (q (w 0x191c2bc88170276 0xbac19c41d18806 0x203c2f280fd0242 0x19432383130322) (w 0xfe207ec05f088e 0x2704085804d075e 0xfc2d8884f003e 0x144c287851f03b6)) (q (w 0x15e41018aaf0362 0x1e4c2598b550ade 0x191c189831d10a6 0x1a2435582a3011a) (w 0x1c6c37e87250cc6 0x111c07e80650bd2 0x744101403f80be 0x136032800b0a52)))) (q (q (q (w 0x122403d80b1034d 0x6408281670efa 0xd4c254814b029a 0x198c02283f905de) (w 0x1e4c0d680650d6e 0x84c32382190966 0x17c223804d007e 0x28a03dc00b0626)) (q (w 0x60410e83f90bea 0x6c442781db0216 0x21dc2b782030a3e 0x1e4c2598b551442) (w 0x223437e8591063a 0x1c7438d868900f6 0xfc10985e90e4a 0x17c2238647009a))) (q (q (w 0xfe032800b0626 0x1ee41885490491 0x2c4446c84890359 0x52c02283f9079a) (w 0x1c9435b83510696 0x191c223803f0bd2 0x1ec409403f80be 0x19429482028147)) (q (w 0x100c46340fd807e 0x2c07e85790146 0x191c032852b0a46 0x28e02f803f009a) (w 0xa8c07e807b109d 0x17c223804d0146 0xfe032803f0a56 0x11943fa8425051d))))) (q (q (q (q (w 0x251a026c2eb030e 0x2840d640a385d6 0x1b41bc816902e6 0x1024323844704ae) (w 0xfc0328261020a 0x8a416c403f80be 0x614255854680bf 0x177c18040a18bca)) (q (w 0x32e24480cb02ea 0x32c3b982a11769 0x32e3c8800b057a 0x1c94355898d1079) (w 0xbac02340fd8362 0x1d54130816c8243 0x3b420183790326 0x8fc05087510f22))) (q (q (w 0x191c01f80650016 0x2102050c5e5110a 0x1194279817f08ba 0x118c22984af0882) (w 0x12a43aa837902e6 0x2124442864705d6 0x17a439286b70e3a 0x3b601f80650142)) (q (w 0x1d540b286270ee5 0xb320b9c1731622 0x3406587550542 0xaf40b984af0956) (w 0x2214323813301da 0x1c9435b88490bca 0xfc03280a10bd2 0xafc1ff89208143)))) (q (q (q (w 0xfc0508791066e 0x2862f288850c8e 0x13d43c880fd0bd1 0x284406888500ca) (w 0x5a41cd40cb807e 0x1ec41d81f300da 0x744121859d12ea 0x15e4201813b0a66)) (q (w 0x191c05080cb1086 0xfc032800b110a 0x7ac0df800c80f7 0xe1c44285790c8e) (w 0x14ac42188410f3a 0xfc032807b0a52 0x19603e81a0807f 0x89203dc47d0019))) (q (q (w 0x1bc15a407d81a2 0x13a408740a18182 0x8e408d40cb8d66 0xc74019850c81a3) (w 0x1fc032403380ea 0x1fe066877880cb 0x1961b7806508b9 0x21aa076c1631271)) (q (w 0x185c1a640fd809e 0x4ee0b482d6821f 0x2ee37e88970175 0x8420b9c3e7182d) (w 0x2c26041758016 0x61600587488303 0x17ba0c8c00b06c5 0x2c18341a78016)))))) (q (q (q (q (q (w 0x6fe00586a4835b 0x1b120e8c00b124d 0x2c0e341d58016 0x76600584ee838f) (w 0x1a72089c00b0225 0x2c02441e38016 0x1c600580708093 0x422005c00b01d1)) (q (w 0x2dc00240e98186 0x1942002c2710166 0x3205bc0df01b6 0xba41ca40db8902) (w 0x7b62dc843681bf 0x18320d6c1ad1159 0x7ce2f689630d52 0x3ba0fbc4850499))) (q (q (w 0xe245e540ef8212 0x7e606080a101ca 0x5ae15b828302d5 0x179c13382118386) (w 0x1f210cc2870427 0x2674077407d8186 0x3be066828702b2 0x6b210ec0cd01e9)) (q (w 0x56430841ad8922 0x3d4118807c82b3 0x179403782870182 0x22623880888443) (w 0x2e6c074c0e901ed 0xea07bc28702c2 0x1cdc5024223829a 0xe6c1cf42298696)))) (q (q (q (w 0x8c6027886c845b 0xb42bf89750465 0x8de22f88708467 0x8e63bf80210ee9) (w 0x8f60ad802110f9 0x8fe17a855703cd 0xaea047c08f1031 0x2d2104c2f50412)) (q (w 0xc7c5bd88c303fa 0x1c6c44b87250d56 0x16c05280b58bd2 0x2dec15283af12b2) (w 0x29617585ed063e 0x1ea0c5c4dd0315 0x139c368407b891a 0x1c94331871d0512))) (q (q (w 0x2cf42c280e683fb 0x1c6299807081cf 0x30c40bf8c1510d5 0xfc0ad424392b2) (w 0x25c0af8858848b 0x25e12282690042 0x8220afc03f1095 0x1c7444687250cc6)) (q (w 0x394042800c8413 0x121406a8a4703da 0x6542aa8a72810b 0x2160ae8084848b) (w 0x1e840fb87650525 0x57606a8485010a 0x12cc00684770499 0x5743c087630f92))))) (q (q (q (q (w 0x7de06a80c1009e 0x2ea06dc47701b5 0x11a4239871b0632 0x1a842f48a230316) (w 0x2ee2f682eb0a4a 0x13c12687c901b5 0x8240cc40db8182 0x62e39286630e3a)) (q (w 0x6663cb80850ef1 0x23fc446820f03c1 0xeec2338423094e 0x25f41a7810f0d66) (w 0x78619285ed1126 0x4243818a070ca5 0x198c02641098182 0x14ac2f487250e3a))) (q (q (w 0x179c143816a809b 0x2144291816b8386 0x83e2f382108413 0x7ac42c80990c99) (w 0x27fc03e8387001a 0x1a4427880f1016 0x215c050806f0412 0x2661048069013a)) (q (w 0x1084369873103cd 0xa2414584e509d2 0x17b4175831f06ba 0x203c41e885904e2) (w 0x82404c803f109e 0x84602288568133 0x26604c824980d2 0x2142126c26b1789)))) (q (q (q (w 0x2e1c48b40998132 0xc7c04a835d0eea 0x216413885ed05d6 0x20f4034880f0492) (w 0x824027806f007e 0xfb41cf40998132 0x41c0974209870e 0x7d43c9412f817e)) (q (w 0x2c450877510b2 0x2e03782870536 0xfc0f580a10019 0x203c2f4809f10b2) (w 0x3ac03782090016 0x1a4124885104ce 0x145c5400b8132 0x9c433180eb03ea))) (q (q (w 0x1c94355831f00b6 0xb6c30a40998bd2 0xb4a031c06302e2 0x1e2c049803b049a) (w 0x16ec0de8219027e 0x3423b84310b6e 0x42403e8387082e 0x202c20189ff0142)) (q (w 0x2c03482eb00de 0x42410c88188213 0x1642084c00b0042 0x42608481718432) (w 0x264c39a818f0319 0x3ac3cb879b09d2 0x584308418d85d6 0x2564058818d031f))))))) (q (q (q (q (q (q (w 0x285c1ae85e9170a 0x3ac2f6809f05d6 0xc7c151800b00d2 0x1aac3a0888a813f) (w 0x27645bd865f0886 0x1f41bf818f141e 0x18a4037880b13fe 0x27c18f80210546)) (q (w 0x27e084800b00d2 0x5840c6c0b10c21 0xbac1ae8791170a 0xc7c1518447142e) (w 0xe40b086128413 0x100c4ff81930736 0x8241fc864900de 0x99c0058069088e))) (q (q (w 0x21ba04fc109013e 0x191c2bc84030142 0x57c13382191036 0x202c03e818e8213) (w 0x1d84049824c8327 0x16dc2dd814f037a 0x8f43d08431041a 0x3407281eb08ee)) (q (w 0x27fc050807d070e 0x111c0af806f1016 0xa8c223815f0326 0x27c0af80210212) (w 0x24e0058069088e 0x27e05880cd0cad 0x3ca084c04f0125 0xe43c840e981d2)))) (q (q (q (w 0x111c0b2816102ce 0x6360c683ae8073 0xe6c32483f906ba 0xa8c11d806f13fe) (w 0xe401f884b063e 0x424223809302e2 0xe32049c00b00d2 0x36c1cf823311fa)) (q (w 0x100c06080a10c8e 0x88c439810980de 0x3dc14d87990ef6 0xbac034820308be) (w 0x5c60058093046e 0x1e641ae81610319 0x205411b8a17063e 0x36c47e8342831b))) (q (q (w 0x2841cf818d10e6 0x80c22f84030182 0x1bc00580690126 0x5ac407400b82e2) (w 0x1414005844904ce 0x5ae224800a8127 0x193427484bf00f1 0x5c61e2885880f3)) (q (w 0x1ac436e805b0009 0x5c41898b4f12e2 0x55413880eb0266 0xb0c308405b85d2) (w 0x6a4058817f000e 0xc7433b807500c2 0x554174805b0f26 0x141400584bd022a))))) (q (q (q (q (w 0x1bc04982710546 0x2cf4072405b84ce 0x1dd41ed89a30b9e 0x16e42c826700b6) (w 0xc4c073897b0019 0x12f405781a9072e 0x2842f182670126 0x4540e2807d0af2)) (q (w 0x1d6282800b02aa 0x140451880cb00c1 0x11b403a8793063a 0x216413885050016) (w 0x213c02d885705d6 0xca030c093009e 0x1dd40ac879302a2 0xbac0e2807d00c2))) (q (q (w 0x2c42c805b10ae 0x9c4151841d0a0a 0x141400584490126 0x10436e80048067) (w 0x19c449e82b90d62 0x554174866901be 0x1618f827101d6 0x3940c88091076d)) (q (w 0x302458f85c50b9e 0x215c11c83db1346 0xa2403c85e88083 0x104175838106ba) (w 0x2c075884f000a 0x99c02782710a0a 0x11240498033063e 0x1da002c5050016)))) (q (q (q (w 0x27c400540338062 0x65a002c0050a0a 0x85401340418546 0x2cc02087af105a) (w 0x2564153802303ee 0x1aac331888d161e 0x2394392871d0d6e 0x9c407585e9013e)) (q (w 0x9e010816b05d6 0x2843e484ab0be1 0x148c5ad852501b6 0x142248069004e) (w 0x9e010816b009e 0x106224818f00d1 0x1c943558b0f0f3e 0x9c0d285e9013e))) (q (q (w 0x9e01082a3000a 0x1c12b819706a5 0x8c06089c10352 0xbac1d7895902fe) (w 0x1bc15180eb026e 0x1aac35386b710a6 0x2cdc38d86fd09ba 0x17a4392866304e2)) (q (w 0x2144027884f0a4a 0x33a003c005004e 0x8e1388b3701d6 0x1c4451182db0115) (w 0x102c1b38151063a 0x6fc4d184350f26 0x176401182390922 0x214c0038857012e)))))) (q (q (q (q (q (w 0x1c7437a86630d6e 0x137439286ab0d4e 0x14942f4871b0dfa 0x2144138804f109e) (w 0x32003c005004e 0x5840be801113ae 0xd0c1cf40238c8e 0x1a406d840311fa)) (q (w 0x206c06080a10892 0x1bc0108007000a 0x3040848032804f 0x95c143806f083a) (w 0x52c17580210f5e 0x1124034828701d2 0x2d6a019c027000a 0x112403480330212))) (q (q (w 0x13c0108005004e 0x23c110887c804f 0x9e0108007004e 0x17da019c5d90359) (w 0x25a450e830909c2 0x1bcc0ee858d01ca 0x2d3c1898a43131e 0x190c019877505d2)) (q (w 0x17e42ec85e50dda 0x203c11088588067 0x11d2003c007004e 0xeec251849f0232) (w 0x1a842a88a230a86 0xc7c17580eb0252 0x16e224841d004f 0x584268842b0c21)))) (q (q (q (w 0x1c0c050840303ca 0x16c291819b0a4a 0x1a4005806f142e 0x14003804f0892) (w 0x58409f829080b7 0x118c44b8a090f16 0x1a8405084030e36 0x16c4fd82eb0bd2)) (q (w 0x1c002844900d2 0x27c020405b809e 0x1c943558a1f0f3e 0x694010808f0bd2) (w 0x84003800500b6 0x229444b862c8083 0xc6438d855508d2 0x4a4350825b04be))) (q (q (w 0x3ac3d78a230bd2 0x1d143cb819b0bda 0xbac01d879b0ec6 0x1a414d813b01ee) (w 0x3a40a584490016 0xa1c0038005009e 0x7d43cf405b8082 0x1a414d80f70efe)) (q (w 0x69402080070892 0x106010800500b6 0x15540fe83d7014d 0x4a447285510cfe) (w 0x13c42785250bd2 0x214c20e8271063e 0x1dd202dc2eb0bda 0x2ec513879301de))))) (q (q (q (q (w 0x3a4427814b0a4a 0x16c4078287009e 0x214c00380eb05d6 0x16e002804110a2) (w 0x89455483ef03f1 0x24dc60489a304ea 0x26411c80cd163e 0x214400385250bb2)) (q (w 0x16c42b804f109e 0x2f2003c0050082 0x6dc07a81c10186 0xba451183130562) (w 0x52c037821d0eea 0x1c047828701d2 0x13c427852500b6 0x1e002804110a2))) (q (q (w 0x140038013028d 0x1a8c28484c88083 0xebc34b86dd112e 0x9c01c86110162) (w 0x1a42c8844704e2 0x1c2f684490016 0x5bc0b3400b8082 0x198c30880b11716)) (q (w 0xe413885e90e4a 0xb2202dc44904d2 0x1924201870310c2 0x9a401c805b0a46) (w 0x2c1fc808f0892 0x1e42005c06f000e 0xa6c45081670446 0x1a422382eb00de)))) (q (q (q (w 0x2c14380070892 0x2c407a40398082 0xc940a684a517d6 0x22840b3862305d2) (w 0x1124134806f0536 0xa1c003803907f2 0x2392005c0410016 0x49c31a4039816a)) (q (w 0xbac13885ed0146 0x125c28389508083 0x108c20f84d116ca 0x30401c804108c6) (w 0x95c0b2806f0806 0xbac18f88c1109a 0x9c442880eb0556 0x21642f680950eea))) (q (q (w 0x1c41e80050026 0x5341a740398016 0x22840b3879308e2 0x112c426806f0536) (w 0x4c42c883d05d6 0x203c1438005000e 0x2212002c00b0072 0x141fc800b008a)) (q (w 0x1e1948005800e 0x14438815710d5 0x1bf438e86f50e4a 0x843cf400b8e36) (w 0x55c0d940138f26 0x1c94002800b046e 0x1c6c37e871d0dea 0x58c06681d08017))))))))) (q (q (q (q (q (q (q (q (w 0xee442b82390bb2 0x11c48985010eae 0x1aac35b831d0866 0x9c400285e90e4a) (w 0x6fc3398c308073 0x13c0028857109e 0x27c4d288268083 0x2c02080210486)) (q (w 0x1c943318005009e 0x17a40e980390026 0x292005c08f000a 0x81c39286630d56) (w 0x213a01cc71d111a 0xbac6188041809e 0x11243928663000a 0x12f4441800b0bd2))) (q (q (w 0xc745cd8792808b 0x1c9433181370242 0x3ca02dc0050bd2 0x256400080b30f9a) (w 0xebc04f831b062a 0x1aac090891305d6 0x142f487250cc6 0x74c02d82710c0e)) (q (w 0x17a438e888d040e 0x114034800b000a 0x4096817a8003 0x1e5a000c00b000a) (w 0x1fc0cc400b809e 0x44424045809e 0x924223810280b7 0xfe418f804705d2)))) (q (q (q (w 0x164400285e90e4a 0xfc02d815b097a 0xe42f440478002 0x401f815b0b22) (w 0x111c0134039808e 0x12f40ad80470072 0x42c8803f00b6 0x9e027883c8003)) (q (w 0xd9c1e888eb01a1 0xbc168894d05ce 0x4c1aa843501ca 0x6fc24889a307b6) (w 0x1c7437a87250d6e 0x142f4871b112e 0x1d5c5b18012805f 0xea400381f50162))) (q (q (w 0x198c42b802f0eea 0x6cc00285e90e4a 0x1a441e8857004e 0xcc487819e804f) (w 0x176402780710366 0x215c000802710b2 0x6ca013c069107a 0x844013402f809e)) (q (w 0x82a013c211110e 0x4b4002403382c6 0x62a01cc0270082 0x1adc117804d0846) (w 0xbac350846f0e4a 0x17a438d8897107a 0xfc0ad8027000a 0x112403440278072))))) (q (q (q (q (w 0x8f2023c0270073 0x23640098647172e 0x59401380cd010a 0x1d7c0028261090a) (w 0x11c01980270042 0x7c400640138472 0x4632389d70022 0x1adc3ad84a90089)) (q (w 0x13c17585e90e4a 0x11c0098005025a 0x49402580a88067 0x8bc53b87970776) (w 0x17b40f389ab0d42 0x44268886d092e 0x59424280330812 0x1adc027877900fe))) (q (q (w 0x225c38e888d0e4a 0xbac01085e90e36 0x140138047025a 0x1b433340138026) (w 0x1d7c05882528067 0x198c07e80070752 0x8400285e90e4a 0x1160238013004e)) (q (w 0x45c1fb8a830249 0x1a8411784730316 0x225c39286b70256 0xbdc00285e90e36) (w 0x12ac06a800c8097 0x17ac5c5863b0162 0xb438285590b5a 0xc4c190825d0caa)))) (q (q (q (w 0x2c5da816d062e 0x1c9433186470046 0x1794010888d054e 0x11c1c1804b0462) (w 0x1c74009804505ee 0x400280270bd2 0x5a420480108003 0x1d74036822c8023)) (q (w 0x100c00381f5020a 0xfc42581410a72 0x111c0008649097a 0x111c0008849004e) (w 0x188a009c047004e 0x7d41d481050a42 0x1c943318141000e 0xfc42580050bd2))) (q (q (w 0x210401384470002 0x212402384bd0026 0x1e01384470002 0x194009c4ad09e5) (w 0x154c2018a4703d2 0x17b430784631326 0x58438e888d05d6 0x212c0038a090f22)) (q (w 0x17a438d8897007e 0x59c0138447000a 0x138c02580470002 0x401f884b000e) (w 0xdaa011c027088e 0xa343868693004a 0x198c0c3823f0fea 0x1adc11788450dea)))))) (q (q (q (q (q (w 0xeec38d88970e4a 0x17b44c982eb0c1e 0x111c000803f1096 0x9c2f4871d111a) (w 0x2102003c007000a 0x111c00080070046 0x14ac0174001804e 0x102003c0050002)) (q (w 0x8e00280010a56 0x7ec11840258892 0xbe3238a80804f 0x100c03e80d5004e) (w 0x148c02789411016 0x14ac00380fd0a52 0x9403480050002 0x1d6c0198778804f))) (q (q (w 0xbc11882cb0446 0xc03e800b01aa 0x13c4a0880b0806 0x1a4013817b05d6) (w 0x1c07e8023004a 0x14000852b0a46 0x193a003c9f10007 0x1a459686650376)) (q (w 0x14a41fc8237000e 0x2e00180050002 0x8e2af83fb00c9 0x2c2c881fb02b5) (w 0xfc00280010a52 0x429583c30006 0x24e2012c003000a 0x53c3ba8105017e)))) (q (q (q (w 0x3ac0f0814b029a 0xbac01f815b0a56 0x2cb4112883d0016 0x80c01284df0822) (w 0x14a4001800700d2 0x9e0008523000a 0x7bc2de81cb1551 0x179c59d80bf042e)) (q (w 0x137c2088b2d044a 0x1c0348203004a 0x148c00285290006 0x9e01387930002) (w 0xd9c31383030209 0x59c4cc80890d66 0x2c291883d004e 0x14000800700d2))) (q (q (w 0x8c27940278006 0x2cec0648bc303de 0x111c59682250bce 0x9426f8411004e) (w 0xc00380690406 0x429180050a52 0x183c11583ce8047 0xdbc22e888d0342)) (q (w 0x189c27986b30abe 0x100c2f68105049e 0x2cb411285e71676 0x14a410184df0822) (w 0x88c3c881610a46 0xfc0ad802302ce 0x14000802505d6 0xc01384470016))))) (q (q (q (q (w 0x2812017c00700d2 0x146432e856f0e76 0x257c18982af08c6 0x2c400684ad021a) (w 0x1b44cd8b6301c6 0x88c3c88161005e 0x2cec112802302ce 0x10440138447165a)) (q (w 0x80c26f85e705d6 0x2c003806902b6 0x1400085290a46 0xf0c0128003007e) (w 0x14000852b0006 0x41828b588003 0x13642e981448007 0x1600080d7060a))) (q (q (w 0x35c24881ed0005 0xbf43dc40038002 0x415440078002 0x9bc0bf81448017) (w 0x46c0d586a303b6 0x1cc16d82e101a2 0x1aac344888d006e 0x1c9438e86c90d6e)) (q (w 0x23433f85e90a8a 0x418f85ed0546 0x2a0c0dc83108047 0x16ba012c5ed123e) (w 0x408f40279416 0xce24e84fc805f 0x3e0008485001d 0x362020c001052d)))) (q (q (q (w 0x3c2022c22500ce 0x3ec0c04047897a 0x2ddc02284d300ba 0x103409e82350cca) (w 0x20f2025c001023a 0x12429485e90d92 0x136000804f02be 0x43c374843b0899)) (q (w 0x11cc0a98691136a 0x2ac3aa857108d2 0x95c13581a90452 0x17b405680770312) (w 0x4f4022803500ba 0x47411a82970096 0x1414422808d081a 0x1343b9815f063e))) (q (q (w 0x16e000804f008e 0xc7c5da886902f1 0x16401a40618a52 0x16c004856f00c2) (w 0x2340af804d0ee6 0x13c023883f108a 0x1ac3aa404d8002 0x154c2f6897d02a6)) (q (w 0x13ec01a8773015a 0x47414b804b0092 0x4027815f081a 0x5d42be80588093) (w 0x6bc01a8649000e 0xb6c097404b8002 0x75c3978a5309e6 0x4a02dc1650352))))))) (q (q (q (q (q (q (w 0x16c4c68791148e 0x15443a086b70d56 0x134411284970c62 0x100c40581cb107a) (w 0x17b418f840d165a 0x13c41f816502be 0x13c02388430002 0xb7426185a48027)) (q (w 0x1cbc0e6824b0482 0x15ec1f9880b070e 0x122423d800d00b7 0x14b4023883f0026) (w 0x291a009c04f1086 0x2d8c127800d092a 0x894111879102c2 0x202c0e5883d0b06))) (q (q (w 0x4c3b980ad165a 0x14b4024804b0c0e 0x13418f884309be 0x13c206883f02be) (w 0x35a009c001008e 0x413f40498002 0x13600083fc8097 0x9ea030c0010819)) (q (w 0x40da40658002 0x1ae00088f080cf 0x1182038c001089d 0x411340758002) (w 0x1e6000847880ef 0x14da03ec001091d 0x42a5407f8002 0x22e000854c8113)))) (q (q (q (w 0x16d2048c0010b0d 0x42e540938002 0x25e00085da812b 0x69a04cc0010bc1) (w 0x4301409f8002 0x29600088e08147 0x34a053c0010271 0x401a40a98002)) (q (w 0x14e0008052806b 0x31a055c001061d 0x42ca40ad8002 0x2c600081ae815f) (w 0xaf2059c0010b1d 0x40ec40b58002 0x2f6000827c8177 0x44a00ac0010029))) (q (q (w 0x408e40bf8002 0x30e00081108183 0x26a00cc0010031 0x409e409b8002) (w 0x326000829c818f 0x37205cc0010171 0x40e740cb8002 0x60008144819b)) (q (w 0x11c00984470491 0x1444658068819f 0x104063804500ba 0x304282804700c2) (w 0x742134045846a 0x1a3c3308651032a 0x9dc0218055179e 0xab403981830b66))))) (q (q (q (q (w 0x223444b850b0d46 0x1adc35586890db2 0x1c6c53485730ae2 0xc7c00487250e3a) (w 0x111c0ad85e90bda 0x6c401f85290436 0x7619e863e8013 0x114027808d0011)) (q (w 0x892021c013019e 0xa65ba8029012a 0x111c085404582c2 0xbbc0ce4047806a) (w 0xdc2a8867f05c2 0x25e416d840480a3 0x53c02d872f0262 0x404083879309e6))) (q (q (w 0x1b408280810126 0x56c18f85c5122e 0x8940558403007e 0x134202ac1651016) (w 0x5d420c814308b2 0x2cec142800d1786 0x181c027816500aa 0x14b405884df002a)) (q (w 0x12c20180610396 0x564058b2d044a 0x9840a583f10ead 0x11c4132899104ae) (w 0x540b383cd0106 0x1840e58b2d0806 0x13c01f815b008e 0x111c42880b10016)))) (q (q (q (w 0x2e02180f10026 0x193c03b824702e9 0x1e324800700b2 0x2e005804f0b21) (w 0x1a009c03f10b1 0x2c02783f9016a 0x5dc01d400781e2 0x13c030815f016a)) (q (w 0xa8c017801900ca 0xbc00384470016 0xba003c00b0546 0x11200ac00b0546) (w 0x13c3c880f1016a 0x5422380070016 0x2144228884e800f 0x164c2cb8367076e))) (q (q (w 0x2b42e285cf0aa6 0x1447a8003085e 0x1c2488049012e 0x1659d800c8007) (w 0x214413a80a30186 0x1dd416d806b0142 0x229c019852b0a4a 0x2a402685ed0aa2)) (q (w 0x2e0038151109e 0x1cbc00d807b0175 0x214405b85330666 0x6c420386750d1e) (w 0xbb416f82590352 0x1d4c32087570e36 0x14ac21985e9144e 0x214c4278151063e)))))) (q (q (q (q (q (w 0x1ac1024015800e 0xd40018239002a 0x126418f80a90016 0x234314880f0f26) (w 0x2d8a001c83d00d2 0x1bc4005c7570152 0x14ac2f487250d6e 0x1c427806b002b)) (q (w 0xbe05482048037 0x20f4427801b002a 0x1a40018007101e 0x5605a802e8007) (w 0x1e4c1308bb30ead 0x68c51387af0056 0x1e416d80150a56 0x2a402980c9016a))) (q (q (w 0x213c026801900ca 0x221c001883d000e 0x56020802e8007 0x2cca001c4490005) (w 0x1dec03281c300fa 0x2a4048401b8eda 0x410081a28057 0xbe5e580bf039a)) (q (w 0x1ec397838707de 0x17142e384310116 0xdb40024033800e 0x19c21785cf082a) (w 0x1744563802e800b 0x1cbc1c38b3b07de 0x1c019800500f6 0x6cc435402f8a66)))) (q (q (q (w 0xc0344033800e 0x10e003884e8007 0xbc41118b9b0f2d 0xc02082e30ef2) (w 0x21a2023c0070152 0x2bc006404b8a52 0x2cc00e81a90e5e 0x1c00184471082)) (q (w 0x74402d85f0803b 0x2a40268533015e 0x1e5c00381610166 0xc7c0258867003a) (w 0x111c42080470546 0x1c01980430006 0x2e6c01d8796803b 0x19400c80b502ee))) (q (q (w 0x134019801d1026 0xc22388410152 0x91200ec0070086 0xbec0f9403b8a4a) (w 0x12f45da84a100ae 0x19fc2a285510006 0x9b42f4871d111a 0x6c407f803b0d46)) (q (w 0x19fc1eb854501d6 0x1c94355831f0aa2 0x1c7444683930dea 0x742f6852b0bd2) (w 0x12413780008087 0x76c3ba86a302fe 0xd1c16d82f10356 0x10c012803700a2))))) (q (q (q (q (w 0x1a2444688970726 0x1c6c2a286b70d56 0x17a433f87250e3a 0xd42f680150a56) (w 0xc151831f013a 0x620e801d01d6 0x203c03282870055 0x16ba015c007009a)) (q (w 0x19405a809b02ee 0x844015852b101e 0xc20e804d0002 0x18c0064001803a) (w 0xde10880028057 0xc5da80b902cd 0x1143c94043863e 0x1040018043008f))) (q (q (w 0x3e40a5893e8087 0x59c1e680ab08e2 0x80c05c806f1016 0xc18f80430a4a) (w 0x10e41e8041003a 0x1284028803b11c5 0x19fc2a88a5f07ae 0x225c37a83250ea6)) (q (w 0x1c9435b8a830e36 0x17a438e888d0726 0xee023801d0bda 0x6442980410006) (w 0x14941078202808f 0x10c2c880470a46 0xdc00080eb003a 0xf41ea40438082)))) (q (q (q (w 0x77c0ed86a3003e 0x72412c81ab026a 0x241888051004a 0x1aac35b80eb063e) (w 0x22341c987250d12 0x214c01b85ed0e3a 0x14ac2f4871b112e 0x441e801d0086)) (q (w 0x6405a803a8013 0x14ac42980090b22 0x7407580030086 0x32000c0370002) (w 0x2e40014009870e 0xbc44d38a22803f 0x1e443b1879f0152 0x111c18f85690c26))) (q (q (w 0x9600085e90e36 0x1a8201bc2d50f15 0x32401a846305b6 0x1c201dc0210136) (w 0xb6c324861f16d2 0xfe403f85eb0b52 0x1e4450489ab144e 0x9401b80190076)) (q (w 0x1c7437a8003088e 0x742f4871b112e 0x9602280198002 0x7e0208003003e) (w 0x100c16480af0011 0x2600380b30336 0x171423180050ef5 0x5dc065849b0446)))))))) (q (q (q (q (q (w 0x1cac355891304de 0x2450485690e82 0x8405480350bda 0xc22380b9009a) (w 0xbc403183f8800b 0xddc3588ae906fa 0x12942b480e10742 0x1e44201806f029a)) (q (w 0x2e4291800502ce 0x160038003088e 0xd400d82f10445 0x13401080a90012) (w 0x1642004c0030172 0x1400482030426 0x7c2928003008a 0x16000801d0082))) (q (q (w 0x14cc57285cd0055 0x12c2b482370f22 0xd43248021088e 0x26401240098006) (w 0xd4004808f016a 0x17a438d87250d6e 0x4001801d0a56 0xc4425180228013)) (q (w 0x14ac2f4871b112e 0x74200dc001003a 0x1343038085004e 0xdc00181610152) (w 0x1c6c44b80a90036 0x74000852b0bd2 0x6e0028009016a 0x11400182e30031)))) (q (q (q (w 0x1429580030036 0x10ec0e44019803a 0x1c6c44b804b0622 0x74000852b0bd2) (w 0x164405a80288037 0x643c881610036 0x245048003088e 0x14ac2f4871b112e)) (q (w 0x6000801d000a 0x27a001c0410409 0x78c03d800d096a 0x1637686430112) (w 0x263458001010d 0xa00cc00110b1 0x642238001014a 0xc00a803e8007))) (q (q (w 0x5600082728007 0xe1200cc643012d 0x2ad436382ad0f4e 0x1bf402f831d0d5a) (w 0x48c3c986b70d56 0x140aa87250e36 0x14144298775033e 0x8400181b10a4e)) (q (w 0xba002c03500d2 0x8400188510152 0xd403f8019000a 0x1604780150066) (w 0x213a00cc00102bd 0x2200dc0070892 0x1d5a004c31b062a 0x48c004821f01da))))) (q (q (q (w 0x14ac42984dd0362 0x26001871b0dfa 0x2f2c0e6824103fd 0x2144299872f070e) (w 0xf441f7857f0012 0x17a413a83db001a 0x124303804d0a56 0x6c2248003000e)) (q (w 0x2c3c940098032 0x5543d78a3104c2 0xc2958775079a 0xe400c80690036) (w 0x5400c80050012 0x29a002c88300d2 0x179402680a9016a 0x1600280150032))) (q (q (w 0x5243b081c702e5 0x59405e843303aa 0x1340ae80c5001e 0x206c05980af001a) (w 0x4436852b00a6 0x1e82004c0070006 0xbc4518862714de 0x1c9435b80090f02)) (w 0x206c11e852b0bd2 0xc4052805310b2 0xc000800510da 0x9800e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,40),(2,1835092),(3,229),(4,17047396436),(6,14631420108),(8,140202833780881),(9,14228111446),(11,797231701709414441),(12,1736788),(22,140202833731774),(58,14295908548),(84,1745045),(87,15101239501),(89,15101288661),(102,77078319195390784067305513),(194,1148557008301629588),(320,1148541615004664012),(330,8302034749398522790045),(413,105015575683230),(634,17114603679),(694,1135037413527748780),(996,9408974512256620175567),(1095,1153061708313116883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743904 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x2bc20182810529 0xfaa005c1650166 0x15b41c785a3002e 0x1f24447833b00ea) (w 0x4427a802d0afe 0x3425784030c8e 0x1c00180b3015e 0x332007c0a9030a)) (q (w 0x6143e4800f0a66 0x2cc00580af001a 0xc00480050152 0x1074001c019000e) (w 0x42238012800b 0x3000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h60 h64 h75 h76 h100 h107 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743904 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1060 85),Z2052,(R u121 Z3144 121)⟩,⟨(R Z296 u69 69),(R u121 Z1274 121),Z2366,Z3508⟩,⟨Z645,Z1543,Z2592,Z3787⟩,⟨Z894,Z1782,(R u120 Z2841 120),Z3960⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u44 Z2121 44),Z3207⟩,⟨Z405,Z1340,Z2398,Z3570⟩,⟨Z704,(R u32 Z1561 32),Z2646,Z3861⟩,⟨Z930,(R (R u100 Z1870 100) u108 108),(R u120 Z2908 120),Z3980⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),Z2188,Z3263⟩,⟨(R u76 Z488 76),(R u76 Z1434 76),(R u44 Z2448 44),Z3641⟩,⟨(R Z771 u75 75),(R Z1603 u96 96),Z2700,Z3886⟩,⟨Z970,(R u101 Z1934 101),(R u121 Z2935 121),Z4001⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4136,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u32 Z1199 32),Z2325,Z3337⟩,⟨Z531,(R u32 Z1504 32),Z2537,Z3719⟩,⟨(R u76 Z810 76),(R u101 (R u65 Z1698 65) 101),(R u120 Z2792 120),Z3917⟩,⟨(R Z1015 u28 28),(R u101 Z1995 101),(R u121 Z2982 121),(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u120 Z2057 120),Z3178⟩,⟨Z334,(R (R Z1310 u28 28) u58 58),Z2370,Z3515⟩,⟨Z654,(R Z1547 u96 96),Z2601,Z3820⟩,⟨Z899,(R u100 Z1798 100),Z2858,Z3964⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4087,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),Z2152,Z3211⟩,⟨(R u65 Z437 65),(R (R Z1364 u28 28) u59 59),Z2404,Z3578⟩,⟨Z715,Z1571,(R u60 Z2656 60),Z3868⟩,⟨Z936,(R u101 Z1892 101),(R u57 Z2923 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u60 (R u44 Z2229 44) 60),(R u120 Z3304 120)⟩,⟨(R u76 Z496 76),(R u85 Z1475 85),Z2475,Z3651⟩,⟨(R Z776 u75 75),(R u32 (R Z1627 u28 28) 32),(R u37 (R u21 Z2720 21) 37),Z3899⟩,⟨Z980,(R u101 Z1938 101),(R u121 Z2939 121),Z4006⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4143,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u120 Z1224 120),Z2339,Z3359⟩,⟨(R u76 Z603 76),(R u32 Z1512 32),Z2554,Z3726⟩,⟨(R u76 Z821 76),Z1729,Z2796,Z3943⟩,⟨Z1021,(R u101 Z2000 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2083 57),(R Z3183 u58 58)⟩,⟨(R Z349 u69 69),Z1325,Z2374,Z3522⟩,⟨(R Z668 u69 69),(R Z1552 u96 96),(R Z2618 u59 59),Z3833⟩,⟨Z908,(R u100 Z1848 100),(R u120 Z2893 120),Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R Z2166 u108 108),(R (R Z3234 u59 59) u64 64)⟩,⟨Z459,(R Z1388 u75 75),Z2417,Z3614⟩,⟨Z723,Z1595,Z2677,Z3876⟩,⟨Z945,(R u101 Z1898 101),(R u57 Z2927 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4126 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u37 Z2287 37),Z3321⟩,⟨(R u76 Z500 76),(R u85 Z1487 85),(R Z2483 u108 108),Z3666⟩,⟨(R u32 Z787 32),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3904⟩,⟨Z988,Z1958,(R u121 Z2943 121),Z4014⟩⟩,⟨⟨⟨Z247,Z4152,Z247,Z247⟩,(R u57 Z1239 57),Z2348,Z3427⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u32 Z1516 32),(R Z2566 u58 58),Z3763⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1751 100),Z2823,Z3948⟩,⟨Z1037,(R u100 Z2044 100),(R u57 Z3112 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4063,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R u121 Z2109 121),Z3200⟩,⟨Z400,Z1336,Z2388,Z3564⟩,⟨Z687,(R u32 Z1557 32),Z2642,Z3854⟩,⟨Z924,(R (R u100 Z1865 100) u108 108),(R u120 Z2903 120),Z3974⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4101,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u44 Z2172 44),Z3259⟩,⟨Z478,(R Z1392 u75 75),(R Z2430 u107 107),Z3620⟩,⟨Z753,Z1599,(R u120 (R u100 Z2685 100) 120),Z3881⟩,⟨Z959,(R u37 Z1911 37),(R u121 Z2931 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4132 u107 107),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u32 Z1187 32),(R u101 Z2316 101),Z3327⟩,⟨Z505,Z1496,(R Z2487 u108 108),Z3708⟩,⟨(R u76 Z804 76),(R u37 (R u1 Z1672 1) 37),(R Z2776 u56 56),Z3909⟩,⟨(R Z1010 u28 28),(R u101 Z1985 101),(R u121 Z2978 121),Z4018⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,(R u57 Z1251 57),Z2358,Z3491⟩,⟨(R (R u76 Z617 76) u108 108),Z1525,Z2588,Z3780⟩,⟨(R u85 (R u65 Z868 65) 85),Z1755,(R u120 Z2837 120),Z3953⟩,⟨Z1041,(R u100 Z2048 100),(R u121 Z3132 121),(R Z4040 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4045,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1061 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z3150 121)⟩,⟨(R Z298 u69 69),(R u121 Z1277 121),Z2367,Z3509⟩,⟨Z647,Z1544,Z2593,Z3789⟩,⟨Z896,Z1785,(R u120 Z2842 120),Z3961⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4084 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u44 Z2130 44),Z3208⟩,⟨Z406,Z1341,Z2399,Z3572⟩,⟨Z707,(R u32 Z1562 32),Z2647,Z3862⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R Z2196 u59 59),(R u120 Z3292 120)⟩,⟨(R u76 Z489 76),(R (R Z1442 u96 96) u124 124),Z2464,Z3644⟩,⟨(R Z772 u75 75),(R Z1604 u96 96),(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨Z971,(R u101 Z1935 101),(R u121 Z2936 121),Z4002⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4139,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1215 120),Z2329,Z3339⟩,⟨Z532,Z1506,Z2541,Z3721⟩,⟨(R u76 Z814 76),(R u101 (R u65 Z1703 65) 101),(R u120 Z2793 120),Z3940⟩,⟨Z1016,(R u101 Z1996 101),(R u121 Z3036 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨Z335,(R (R Z1311 u28 28) u58 58),Z2371,Z3517⟩,⟨Z656,(R Z1548 u96 96),Z2606,Z3823⟩,⟨Z901,(R u100 Z1801 100),(R u120 Z2886 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),Z2161,Z3231⟩,⟨(R u65 Z441 65),(R (R Z1365 u28 28) u59 59),Z2411,Z3579⟩,⟨Z717,Z1572,(R u60 Z2662 60),Z3873⟩,⟨Z941,(R u101 Z1894 101),(R u57 Z2924 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u60 (R u44 Z2235 44) 60),Z3317⟩,⟨(R u76 Z497 76),(R u85 Z1478 85),Z2476,Z3661⟩,⟨Z777,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3900⟩,⟨Z982,(R u101 Z1939 101),(R u121 Z2940 121),Z4007⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4146,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u120 Z1227 120),Z2341,Z3412⟩,⟨(R u76 Z605 76),(R u32 Z1513 32),(R Z2562 u58 58),Z3742⟩,⟨(R Z827 u96 96),(R Z1734 u36 36),Z2797,Z3944⟩,⟨Z1022,Z2009,Z3105,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,Z2086,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z352 u69 69),Z1328,Z2379,Z3524⟩,⟨(R Z669 u69 69),Z1553,(R Z2619 u59 59),Z3835⟩,⟨Z920,(R u100 Z1854 100),(R u120 Z2896 120),(R Z3971 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R Z2167 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨Z465,Z1389,Z2418,Z3615⟩,⟨Z724,Z1596,(R u120 (R u100 Z2679 100) 120),Z3878⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3992⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4127 u107 107),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1171 85),(R u101 Z2304 101),Z3322⟩,⟨(R u76 Z501 76),(R u85 Z1488 85),(R Z2484 u108 108),Z3668⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2753,Z3905⟩,⟨Z989,(R u37 Z1969 37),(R u121 Z2944 121),Z4015⟩⟩,⟨⟨⟨Z262,Z4153,Z262,Z262⟩,(R u57 Z1242 57),Z2349,Z3458⟩,⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z1517,(R Z2567 u58 58),Z3775⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1752 100),Z2824,Z3950⟩,⟨Z1038,(R u120 Z2045 120),(R u57 Z3117 57),Z4036⟩⟩⟩,⟨⟨⟨⟨Z35,Z4064,Z35,Z35⟩,(R u21 Z1081 21),(R Z2112 u107 107),Z3204⟩,⟨Z401,Z1337,Z2389,Z3566⟩,⟨Z690,(R u32 Z1558 32),Z2643,Z3858⟩,⟨Z925,(R (R u100 Z1866 100) u108 108),(R u120 Z2904 120),Z3975⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u21 Z1140 21),(R u44 Z2177 44),Z3260⟩,⟨Z479,(R Z1393 u75 75),(R Z2434 u107 107),Z3632⟩,⟨Z758,(R Z1600 u96 96),(R u120 Z2686 120),Z3882⟩,⟨Z967,(R u37 Z1913 37),(R u121 Z2932 121),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4133,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u32 Z1190 32),(R u101 Z2317 101),Z3328⟩,⟨Z524,Z1500,Z2488,Z3713⟩,⟨Z805,(R u37 (R u1 Z1677 1) 37),(R Z2777 u56 56),Z3910⟩,⟨(R Z1011 u28 28),(R u101 Z1986 101),(R u121 Z2979 121),Z4020⟩⟩,⟨⟨⟨Z288,Z4161,Z288,Z288⟩,(R u121 Z1265 121),Z2359,Z3495⟩,⟨Z618,Z1532,Z2589,Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,(R u120 Z2838 120),Z3954⟩,⟨(R u21 Z1044 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z3137 121),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),(R u100 Z2055 100),Z3155⟩,⟨Z331,(R u121 Z1280 121),Z2368,Z3510⟩,⟨Z648,Z1545,Z2594,Z3810⟩,⟨Z897,(R Z1787 u36 36),Z2849,Z3962⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4085,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),Z2135,Z3209⟩,⟨(R u1 Z408 1),(R Z1362 u28 28),Z2401,Z3574⟩,⟨Z708,(R u32 Z1563 32),(R u60 Z2649 60),Z3864⟩,⟨Z933,(R u101 Z1889 101),(R u120 Z2910 120),Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),(R u44 Z2224 44),Z3293⟩,⟨Z492,(R u21 Z1449 21),Z2465,Z3645⟩,⟨(R Z773 u75 75),(R u32 Z1614 32),(R u37 (R u21 Z2716 21) 37),Z3897⟩,⟨Z972,(R u101 Z1936 101),(R u121 Z2937 121),Z4003⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4140,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1218 120),Z2332,Z3341⟩,⟨(R Z534 u12 12),Z1507,Z2545,Z3722⟩,⟨(R u76 Z816 76),(R u101 (R u65 Z1704 65) 101),(R u120 Z2794 120),Z3941⟩,⟨Z1017,(R u101 Z1998 101),(R u121 Z3038 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u57 Z2070 57),(R (R Z3180 u58 58) u64 64)⟩,⟨Z344,(R (R Z1312 u28 28) u58 58),Z2372,Z3519⟩,⟨Z657,(R Z1549 u96 96),(R Z2615 u59 59),Z3825⟩,⟨Z903,(R Z1817 u107 107),(R u120 Z2887 120),Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4089,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R Z2164 u108 108),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z450 65),(R (R Z1366 u28 28) u59 59),Z2412,Z3602⟩,⟨Z719,Z1591,(R u120 Z2674 120),Z3874⟩,⟨Z943,(R u101 Z1895 101),(R u57 Z2925 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3318⟩,⟨(R u76 Z498 76),(R u85 Z1481 85),Z2477,Z3663⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨Z983,(R u101 Z1940 101),(R u121 Z2941 121),Z4008⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4147,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R Z1229 u96 96),Z2345,Z3424⟩,⟨(R u76 Z608 76),(R u32 Z1514 32),(R Z2563 u58 58),Z3752⟩,⟨Z830,(R u100 Z1749 100),Z2804,Z3945⟩,⟨Z1026,(R u100 Z2042 100),(R u57 Z3106 57),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u121 Z2096 121),Z3193⟩,⟨Z392,Z1331,Z2380,Z3525⟩,⟨Z671,(R u32 Z1554 32),Z2627,Z3837⟩,⟨Z922,(R u100 Z1857 100),(R u120 Z2898 120),Z3972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2168,Z3240⟩,⟨Z469,(R Z1390 u75 75),Z2424,Z3616⟩,⟨Z731,Z1597,(R u120 Z2680 120),Z3879⟩,⟨Z954,Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3995⟩⟩,⟨⟨⟨Z141,(R Z4128 u107 107),Z141,Z141⟩,Z1180,(R u101 Z2307 101),Z3323⟩,⟨Z503,(R u85 Z1490 85),Z2485,Z3670⟩,⟨(R u32 Z793 32),Z1659,Z2770,Z3907⟩,⟨Z990,(R u37 Z1970 37),(R u121 Z2945 121),Z4016⟩⟩,⟨⟨⟨Z284,Z4158,Z284,Z284⟩,(R u57 Z1245 57),Z2351,Z3467⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z1518,Z2579,Z3776⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1753 100),(R Z2829 u56 56),(R Z3951 u107 107)⟩,⟨Z1039,Z2046,(R u57 Z3118 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4081,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),Z2117,Z3205⟩,⟨Z403,Z1338,Z2392,Z3568⟩,⟨Z692,(R u32 Z1559 32),Z2644,Z3859⟩,⟨Z927,(R (R u100 Z1868 100) u108 108),(R u120 Z2906 120),Z3976⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4114 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R u44 Z2179 44),Z3261⟩,⟨(R Z481 u12 12),(R u76 Z1423 76),Z2435,Z3635⟩,⟨Z764,(R Z1601 u96 96),(R u100 Z2689 100),Z3883⟩,⟨Z968,(R u101 Z1932 101),(R u121 Z2933 121),Z3999⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4134,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1193 32),(R u101 Z2320 101),Z3331⟩,⟨Z528,(R u32 Z1501 32),(R u57 Z2490 57),Z3716⟩,⟨Z807,(R u37 (R u1 Z1678 1) 37),(R u120 Z2790 120),Z3913⟩,⟨(R Z1013 u28 28),(R u101 Z1987 101),(R u121 Z2980 121),Z4021⟩⟩,⟨⟨⟨Z291,Z4167,Z291,Z291⟩,(R u121 Z1268 121),Z2361,Z3500⟩,⟨Z621,Z1533,Z2590,Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),Z1763,(R u120 Z2839 120),Z3956⟩,⟨(R u21 Z1049 21),(R u100 Z2050 100),(R u121 Z3138 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R u120 (R u100 Z2056 100) 120),Z3158⟩,⟨Z333,Z1288,Z2369,Z3512⟩,⟨Z651,Z1546,Z2598,Z3816⟩,⟨Z898,(R u100 Z1797 100),Z2850,Z3963⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R Z2142 u58 58),Z3210⟩,⟨(R u1 Z415 1),(R (R Z1363 u28 28) u59 59),Z2402,Z3575⟩,⟨Z713,Z1569,Z2651,Z3866⟩,⟨Z934,(R u101 Z1890 101),(R u120 Z2911 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R u60 (R u44 Z2226 44) 60),(R u120 Z3298 120)⟩,⟨Z495,(R u21 Z1462 21),Z2470,Z3649⟩,⟨(R Z775 u75 75),(R u32 Z1620 32),(R u37 (R u21 Z2719 21) 37),Z3898⟩,⟨Z979,(R u101 Z1937 101),(R u121 Z2938 121),Z4004⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4141,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1221 120),Z2335,Z3351⟩,⟨(R u76 Z602 76),(R u32 Z1511 32),Z2548,Z3724⟩,⟨Z818,Z1712,(R u120 Z2795 120),Z3942⟩,⟨Z1020,(R u101 Z1999 101),(R u121 Z3040 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4055 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u57 Z2074 57),(R (R Z3181 u58 58) u64 64)⟩,⟨Z346,(R (R Z1314 u28 28) u58 58),Z2373,Z3521⟩,⟨(R Z666 u69 69),(R Z1550 u96 96),(R Z2616 u59 59),Z3830⟩,⟨Z906,(R u100 Z1847 100),(R u120 Z2888 120),Z3968⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1110 85),(R Z2165 u108 108),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z455 u75 75),Z1372,Z2416,Z3613⟩,⟨Z720,Z1592,(R u100 Z2676 100),Z3875⟩,⟨Z944,(R u101 Z1896 101),(R u57 Z2926 57),Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4125 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),(R u37 Z2278 37),Z3319⟩,⟨(R u76 Z499 76),(R u85 Z1484 85),(R Z2482 u108 108),Z3665⟩,⟨(R u32 Z785 32),(R (R u32 Z1630 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3902⟩,⟨Z985,Z1957,(R u121 Z2942 121),Z4013⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4149,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1235,Z2346,Z3425⟩,⟨(R u76 (R Z612 u75 75) 76),(R u32 Z1515 32),(R Z2565 u58 58),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1750 100),Z2806,Z3947⟩,⟨Z1029,(R u120 (R u100 Z2043 100) 120),(R u57 Z3111 57),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u121 Z2100 121),Z3198⟩,⟨Z399,Z1335,Z2382,Z3563⟩,⟨Z684,(R u32 Z1556 32),Z2641,Z3841⟩,⟨Z923,(R u100 Z1860 100),(R u120 Z2899 120),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R Z2169 u108 108),Z3258⟩,⟨Z476,(R Z1391 u75 75),Z2428,Z3619⟩,⟨Z747,Z1598,(R u100 Z2683 100),Z3880⟩,⟨Z956,(R u37 Z1910 37),(R u121 Z2930 121),Z3996⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4131 u107 107),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1182,(R u101 Z2311 101),Z3325⟩,⟨Z504,(R u85 Z1493 85),(R Z2486 u108 108),Z3703⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1666 1) 37),Z2771,(R Z3908 u107 107)⟩,⟨Z996,(R u37 Z1972 37),(R u121 Z2977 121),Z4017⟩⟩,⟨⟨⟨Z286,Z4159,Z286,Z286⟩,(R u57 Z1248 57),Z2356,Z3488⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1519,Z2586,Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1754 100),(R Z2830 u56 56),Z3952⟩,⟨Z1040,(R u120 Z2047 120),(R u57 Z3124 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u44 Z2118 44),Z3206⟩,⟨Z404,Z1339,Z2394,Z3569⟩,⟨Z695,(R u32 Z1560 32),Z2645,Z3860⟩,⟨Z929,(R (R u100 Z1869 100) u108 108),(R u120 Z2907 120),Z3979⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4115,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2181,Z3262⟩,⟨(R u76 Z486 76),(R u76 Z1428 76),(R u44 Z2442 44),Z3639⟩,⟨Z770,(R Z1602 u96 96),(R u120 (R u100 Z2692 100) 120),Z3885⟩,⟨Z969,(R u101 Z1933 101),(R u121 Z2934 121),Z4000⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4135,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u32 Z1196 32),(R u101 Z2322 101),Z3333⟩,⟨Z529,(R u32 Z1503 32),(R u121 Z2516 121),Z3718⟩,⟨(R u76 Z808 76),(R u101 (R u65 Z1692 65) 101),(R u120 Z2791 120),Z3916⟩,⟨(R Z1014 u28 28),(R u101 Z1988 101),(R u121 Z2981 121),Z4023⟩⟩,⟨⟨Z293,(R u121 Z1271 121),Z2362,Z3505⟩,⟨Z622,Z1536,Z2591,Z3786⟩,⟨Z883,Z1765,(R u120 Z2840 120),Z3959⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2051 120),(R u121 Z3143 121),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
